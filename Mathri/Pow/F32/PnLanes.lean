/-
The binary32 powers within `2^N` ulp (`Mathri.Pow.pzG`, `Mathri.Pow.pznG`) as programs for lanes:
`pzIR1` and `pznIR1` have one call of the fallback, and call it as a function of vectors. On inputs
of every magnitude nearly every vector has a lane for the fallback, which the programs of
`Mathri.Pow.F32.PnFn` run lane by lane, as a cold scalar function, from two places.

The fallback need only keep the family's promise at the program's accuracy, not be faithful
(`powSpec32_either` and the others): every result is the fast path's or the fallback's.
-/
module

public import Mathri.Pow.F32.PnFn
public import Mathri.Pow.Spec
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The call of the fallback `slow`, the C function `name` of vectors on lanes. -/
def pzCallIR (name : String) (slow : Exp [.f32, .f32] .f32) {Γ : List Ty} (x y : Exp Γ .f32) :
    Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) (params := ["x", "y"]) name .dontCare slow (.tcons x (.tcons y .tnil))

def pzCallNIR (name : String) (slow : Exp [.u64, .f32] .f32) {Γ : List Ty} (x : Exp Γ .f32)
    (n : Exp Γ .u64) : Exp Γ .f32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .dontCare slow (.tcons x (.tcons n .tnil))

/-- `pzIR` with one call of the fallback: `t = 128`, which the gate rejects, off the fast test. -/
def pzIR1 (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  .note (.rem "Fast path, all binary32: x positive normal and not 1, 2^-100 <= |y| < 2^120.") <|
  .note (.rem "t = y*log2(x), and 128 for every other input.") <|
  .let_ "t" (.ite (pzTestIR (.bits (v# 1)) (.bits (v# 0))) (.mul (v# 0) (.let_ "" (v# 1) lg))
    (.f32 0x43000000))
  -- [t, y, x]
  (.note (.rem "2^t by the fast exp2 if |t| < 125, else the other program.") <|
   .ite (pzGateIR (v# 0)) (Exp2.e2pFastIR ker) (pzCallIR name slow (v# 2) (v# 1)))

/-- `pznIR` with one call of the fallback. -/
def pznIR1 (lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String)
    (slow : Exp [.u64, .f32] .f32) : Exp [.u64, .f32] .f32 :=
  .note (.rem "Fast path: x positive normal, not 1; |n| < 2^24 (exact float). t = n*log2(x),") <|
  .note (.rem "and 128 for every other input.") <|
  .let_ "t" (.ite (pzTestNIR (.bits (v# 1)))
    (.ite (pzSmallNIR (v# 0)) (.mul (.cvt (v# 0)) (.let_ "" (v# 1) lg)) (.f32 0x43000000))
    (.f32 0x43000000))
  -- [t, n, x]
  (.note (.rem "n = 0 gives 1.") <|
   .let_ "one" (.ite (pzTestNIR (.bits (v# 2)))
      (.ite (.eq (v# 1) (.word 0#64)) (.word 1#32) (.word 0#32)) (.word 0#32))
   -- [one, t, n, x]
   (.ite (.eq (v# 0) (.word 1#32)) (.ofBits (.word 0x3f800000#32))
     (.ite (pzGateIR (v# 1)) (.let_ "" (v# 1) (Exp2.e2pFastIR ker))
       (pzCallNIR name slow (v# 3) (v# 2)))))

private theorem gate_off : pzGate (ExecFloat.Binary.ofNatBits 0x43000000) = false := by decide

theorem pzIR1_eval {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (name : String) {slow : Exp [.f32, .f32] .f32}
    {slowF : Binary32 → Binary32 → Binary32}
    (hs : ∀ x y, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      slowF x y) (x y : Binary32) :
    (pzIR1 lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      pzG Lg K slowF x y := by
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a b : Exp Γ .f32),
      (pzCallIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  have ht : ∀ {Γ : List Ty} (ρ : Env Γ) (a b : Exp Γ .f32),
      (pzTestIR (.bits a) (.bits b)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        pzTestW (wordOf (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))
          (wordOf (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)) := fun ρ a b => by
    simp only [pzTestIR, pzTestW, Exp.evalP, wordOf]
    rfl
  have hg : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32),
      (pzGateIR a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        pzGate (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a => rfl
  simp only [pzIR1, Exp.evalP, Env.get, ht, hg, hc, hl, he]
  unfold pzG
  by_cases h : pzTestW (wordOf x) (wordOf y) = true
  · simp only [h, ite_true]
  · simp only [h, ite_false, Bool.false_eq_true, gate_off]

theorem pznIR1_eval {lg ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {Lg K : Binary32 → Binary32}
    (hl : PzOK lg Lg) (hk : PzOK ker K) (name : String) {slow : Exp [.u64, .f32] .f32}
    {slowF : Binary32 → BitVec 64 → Binary32}
    (hs : ∀ x n, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      slowF x n) (x : Binary32) (n : BitVec 64) :
    (pznIR1 lg ker name slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pznG Lg K slowF x n := by
  have he : ∀ {Δ : List Ty} (a : Binary32) (ρ : Env Δ),
      (Exp2.e2pFastIR (Γ := Δ) ker).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
        Exp2.e2pFast K a := fun a ρ => e2pFastIR_ok hk a ρ
  have hc : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32) (b : Exp Γ .u64),
      (pzCallNIR name slow a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        slowF (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a b => hs _ _
  have ht : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32),
      (pzTestNIR (.bits a)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        pzTestNW (wordOf (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)) := fun ρ a => by
    simp only [pzTestNIR, pzTestNW, Exp.evalP, wordOf]
    rfl
  have hsm : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .u64),
      (pzSmallNIR a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        pzSmallN (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a => rfl
  have hg : ∀ {Γ : List Ty} (ρ : Env Γ) (a : Exp Γ .f32),
      (pzGateIR a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        pzGate (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun ρ a => rfl
  simp only [pznIR1, Exp.evalP, Env.get, ht, hsm, hg, hc, hl, he]
  unfold pznG
  by_cases h : pzTestNW (wordOf x) = true
  · by_cases hz : n = 0#64
    · simp only [h, hz, ite_true, decide_true]
      rfl
    · have h01 : ¬ (0#32 = 1#32) := by decide
      simp only [h, hz, ite_true, decide_false, Bool.false_eq_true, ite_false, h01]
      by_cases hn : pzSmallN n = true
      · simp only [hn, ite_true]
        rfl
      · simp only [hn, ite_false, Bool.false_eq_true, gate_off]
  · have h01 : ¬ (0#32 = 1#32) := by decide
    simp only [h, ite_false, Bool.false_eq_true, h01, decide_false, gate_off]

/-! ## The promises of a program that takes each result from one of two -/

theorem powSpec32_either {f s g : Binary32 → Binary32 → Binary32} {p : ℤ} (hf : PowSpec32 f p)
    (hs : PowSpec32 s p) (h : ∀ x y, g x y = f x y ∨ g x y = s x y) : PowSpec32 g p := by
  obtain ⟨fd, e1, e2, e3, e4, e5, e6, e7⟩ := hf
  obtain ⟨sd, d1, d2, d3, d4, d5, d6, d7⟩ := hs
  refine ⟨fun x y hd => ?_, fun x y hz => ?_, fun y => ?_, fun x y hn hz h1 => ?_,
    fun x y hz hn hz' => ?_, fun x y hi hf h0 => ?_, fun x y hi hn hz => ?_,
    fun x y hf h0 hfy hi => ?_⟩
  · rcases h x y with e | e <;> rw [e]
    exacts [fd x y hd, sd x y hd]
  · rcases h x y with e | e <;> rw [e]
    exacts [e1 x y hz, d1 x y hz]
  · rcases h (ExecFloat.Binary.ofNatBits pw32.one) y with e | e <;> rw [e]
    exacts [e2 y, d2 y]
  · rcases h x y with e | e <;> rw [e]
    exacts [e3 x y hn hz h1, d3 x y hn hz h1]
  · rcases h x y with e | e <;> rw [e]
    exacts [e4 x y hz hn hz', d4 x y hz hn hz']
  · rcases h x y with e | e <;> rw [e]
    exacts [e5 x y hi hf h0, d5 x y hi hf h0]
  · rcases h x y with e | e <;> rw [e]
    exacts [e6 x y hi hn hz, d6 x y hi hn hz]
  · rcases h x y with e | e <;> rw [e]
    exacts [e7 x y hf h0 hfy hi, d7 x y hf h0 hfy hi]


theorem powrSpec32_either {f s g : Binary32 → Binary32 → Binary32} {p : ℤ} (hf : PowrSpec32 f p)
    (hs : PowrSpec32 s p) (h : ∀ x y, g x y = f x y ∨ g x y = s x y) : PowrSpec32 g p := by
  obtain ⟨fd, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hf
  obtain ⟨sd, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hs
  refine ⟨fun x y hd => ?_, fun x y hn => ?_, fun x y hy hx => ?_, fun x y hx hz => ?_,
    fun x y hf h0 hz => ?_, fun x y hz hn hz' => ?_, fun x y hi hng hn hz => ?_, fun y hi => ?_,
    fun y hf => ?_, fun x y hi hf h0 h1 => ?_⟩
  · rcases h x y with e | e <;> rw [e]
    exacts [fd x y hd, sd x y hd]
  · rcases h x y with e | e <;> rw [e]
    exacts [e1 x y hn, d1 x y hn]
  · rcases h x y with e | e <;> rw [e]
    exacts [e2 x y hy hx, d2 x y hy hx]
  · rcases h x y with e | e <;> rw [e]
    exacts [e3 x y hx hz, d3 x y hx hz]
  · rcases h x y with e | e <;> rw [e]
    exacts [e4 x y hf h0 hz, d4 x y hf h0 hz]
  · rcases h x y with e | e <;> rw [e]
    exacts [e5 x y hz hn hz', d5 x y hz hn hz']
  · rcases h x y with e | e <;> rw [e]
    exacts [e6 x y hi hng hn hz, d6 x y hi hng hn hz]
  · rcases h (ExecFloat.Binary.ofNatBits pw32.one) y with e | e <;> rw [e]
    exacts [e7 y hi, d7 y hi]
  · rcases h (ExecFloat.Binary.ofNatBits pw32.one) y with e | e <;> rw [e]
    exacts [e8 y hf, d8 y hf]
  · rcases h x y with e | e <;> rw [e]
    exacts [e9 x y hi hf h0 h1, d9 x y hi hf h0 h1]

theorem pownSpec32_either {f s g : Binary32 → BitVec 64 → Binary32} {p : ℤ} (hf : PownSpec32 f p)
    (hs : PownSpec32 s p) (h : ∀ x n, g x n = f x n ∨ g x n = s x n) : PownSpec32 g p := by
  obtain ⟨fd, e1, e2, e3, e4⟩ := hf
  obtain ⟨sd, d1, d2, d3, d4⟩ := hs
  refine ⟨fun x n hx h0 => ?_, fun x => ?_, fun x n hn h0 => ?_, fun x n hz h0 => ?_,
    fun x n hi h0 => ?_⟩
  · rcases h x n with e | e <;> rw [e]
    exacts [fd x n hx h0, sd x n hx h0]
  · rcases h x 0 with e | e <;> rw [e]
    exacts [e1 x, d1 x]
  · rcases h x n with e | e <;> rw [e]
    exacts [e2 x n hn h0, d2 x n hn h0]
  · rcases h x n with e | e <;> rw [e]
    exacts [e3 x n hz h0, d3 x n hz h0]
  · rcases h x n with e | e <;> rw [e]
    exacts [e4 x n hi h0, d4 x n hi h0]

theorem pzG_either (Lg K : Binary32 → Binary32) (s s0 : Binary32 → Binary32 → Binary32)
    (x y : Binary32) : pzG Lg K s x y = pzG Lg K s0 x y ∨ pzG Lg K s x y = s x y := by
  unfold pzG
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl]

theorem pznG_either (Lg K : Binary32 → Binary32) (s s0 : Binary32 → BitVec 64 → Binary32)
    (x : Binary32) (n : BitVec 64) :
    pznG Lg K s x n = pznG Lg K s0 x n ∨ pznG Lg K s x n = s x n := by
  unfold pznG
  split_ifs
  exacts [Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl]

/-! ## A fallback of a stronger accuracy -/

private theorem close32_le {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have hu : 0 ≤ ulp r := by
    obtain ⟨c, -, hc, -⟩ := ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * ulp r ≤ 2 ^ n * ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  exact h.imp (fun ⟨a, b⟩ => ⟨a, b.trans hp⟩) fun ⟨a, b⟩ => ⟨a, b.trans_le (by linarith only [hp])⟩

theorem powSpec32_le {f : Binary32 → Binary32 → Binary32} {p q : ℤ} (h : PowSpec32 f p) (hpq : p ≤ q) :
    PowSpec32 f q := ⟨fun x y hd => close32_le (h.1 x y hd) hpq, h.2⟩

theorem powrSpec32_le {f : Binary32 → Binary32 → Binary32} {p q : ℤ} (h : PowrSpec32 f p) (hpq : p ≤ q) :
    PowrSpec32 f q := ⟨fun x y hd => close32_le (h.1 x y hd) hpq, h.2⟩

theorem pownSpec32_le {f : Binary32 → BitVec 64 → Binary32} {p q : ℤ} (h : PownSpec32 f p) (hpq : p ≤ q) :
    PownSpec32 f q := ⟨fun x n hx h0 => close32_le (h.1 x n hx h0) hpq, h.2⟩

end Mathri.Pow
