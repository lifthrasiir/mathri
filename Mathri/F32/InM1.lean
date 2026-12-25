/-
The interval shell of the binary32 `b^x - 1` functions (`exp2m1f_in`, `exp10m1f_in`, `expm1f_in`)
around a binary64 kernel, with the exceptions of a CellPoly program (`Mathri.F32.cpTailXFM`):

    ux = bits(x), ax = ux & 0x7fffffff
    x not finite     → [+∞, +∞], [-1, -1] for -∞, [NaN, NaN]
    x ≥ hi           → [largest finite, +∞]
    x < lo           → [-1, -1 + 2^-24]
    ax < t           → the function's own tiny ends, from ux
    otherwise        → ux listed in Ein ? the ends of its binary64 : those of the kernel's binary64
                       (`tail2FM`, or `tail3FM` with `ex`: a kernel exact where `F(x)` is binary32)

`m1InFn_runM`: the program is the model; `m1InF_enclX`: its ends enclose `F(x)` strictly from the
facts of each range, `m1InF_special`: the non-finite inputs; `neg_one_enclX`: below the lower
threshold.
-/
module

public import Mathri.F32.CellInX
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn
public import Mathri.F32.Special
import Mathri.F32.Ends
import Mathri.F32.EndsX
import Mathri.F32.InTiny
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.CellPoly FloatLib.Floats

/-- The ends of the body: `cpTailEFM` (`tail3FM` of the kernel too) when `ex`, else `cpTailXFM`. -/
def m1TailF (ex : Bool) (m : Mode) (Ein : List (Nat × Nat)) (ux : BitVec 32) (v : Binary64) :
    Ends32 :=
  match ex with
  | true => cpTailEFM m Ein ux v
  | false => cpTailXFM m Ein ux v

/-- `m1TailF` as a program. -/
def m1TailIR {Γ : List Ty} (ex : Bool) (H : ExHash) (E : List (Nat × Nat))
    (k : Exp (.u32 :: Γ) .f64) : Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match ex with
  | true => cpTailEIR H E k
  | false => cpTailXIR H E k

theorem m1TailIR_evalM (ex : Bool) (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (m1TailIR ex H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      m1TailF ex m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  cases ex
  · exact cpTailXIR_evalM m hok k ux ρ
  · exact cpTailEIR_evalM m hok k ux ρ

/-- The model of `m1InIR` in the mode `m`, with the kernel `K`, the tiny ends `tiny` below the word
`tW` of `|x|`, and the thresholds `loW` and `hiW` (words of `x`). -/
def m1InF (ex : Bool) (m : Mode) (K : Binary32 → Binary64) (Ein : List (Nat × Nat)) (tW : Nat)
    (tiny : BitVec 32 → Ends32) (loW hiW : Nat) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hiW : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits loW : Binary32) then endsW 0xbf800000#32 0xbf7fffff#32
      else if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 tW).toNat then tiny ux
      else m1TailF ex m Ein ux (K x)
    else endsW 0x7f7fffff#32 0x7f800000#32
  else
    if ux = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
    else if ux = 0xff800000#32 then endsW 0xbf800000#32 0xbf800000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR, with the kernel `ker` and the tiny ends `tinyIR` in the context `[ux, x]`. -/
def m1InIR (ex : Bool) (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash)
    (tW : Nat) (tinyIR : Exp [.u32, .f32] (.tup [.f32, .f32])) (loW hiW : Nat) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem "Finite x. From the upper threshold up: [largest float, +inf].") <|
     .ite (.lt (v# 1) (.f32 hiW))
      (.note (.rem "Below the lower threshold: [-1, -1 + 2^-24]. Tiny |x| has its own ends;") <|
       .note (.rem "else the kernel.") <|
       .ite (.lt (v# 1) (.f32 loW)) (endsWIR 0xbf800000#32 0xbf7fffff#32)
        (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 tW))) tinyIR
          (m1TailIR ex H Ein ker)))
      (endsWIR 0x7f7fffff#32 0x7f800000#32))
    (.note (.rem "x not finite: +inf gives +inf, -inf gives -1, NaN gives NaN.") <|
     .ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0xbf800000#32 0xbf800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The program. -/
def m1InFn (ex : Bool) (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash)
    (tW : Nat) (tinyIR : Exp [.u32, .f32] (.tup [.f32, .f32])) (loW hiW : Nat) (name : String) :
    Fn1I :=
  ⟨name, m1InIR ex ker Ein H tW tinyIR loW hiW⟩

/-- **The program in the mode `m` is the model**, for a kernel and tiny ends whose IR run as `K`
and `tiny`. -/
theorem m1InFn_runM (ex : Bool) (m : Mode) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ x : Binary32, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = K x)
    {tinyIR : Exp [.u32, .f32] (.tup [.f32, .f32])} {tiny : BitVec 32 → Ends32}
    (hT : ∀ ux x, tinyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      tiny ux)
    {Ein : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H Ein = true) (tW loW hiW : Nat)
    (name : String) (x : Binary32) :
    (m1InFn ex ker Ein H tW tinyIR loW hiW name).runM m x =
      ((m1InF ex m K Ein tW tiny loW hiW x).1, (m1InF ex m K Ein tW tiny loW hiW x).2.1) := by
  rw [Fn1I.runM]
  unfold m1InFn m1InIR m1InF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, m1TailIR_evalM ex m hok, hK, hT]
  split_ifs <;> rfl

/-- `[-1, -1 + 2^-24]` encloses strictly what lies strictly between them. -/
theorem neg_one_enclX {f : ℝ} (h1 : -1 < f) (h2 : f < -1 + 2 ^ (-24 : ℤ)) :
    EnclX (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0xbf7fffff) f := by
  obtain ⟨m1, m2⟩ := mone32_spec
  obtain ⟨q1, q2⟩ := of_decodes (w := 0xbf7fffff) (q := -(1 - 1 / 2 ^ 24)) (by decide +kernel)
  have hN := next_neg m1 (by rw [m2]; norm_num)
  rw [toNatBits_ofNatBits32 _ (by norm_num)] at hN
  have hq : val (ExecFloat.Binary.ofNatBits 0xbf7fffff : Binary32) = -1 + 2 ^ (-24 : ℤ) := by
    rw [q2]; push_cast; norm_num
  have hl0 : val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ≠ 0 := by rw [m2]; norm_num
  have hh0 : val (ExecFloat.Binary.ofNatBits 0xbf7fffff : Binary32) ≠ 0 := by rw [q2]; norm_num
  refine enclX_of ⟨.inr ⟨m1, by rw [m2]; exact h1.le⟩, .inr ⟨q1, by rw [hq]; exact h2.le⟩,
    fun z hz hlo hhi => ?_⟩ (fun z hz e => ?_) (fun _ _ e => absurd e hl0)
    (fun _ _ e => absurd e hh0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ m1) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ q1) (by decide)
    have := hN.2.2 z hz hlo; linarith only [this, hhi]
  · have := hN.2.2 z hz (by rw [m2, e]; exact h1)
    rw [hq, e] at this; linarith only [this, h2]

/-- **Every finite input**: the ends enclose `F(x)` strictly, from the facts of each range. -/
theorem m1InF_enclX {ex : Bool} {K : Binary32 → Binary64} {Ein : List (ℕ × ℕ)} {tW : ℕ}
    {tiny : BitVec 32 → Ends32} {loW hiW : ℕ} {F : ℝ → ℝ} (m : Mode)
    (hloF : Fin32 (ExecFloat.Binary.ofNatBits loW : Binary32))
    (hhiF : Fin32 (ExecFloat.Binary.ofNatBits hiW : Binary32))
    (hlo : ∀ x : Binary32, Fin32 x → val x < val (ExecFloat.Binary.ofNatBits loW : Binary32) →
      -1 < F (val x) ∧ F (val x) < -1 + 2 ^ (-24 : ℤ))
    (hhi : ∀ x : Binary32, Fin32 x → val (ExecFloat.Binary.ofNatBits hiW : Binary32) ≤ val x →
      EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000)
        (F (val x)))
    (htiny : ∀ x : Binary32, Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < tW →
      val (ExecFloat.Binary.ofNatBits loW : Binary32) ≤ val x →
      val x < val (ExecFloat.Binary.ofNatBits hiW : Binary32) →
      EnclX (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (F (val x)))
    (hbody : ∀ x : Binary32, Fin32 x → tW ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      val (ExecFloat.Binary.ofNatBits loW : Binary32) ≤ val x →
      val x < val (ExecFloat.Binary.ofNatBits hiW : Binary32) →
      EnclX (m1TailF ex m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (K x)).1
        (m1TailF ex m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (K x)).2.1 (F (val x)))
    (htW : tW < 2 ^ 32) {x : Binary32} (hx : Fin32 x) :
    EnclX (m1InF ex m K Ein tW tiny loW hiW x).1 (m1InF ex m K Ein tW tiny loW hiW x).2.1
      (F (val x)) := by
  have hw := bits32_lt x
  unfold m1InF
  dsimp only
  rw [ite_eq_left (fin_ax hx)]
  by_cases hh : x < (ExecFloat.Binary.ofNatBits hiW : Binary32)
  · rw [ite_eq_left hh]
    have hh' := (lt_iff hx hhiF).1 hh
    by_cases hl : x < (ExecFloat.Binary.ofNatBits loW : Binary32)
    · rw [ite_eq_left hl, endsW_eq]
      obtain ⟨a, b⟩ := hlo x hx ((lt_iff hx hloF).1 hl)
      exact neg_one_enclX a b
    · rw [ite_eq_right hl]
      have hl' : val (ExecFloat.Binary.ofNatBits loW : Binary32) ≤ val x :=
        not_lt.1 (fun h => hl ((lt_iff hx hloF).2 h))
      rw [word_abs_toNat _ hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htW]
      by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < tW
      · rw [ite_eq_left ht]; exact htiny x hx ht hl' hh'
      · rw [ite_eq_right ht]; exact hbody x hx (not_lt.1 ht) hl' hh'
  · rw [ite_eq_right hh, endsW_eq]
    exact hhi x hx (not_lt.1 (fun h => hh ((lt_iff hx hhiF).2 h)))

/-- The non-finite inputs. -/
theorem m1InF_special (ex : Bool) (m : Mode) (K : Binary32 → Binary64) (Ein : List (ℕ × ℕ)) (tW : ℕ)
    (tiny : BitVec 32 → Ends32) (loW hiW : ℕ) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (m1InF ex m K Ein tW tiny loW hiW x).1 = true ∧
        ExecFloat.Binary.isNaN (m1InF ex m K Ein tW tiny loW hiW x).2.1 = true) ∧
    m1InF ex m K Ein tW tiny loW hiW inf32 = endsW 0x7f800000#32 0x7f800000#32 ∧
    m1InF ex m K Ein tW tiny loW hiW ninf32 = endsW 0xbf800000#32 0xbf800000#32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hw := bits32_lt x
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold m1InF
    dsimp only
    rw [word_abs_toNat _ hw, hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)), ite_eq_right (hne _ (by decide))]
    decide
  · unfold m1InF inf32; simp +decide only [ite_true, ite_false]
  · unfold m1InF ninf32; simp +decide only [ite_true, ite_false]

/-! ## Facts for the bodies -/

/-- A finite nonzero binary32 has `|x| ≥ 2^-149`. -/
theorem abs_ge_m149 {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |val x| := by
  obtain ⟨m, e, hv, -, he⟩ := onGrid_val hx
  have he2 : (2 : ℝ) ^ e = 2 ^ (((e + 149).toNat : ℕ) : ℤ) * 2 ^ (-149 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  set k : ℤ := m * 2 ^ (e + 149).toNat with hk
  have hvk : val x = (k : ℝ) * 2 ^ (-149 : ℤ) := by
    rw [hv, hk, he2, zpow_natCast]; push_cast; ring
  have hk0 : k ≠ 0 := by rintro hk0; exact h0 (by rw [hvk, hk0]; simp)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  rw [hvk, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-149 : ℤ)]

/-- `|e^u - 1| ≥ 2^-149` for `|u| ≥ 1.38·2^-149`. -/
theorem abs_exp_sub_one_ge {u : ℝ} (h : 138 / 100 * 2 ^ (-149 : ℤ) ≤ |u|) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.exp u - 1| := by
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have h10 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 10 := by norm_num
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have he := Real.add_one_le_exp u
    rw [abs_of_nonneg (by linarith only [he, h0])]
    generalize (2 : ℝ) ^ (-149 : ℤ) = ε at h hp ⊢
    linarith only [he, h, hp]
  · rw [abs_of_neg h0] at h
    have he := Real.add_one_le_exp (-u)
    have hpos := Real.exp_pos (-u)
    have hlt1 : Real.exp u < 1 := Real.exp_lt_one_iff.2 h0
    rw [abs_of_neg (by linarith only [hlt1]), neg_sub]
    have hinv : Real.exp u = 1 / Real.exp (-u) := by rw [Real.exp_neg, one_div, inv_inv]
    have h1 : 1 - Real.exp u = (Real.exp (-u) - 1) / Real.exp (-u) := by
      rw [hinv]; field_simp
    rw [h1, le_div_iff₀ hpos]
    generalize (2 : ℝ) ^ (-149 : ℤ) = ε at h10 h hp ⊢
    generalize Real.exp (-u) = E at he hpos ⊢
    have a1 := mul_le_mul_of_nonneg_left he (by linarith only [h10] : (0 : ℝ) ≤ 1 - ε)
    have a2 := mul_le_mul_of_nonneg_left h (by linarith only [h10] : (0 : ℝ) ≤ 1 - ε)
    nlinarith

end Mathri.F32
