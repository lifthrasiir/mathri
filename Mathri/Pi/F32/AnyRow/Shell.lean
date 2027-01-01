/-
The promises of the programs of `Mathri.Pi.F32.AnyRow.Fn` (`arG`), from those of their parts: `sinG`, `cosG`,
`tanG`. `Q y v` is what the promise says of a result `y` where the function has the value `v` off its zeros and
poles: `F32.IsRound m v y` for `_cr`, `Acc32 (some p) y v` for `_pN`. The parts are the fast path where its
remainder is not zero (`MainOK`), the tiny inputs (`TinyOK`), and the cold program `g`.
-/
module

public import Mathri.Pi.F32.AnyRow.Red
public import Mathri.Pi.F32.CR.CellPoly.TanSpec
import Mathri.Pi.F32.CR.CellPoly.SinSpec
import Mathri.Pi.F32.CR.CellPoly.CosSpec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (near24)

/-- The magnitude word of `x`. -/
abbrev aw (x : Binary32) : ℕ := ExecFloat.Binary.toNatBits x % 2 ^ 31

/-- The promises, for a `Q`. -/
def SinQ (Q : Binary32 → ℝ → Prop) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n) → Q (f x) (Real.sin (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n → ExecFloat.Binary.toNatBits (f x) = zeroOf32 x) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)
def CosQ (Q : Binary32 → ℝ → Prop) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, F32.val x ≠ n + 1 / 2) →
    Q (f x) (Real.cos (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (f x) = 0) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)
def TanQ (Q : Binary32 → ℝ → Prop) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, 2 * F32.val x ≠ n) → Q (f x) (Real.tan (Real.pi * F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-! ## The cases -/

private theorem sub_lt {w l h : BitVec 32} (hw : w.toNat < 2 ^ 31) (hl : l.toNat ≤ h.toNat)
    (hh : h.toNat < 2 ^ 31) : (w - l).toNat < (h - l).toNat ↔ l.toNat ≤ w.toNat ∧ w.toNat < h.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega

private theorem axW_nat (x : Binary32) : (axW x).toNat = aw x := F32.ax_toNat x

/-- The remainder is not zero. -/
def RNe (d : Rd) (m : Mode) (x : Binary32) : Prop :=
  (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x)

/-- The rounded value of a tiny input. -/
def arTinyR (fn : PiFn) (m : Mode) (p0 : Bool) (x : Binary32) : Binary32 :=
  rndM m (if p0 then near24 (arTinyV fn m x) else arTinyV fn m x)

/-- **The cases of `arG`.** -/
private theorem arG_cases {fn : PiFn} {d : Rd} {k : Ker} {p0 : Bool} {exc : Option Exc} {hi : BitVec 32} {m : Mode}
    {g : Binary32 → Binary32} {x : Binary32} (h1 : (arLo fn).toNat ≤ hi.toNat) (h2 : hi.toNat ≤ 0x4b800000)
    (P : Binary32 → Prop)
    (hmain : (arLo fn).toNat ≤ aw x → aw x < hi.toNat → RNe d m x → ¬ inExc exc (axW x) = true → P (arF d k m x)) (hg : P (g x))
    (htiny : 0 < aw x → aw x < (arLo fn).toNat → (p0 = true → 2 ^ 23 ≤ aw x) → P (arTinyR fn m p0 x))
    (hbig : aw x < 0x7f800000 → (aw x = 0 ∨ 0x4b800000 ≤ aw x) → P (arBig fn x)) :
    P (arG fn d k p0 exc hi m g x) := by
  have hw : (axW x).toNat < 2 ^ 31 := by rw [axW_nat]; exact Nat.mod_lt _ (by norm_num)
  have hl1 : 1 ≤ (arLo fn).toNat := by cases fn <;> decide
  unfold arG
  simp only [sub_lt hw h1 (by omega), axW_nat]
  split_ifs with c1 c2 ce
  · exact hg
  · exact hmain c1.1 c1.2 c2 ce
  · exact hg
  unfold arOut
  change P (if _ then if _ then _ else if _ then _ else if _ then arTinyR fn m p0 x else _ else _)
  have e1 : (axW x - 1#32).toNat < (arLo fn - 1#32).toNat ↔ 1 ≤ aw x ∧ aw x < (arLo fn).toNat := by
    rw [← axW_nat]; exact sub_lt hw hl1 (by omega)
  have e2 : (axW x - 1#32).toNat < (0x7fffff#32).toNat ↔ 1 ≤ aw x ∧ aw x < 2 ^ 23 := by
    rw [← axW_nat]; exact sub_lt (h := 0x800000#32) hw (by decide) (by decide)
  simp only [e1, e2, sub_lt hw (show hi.toNat ≤ (0x4b800000#32).toNat from h2) (by decide), axW_nat,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl, show (0x4b800000#32).toNat = 0x4b800000 from rfl,
    Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with c3 c4 c5 c6
  · exact hg
  · exact hg
  · exact htiny (by omega) c6.2 (fun h => by by_contra hc; exact c5 ⟨h, c6.1, by omega⟩)
  · exact hbig c3 (by omega)
  · exact hg

/-! ## The sides -/

private theorem rne_pos {d : Rd} {m : Mode} {x : Binary32} (h : RNe d m x) (hf : F32.Fin32 (d.r m x)) :
    F32.val (d.r m x) ≠ 0 := by
  obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  unfold RNe at h
  rw [F32.lt_iff zf (F32.abs_fin hf), zv, F32.val_abs hf] at h
  push_cast at h
  exact abs_pos.1 h

private theorem below {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) (h : aw x < c) :
    |F32.val x| < F32.wordAbs32 c := pc_lt_word hx hc h

private theorem fin_lt {x : Binary32} {c : ℕ} (hc : c ≤ 0x7f800000) (h : aw x < c) : F32.Fin32 x :=
  (pc_fin_word x).2 (lt_of_lt_of_le h hc)

/-- The ends of the fast ranges. -/
def hiOf : PiFn → BitVec 32
  | .sin => 0x47800000#32
  | _ => 0x47000000#32

private theorem hi_ok (fn : PiFn) : (arLo fn).toNat ≤ (hiOf fn).toNat ∧ (hiOf fn).toNat ≤ 0x4b800000 := by
  cases fn <;> decide

private theorem main_fin {fn : PiFn} {x : Binary32} (h : aw x < (hiOf fn).toNat) :
    F32.Fin32 x ∧ |F32.val x| < if fn = .sin then 65536 else 32768 := by
  have hf : F32.Fin32 x := fin_lt (c := (hiOf fn).toNat) (by cases fn <;> decide) h
  refine ⟨hf, ?_⟩
  have := below hf (c := (hiOf fn).toNat) (by cases fn <;> decide) h
  cases fn <;> norm_num [hiOf, F32.wordAbs32] at this ⊢ <;> exact this

private theorem tiny_lt {fn : PiFn} {x : Binary32} (h : aw x < (arLo fn).toNat) :
    F32.Fin32 x ∧ |F32.val x| < 1 / 16384 := by
  have hf : F32.Fin32 x := fin_lt (c := (arLo fn).toNat) (by cases fn <;> decide) h
  refine ⟨hf, ?_⟩
  have h' : aw x < 0x38800000 := lt_of_lt_of_le h (by cases fn <;> decide)
  have := below hf (c := 0x38800000) (by norm_num) h'
  norm_num [F32.wordAbs32] at this ⊢; exact this

private theorem tiny_ne {fn : PiFn} {x : Binary32} (h0 : 0 < aw x) (h : aw x < (arLo fn).toNat) {n : ℤ} :
    2 * F32.val x ≠ n := by
  obtain ⟨hf, hb⟩ := tiny_lt h
  intro e
  have hx0 : F32.val x ≠ 0 := fun e => h0.ne' ((pc_zero_word hf).1 e)
  have b := abs_lt.1 hb
  have n1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by rw [← e]; linarith only [b.2])
  have n2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by rw [← e]; linarith only [b.1])
  have : n = 0 := by omega
  rw [this] at e; push_cast at e
  exact hx0 (by linarith only [e])

/-- At 0 and from `2^24` up `x` is an even integer. -/
private theorem big_even {x : Binary32} (h1 : aw x < 0x7f800000) (h2 : aw x = 0 ∨ 0x4b800000 ≤ aw x) :
    F32.Fin32 x ∧ ∃ k : ℤ, F32.val x = 2 * k := by
  have hf := fin_lt le_rfl h1
  refine ⟨hf, ?_⟩
  rcases h2 with h | h
  · exact ⟨0, by rw [(pc_zero_word hf).2 h]; simp⟩
  · exact pt_big_even hf (by rw [← wordAbs_24]; exact pc_ge_word hf (by norm_num) h)

/-- A multiple of `1/N` within `1/2` of `K` in units of it is `K`. -/
private theorem int_near {X : ℝ} {K n : ℤ} (h : |X - K| ≤ 1 / 2) (e : X = n) : K = n := by
  have a : |((n - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast; rw [← e]; exact h
  have b : ((|n - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
  have c : |n - K| < 1 := by exact_mod_cast b
  have := abs_lt.1 c; omega

/-- What the fast path gives where the remainder is not zero. -/
def MainOK (Q : Binary32 → ℝ → Prop) (V : ℝ → ℝ) (fn : PiFn) (d : Rd) (k : Ker) (exc : Option Exc) (m : Mode) : Prop :=
  ∀ x : Binary32, (arLo fn).toNat ≤ aw x → aw x < (hiOf fn).toNat → RNe d m x → ¬ inExc exc (axW x) = true → (∀ n : ℤ, 2 * F32.val x ≠ n) →
    Q (arF d k m x) (V (F32.val x))

/-- What the tiny inputs give. -/
def TinyOK (Q : Binary32 → ℝ → Prop) (V : ℝ → ℝ) (fn : PiFn) (p0 : Bool) (m : Mode) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → 0 < aw x → aw x < (arLo fn).toNat → (p0 = true → 2 ^ 23 ≤ aw x) →
    Q (arTinyR fn m p0 x) (V (F32.val x))

variable {Q : Binary32 → ℝ → Prop} {d : Rd} {k : Ker} {p0 : Bool} {exc : Option Exc} {m : Mode} {g : Binary32 → Binary32}

private theorem sRed_ne {fn : PiFn} (hr : SRed fn (d.r m) (d.i m)) {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < if fn = .cos then 32768 else 65536) (h : RNe d m x) (n : ℤ) : 2 * F32.val x ≠ n := by
  intro e
  obtain ⟨K, j, rf, rv, -, hK, -⟩ := hr x hx hb
  have := int_near (n := 32 * n) hK (by push_cast; linarith only [e])
  refine rne_pos h rf ?_
  rw [rv, this]; push_cast; linarith only [e]

/-- The remainder of a multiple of `1/4` is zero. -/
theorem tRed_ne4 (hr : TRed (d.r m) (d.i m)) {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < 32768) (h : RNe d m x) (n : ℤ) : 4 * F32.val x ≠ n := by
  intro e
  obtain ⟨K, j, rf, rv, -, hK, -⟩ := hr x hx hb
  have := int_near (n := 32 * n) hK (by push_cast; linarith only [e])
  refine rne_pos h rf ?_
  rw [rv, this]; push_cast; linarith only [e]

private theorem tRed_ne (hr : TRed (d.r m) (d.i m)) {x : Binary32} (hx : F32.Fin32 x)
    (hb : |F32.val x| < 32768) (h : RNe d m x) (n : ℤ) : 2 * F32.val x ≠ n := fun e =>
  tRed_ne4 hr hx hb h (2 * n) (by push_cast; linarith only [e])

/-- **`sinpi`.** -/
theorem sinG (hr : SRed .sin (d.r m) (d.i m)) (hg : SinQ Q g)
    (hM : MainOK Q (fun X => Real.sin (Real.pi * X)) .sin d k exc m)
    (hT : TinyOK Q (fun X => Real.sin (Real.pi * X)) .sin p0 m) : SinQ Q (arG .sin d k p0 exc (hiOf .sin) m g) := by
  obtain ⟨h1, h2⟩ := hi_ok .sin
  have ne : ∀ x, aw x < (hiOf .sin).toNat → RNe d m x → ∀ n : ℤ, 2 * F32.val x ≠ n := fun x a b => by
    obtain ⟨hf, hb⟩ := main_fin a
    exact sRed_ne hr hf (by simpa using hb) b
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · refine arG_cases h1 h2 (fun y => Q y _) (fun a b c e => hM x a b c e (ne x b c)) (hg.1 x hx hn)
      (fun a b c => hT x hx a b c) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    exact absurd hk (by have := hn (2 * k); push_cast at this; exact this)
  · refine arG_cases h1 h2 (fun y => ExecFloat.Binary.toNatBits y = zeroOf32 x)
      (fun a b c _ => absurd (show 2 * F32.val x = ((2 * n : ℤ) : ℝ) by rw [hn]; push_cast; ring) (ne x b c _))
      (hg.2.1 x hx n hn)
      (fun a b _ => absurd (show 2 * F32.val x = ((2 * n : ℤ) : ℝ) by rw [hn]; push_cast; ring) (tiny_ne a b))
      (fun _ _ => pc_zero_of x)
  · refine arG_cases h1 h2 (fun y => ExecFloat.Binary.isNaN y = true) (fun _ b _ _ => absurd (main_fin b).1 hx)
      (hg.2.2 x hx) (fun _ b _ => absurd (tiny_lt b).1 hx) (fun a b => absurd (big_even a b).1 hx)

/-- **`cospi`**: `Q1` says that `Q` holds of 1 where the value is 1. -/
theorem cosG (hr : SRed .cos (d.r m) (d.i m)) (hg : CosQ Q g)
    (Q1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hM : MainOK Q (fun X => Real.cos (Real.pi * X)) .cos d k exc m)
    (hT : TinyOK Q (fun X => Real.cos (Real.pi * X)) .cos p0 m) : CosQ Q (arG .cos d k p0 exc (hiOf .cos) m g) := by
  obtain ⟨h1, h2⟩ := hi_ok .cos
  have ne : ∀ x, aw x < (hiOf .cos).toNat → RNe d m x → ∀ n : ℤ, 2 * F32.val x ≠ n := fun x a b => by
    obtain ⟨hf, hb⟩ := main_fin a
    exact sRed_ne hr hf (by simpa using hb) b
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · refine arG_cases h1 h2 (fun y => Q y _) (fun a b c e => hM x a b c e (ne x b c)) (hg.1 x hx hn)
      (fun a b c => hT x hx a b c) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    rw [hk, show Real.pi * (2 * (k : ℝ)) = k * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
    exact Q1
  · have e : 2 * F32.val x = ((2 * n + 1 : ℤ) : ℝ) := by rw [hn]; push_cast; ring
    refine arG_cases h1 h2 (fun y => ExecFloat.Binary.toNatBits y = 0) (fun a b c _ => absurd e (ne x b c _))
      (hg.2.1 x hx n hn) (fun a b _ => absurd e (tiny_ne a b)) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    rw [hk] at e
    have : (4 * k : ℤ) = 2 * n + 1 := by exact_mod_cast (show ((4 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) by
      rw [← e]; push_cast; ring)
    omega
  · refine arG_cases h1 h2 (fun y => ExecFloat.Binary.isNaN y = true) (fun _ b _ _ => absurd (main_fin b).1 hx)
      (hg.2.2 x hx) (fun _ b _ => absurd (tiny_lt b).1 hx) (fun a b => absurd (big_even a b).1 hx)

/-- **`tanpi`.** -/
theorem tanG (hr : TRed (d.r m) (d.i m)) (hg : TanQ Q g)
    (hM : MainOK Q (fun X => Real.tan (Real.pi * X)) .tan d k exc m)
    (hT : TinyOK Q (fun X => Real.tan (Real.pi * X)) .tan p0 m) : TanQ Q (arG .tan d k p0 exc (hiOf .tan) m g) := by
  obtain ⟨h1, h2⟩ := hi_ok .tan
  have ne : ∀ x, aw x < (hiOf .tan).toNat → RNe d m x → ∀ n : ℤ, 2 * F32.val x ≠ n := fun x a b => by
    obtain ⟨hf, hb⟩ := main_fin a
    exact tRed_ne hr hf (by simpa using hb) b
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · refine arG_cases h1 h2 (fun y => Q y _) (fun a b c e => hM x a b c e (ne x b c)) (hg.1 x hx hn)
      (fun a b c => hT x hx a b c) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    exact absurd (show 2 * F32.val x = ((4 * k : ℤ) : ℝ) by rw [hk]; push_cast; ring) (hn _)
  · have e : 2 * F32.val x = ((2 * n : ℤ) : ℝ) := by rw [hn]; push_cast; ring
    refine arG_cases h1 h2 (fun y => ExecFloat.Binary.toNatBits y = _) (fun a b c _ => absurd e (ne x b c _))
      (hg.2.1 x hx n hn) (fun a b _ => absurd e (tiny_ne a b)) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    have hz : ExecFloat.Binary.toNatBits (arBig .tan x) = zeroOf32 x := pc_zero_of x
    have hk2 : n = 2 * k := by exact_mod_cast (show (n : ℝ) = ((2 * k : ℤ) : ℝ) by rw [← hn, hk]; push_cast; ring)
    have hw := F32.bits32_lt x
    rw [hz, zeroOf32]; omega
  · have e : 2 * F32.val x = ((2 * n + 1 : ℤ) : ℝ) := by rw [hn]; push_cast; ring
    refine arG_cases h1 h2 (fun y => ExecFloat.Binary.toNatBits y = _) (fun a b c _ => absurd e (ne x b c _))
      (hg.2.2.1 x hx n hn) (fun a b _ => absurd e (tiny_ne a b)) (fun a b => ?_)
    obtain ⟨-, k, hk⟩ := big_even a b
    rw [hk] at e
    have : (4 * k : ℤ) = 2 * n + 1 := by exact_mod_cast (show ((4 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) by
      rw [← e]; push_cast; ring)
    omega
  · refine arG_cases h1 h2 (fun y => ExecFloat.Binary.isNaN y = true) (fun _ b _ _ => absurd (main_fin b).1 hx)
      (hg.2.2.2 x hx) (fun _ b _ => absurd (tiny_lt b).1 hx) (fun a b => absurd (big_even a b).1 hx)

/-! ## What the fast paths have to show -/

/-- The value, its row, and its least size in the fast range of `sinpi` and `cospi`. -/
theorem sMain {fn : PiFn} (hfn : fn ≠ .tan) (hr : SRed fn (d.r m) (d.i m)) {x : Binary32}
    (h1 : (arLo fn).toNat ≤ aw x) (h2 : aw x < (hiOf fn).toNat) (h3 : RNe d m x) :
    F32.Fin32 x ∧ |F32.val x| < 65536 ∧ ∃ j : ℕ, (d.i m x).toNat = 8 * j ∧ j < 128 ∧ Fin64 (extM m (d.r m x)) ∧
      |val (extM m (d.r m x))| ≤ 1 / 128 ∧
      Real.sin (Real.pi * (j / 64 + val (extM m (d.r m x)))) =
        Real.sin (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) ∧
      1 / 2 ^ 53 ≤ |Real.sin (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0))| := by
  obtain ⟨hx, hb⟩ := main_fin h2
  have hb' : |F32.val x| < if fn = .cos then 32768 else 65536 := by
    cases fn
    · simpa using hb
    · simpa using hb
    · exact absurd rfl hfn
  obtain ⟨K, j, rf, rv, rb, hK, hi, hj, hjK⟩ := hr x hx hb'
  obtain ⟨ef, ev⟩ := extM_spec m rf
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if fn = .cos then 32 else 0) - 128 * t :=
    ⟨(K + (if fn = .cos then 32 else 0)) / 128, by omega⟩
  have hjr : (j : ℝ) = K + (if fn = .cos then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
  have e : Real.sin (Real.pi * (j / 64 + val (extM m (d.r m x)))) =
      Real.sin (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) := by
    rw [ev, rv, hjr]
    rw [← Real.sin_sub_int_mul_two_pi (Real.pi * (F32.val x + if fn = .cos then 1 / 2 else 0)) t]
    congr 1
    split_ifs <;> push_cast <;> ring
  have hlo : (2 : ℝ) ^ (-29 : ℤ) ≤ |F32.val x| := by
    rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (le_trans (by cases fn <;> decide) h1)
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-29) hlo
  have hr0 := rne_pos h3 rf
  have hrg : 1 / 2 ^ 52 ≤ |F32.val (d.r m x)| := by
    have er : F32.val (d.r m x) = ((n - K * 2 ^ 46 : ℤ) : ℝ) * (1 / 2 ^ 52) := by
      rw [rv, hn]; push_cast; norm_num; ring
    rw [er] at hr0 ⊢
    have hz : n - K * 2 ^ 46 ≠ 0 := by intro h; rw [h] at hr0; simp at hr0
    have : (1 : ℝ) ≤ |((n - K * 2 ^ 46 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 52)]
    exact le_mul_of_one_le_left (by norm_num) this
  have hp := Mathri.Sin.Row.phi_le_sin hj (r := val (extM m (d.r m x))) (by rw [ev]; exact rb.trans (by norm_num))
  rw [e] at hp
  have hb2 : |F32.val x| < 65536 := hb'.trans_le (by split_ifs <;> norm_num)
  refine ⟨hx, hb2, j, hi, hj, ef, by rw [ev]; exact rb, e, ?_⟩
  rw [ev] at hp
  have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (F32.val (d.r m x)))
  linarith only [this, hp, hrg]

/-- The same for `tanpi`. -/
theorem tMain (hr : TRed (d.r m) (d.i m)) {x : Binary32} (h1 : (arLo .tan).toNat ≤ aw x)
    (h2 : aw x < (hiOf .tan).toNat) (h3 : RNe d m x) :
    F32.Fin32 x ∧ |F32.val x| < 32768 ∧ ∃ j : ℕ, (d.i m x).toNat = 4 * j ∧ j < 128 ∧ Fin64 (extM m (d.r m x)) ∧
      |val (extM m (d.r m x))| ≤ 1 / 256 ∧
      Real.tan (Real.pi * (j / 128 + val (extM m (d.r m x)))) = Real.tan (Real.pi * F32.val x) ∧
      |Real.sin (Real.pi * (j / 128 + val (extM m (d.r m x))))| = |Real.sin (Real.pi * F32.val x)| ∧
      |Real.cos (Real.pi * (j / 128 + val (extM m (d.r m x))))| = |Real.cos (Real.pi * F32.val x)| ∧
      1 / 2 ^ 53 ≤ |Real.sin (Real.pi * F32.val x)| := by
  obtain ⟨hx, hb⟩ := main_fin h2
  have hb' : |F32.val x| < 32768 := by simpa using hb
  obtain ⟨K, j, rf, rv, rb, hK, hi, hj, hjK⟩ := hr x hx hb'
  obtain ⟨ef, ev⟩ := extM_spec m rf
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K - 128 * t := ⟨K / 128, by omega⟩
  have hjr : (j : ℝ) = K - 128 * t := by exact_mod_cast ht
  have eA : Real.pi * (j / 128 + val (extM m (d.r m x))) = Real.pi * F32.val x - t * Real.pi := by
    rw [ev, rv, hjr]; ring
  have es : |Real.sin (Real.pi * F32.val x - t * Real.pi)| = |Real.sin (Real.pi * F32.val x)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have ec : |Real.cos (Real.pi * F32.val x - t * Real.pi)| = |Real.cos (Real.pi * F32.val x)| := by
    rw [Real.cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hlo : (2 : ℝ) ^ (-29 : ℤ) ≤ |F32.val x| := by
    rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) h1
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-29) hlo
  have hr0 := rne_pos h3 rf
  have hrg : 1 / 2 ^ 52 ≤ |F32.val (d.r m x)| := by
    have er : F32.val (d.r m x) = ((n - K * 2 ^ 45 : ℤ) : ℝ) * (1 / 2 ^ 52) := by
      rw [rv, hn]; push_cast; norm_num; ring
    rw [er] at hr0 ⊢
    have hz : n - K * 2 ^ 45 ≠ 0 := by intro h; rw [h] at hr0; simp at hr0
    have : (1 : ℝ) ≤ |((n - K * 2 ^ 45 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 52)]
    exact le_mul_of_one_le_left (by norm_num) this
  have hp := Mathri.Tan.Row.phi_le_sin (by omega : j < 192) (r := val (extM m (d.r m x)))
    (by rw [ev]; exact rb.trans (by norm_num))
  rw [eA, es] at hp
  refine ⟨hx, hb', j, hi, hj, ef, by rw [ev]; exact rb, by rw [eA]; exact Real.tan_sub_int_mul_pi _ _,
    by rw [eA]; exact es, by rw [eA]; exact ec, ?_⟩
  rw [ev] at hp
  have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (F32.val (d.r m x)))
  linarith only [this, hp, hrg]

end Mathri.Pi.AnyRow
