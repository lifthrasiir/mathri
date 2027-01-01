/-
The cells of `mathri_erff_cr` and `mathri_erfcf_cr` (`Mathri.Erf.F32.CR.Estrin.Fn`) in the caller's mode,
for the modes other than round-to-nearest (docs/erff.md):

    0 < |x| < bound:   s = x + 1.5·2^13                       rounded in the mode, a multiple of 2^-10
                       q = (word(s) + 2^(σ-1)) >> σ           the nearest cell, on integers
                       t = float(q << σ) - 1.5·2^13           its centre, exact
                       h = (double)x - (double)t              exact, |h| ≤ 2^(σ-11) + 2^-10
                       (float)(c₀ + … + c₇h⁷)                 the row of the cell, by Estrin's scheme
    otherwise:         the program `g` of every mode

The sum `s` has ten bits after the binary point, so that the direction in which it was rounded moves the
argument by `2^-10` at most and never by half a cell. `dir_red` is the reduction.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.Erf.EstrinFmaM
public import Mathri.Exp2.F32.CR.RedM
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F64.EFT
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.FastM (wBig)

/-- An instance: cells of width `2^(σ-10)`, the first centred on `-J·2^(σ-10)`, the word of the bound of
`|x|`, whether the constant is added last (`Mathri.Erf.Tr.est8d`), an input to leave out, and the rows. -/
structure DirW where
  σ : ℕ
  J : ℕ
  W : ℕ
  l : Bool
  X : Option (BitVec 32)
  T : List (BitVec 64)

/-- The word of `1.5·2^13`. -/
def dirM : ℕ := 0x46400000

/-- What the bound is compared with: twice the word of `|x|` less one, and the largest word for the input
left out. -/
def dirKey (X : Option (BitVec 32)) (ux : BitVec 32) : BitVec 32 :=
  match X with
  | none => ux <<< 1 - 1#32
  | some w => if ux = w then 0xffffffff#32 else ux <<< 1 - 1#32

/-- Its IR, on `[x]`. -/
def dirKeyIR (X : Option (BitVec 32)) : Exp [.f32] .u32 :=
  match X with
  | none => .isub (.shl (.bits (v# 0)) 1) (.word 1#32)
  | some w => .ite (.eq (.bits (v# 0)) (.word w)) (.word 0xffffffff#32) (.isub (.shl (.bits (v# 0)) 1) (.word 1#32))

theorem dirKeyIR_evalM (X : Option (BitVec 32)) (m : Mode) (pool : Nat → Binary32) (x : Binary32) :
    (dirKeyIR X).evalM m pool (.cons x .nil) = dirKey X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  cases X with
  | none => rfl
  | some w => simp only [dirKeyIR, dirKey, Exp.evalM, Env.get, decide_eq_true_eq]

/-- Whether `0 < |x| < bound`, on the word of `x`. -/
def dirIn (D : DirW) (x : Binary32) : Prop :=
  (dirKey D.X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat < (BitVec.ofNat 32 (2 * D.W - 1)).toNat

instance (D : DirW) (x : Binary32) : Decidable (dirIn D x) := by unfold dirIn; infer_instance

/-- The cell of `x`, before the first one is subtracted. -/
def dirQ (D : DirW) (m : Mode) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits dirM) m)) + BitVec.ofNat 32 (2 ^ (D.σ - 1))) >>> D.σ

/-- The row of `x`. -/
def dirI (D : DirW) (m : Mode) (x : Binary32) : BitVec 32 :=
  dirQ D m x - BitVec.ofNat 32 (dirM / 2 ^ D.σ - D.J)

/-- The reduced argument. -/
def dirH (D : DirW) (m : Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.sub (extM m x) (extM m (ExecFloat.Binary.sub
    (ExecFloat.Binary.ofNatBits (dirQ D m x <<< D.σ).toNat) (ExecFloat.Binary.ofNatBits dirM) m)) m

/-- The scheme. -/
def dirS (l : Bool) : Tr := if l then .est8d else .est8

theorem dirS_real (l : Bool) (h : ℝ) {cs : List ℚ} (hl : cs.length = 8) :
    (dirS l).real h cs = Mathri.Real.pv cs h := by
  cases l
  · exact Tr.est8_real h hl
  · exact Tr.est8d_real h hl

/-- The kernel. -/
def dirKer (D : DirW) (m : Mode) (x : Binary32) : Binary64 :=
  (dirS D.l).fltFM m (dirH D m x) (rowOf D.T (dirI D m x))

/-- The scheme's IR, in the context `[h, i, …]`. -/
def est8dIR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "The polynomial of degree 7 of the row r in h: c0 + h*g(h), g by Estrin's scheme.") <|
  .let_ "r" (.shl (v# 1) 3) <|
  .let_ "h2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  -- [h4, h2, r, h, i, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .ofBits64 (.table "" T (.iadd (v# 2) (.word (BitVec.ofNat 32 n))))
  .let_ "g" (.fma64 (v# 0) (.fma64 (v# 1) (c 7) (.fma64 (v# 3) (c 6) (c 5)))
    (.fma64 (v# 1) (.fma64 (v# 3) (c 4) (c 3)) (.fma64 (v# 3) (c 2) (c 1)))) <|
  .fma64 (v# 4) (v# 0) (.ofBits64 (.table "" T (.iadd (v# 3) (.word (BitVec.ofNat 32 0)))))

theorem est8dIR_evalM (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (h : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (est8dIR T).evalM m pool (.cons h (.cons i ρ)) = Tr.est8d.fltFM m h (rowOf T i) := by
  simp only [Tr.est8d, Tr.est7, Tr.h4, Tr.h2, Tr.fltFM,
    rowOf_getD T i (show 0 < 8 by norm_num), rowOf_getD T i (show 1 < 8 by norm_num),
    rowOf_getD T i (show 2 < 8 by norm_num), rowOf_getD T i (show 3 < 8 by norm_num),
    rowOf_getD T i (show 4 < 8 by norm_num), rowOf_getD T i (show 5 < 8 by norm_num),
    rowOf_getD T i (show 6 < 8 by norm_num), rowOf_getD T i (show 7 < 8 by norm_num)]
  simp only [est8dIR, Exp.evalM, Env.get, f64w]

/-- The scheme's IR of either kind. -/
def dirSIR {Γ : List Ty} (l : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  if l then est8dIR T else estIR true T

theorem dirSIR_evalM (l : Bool) (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (h : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (dirSIR l T).evalM m pool (.cons h (.cons i ρ)) = (dirS l).fltFM m h (rowOf T i) := by
  cases l
  · simp only [dirSIR, dirS, Bool.false_eq_true, ite_false, Tr.est8, Tr.quad, Tr.h4, Tr.h2, Tr.fltFM, Nat.reduceAdd,
      rowOf_getD T i (show 0 < 8 by norm_num), rowOf_getD T i (show 1 < 8 by norm_num),
      rowOf_getD T i (show 2 < 8 by norm_num), rowOf_getD T i (show 3 < 8 by norm_num),
      rowOf_getD T i (show 4 < 8 by norm_num), rowOf_getD T i (show 5 < 8 by norm_num),
      rowOf_getD T i (show 6 < 8 by norm_num), rowOf_getD T i (show 7 < 8 by norm_num)]
    simp only [estIR, fmaIR, ite_true, Exp.evalM, Env.get, Nat.reduceAdd, f64w]
  · exact est8dIR_evalM T m pool h i ρ

/-- The program: the cells in the caller's mode, and elsewhere the function `g`, called `slow`. -/
def dirBody (D : DirW) (slow : String) (g : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "The other modes, in the caller's: 0 < |x| < the bound of the table.") <|
  .ite (.expect (.ult (dirKeyIR D.X) (.word (BitVec.ofNat 32 (2 * D.W - 1)))) true)
    (.note (.rem
        "s = x + 1.5*2^13 is a multiple of 2^-10, rounded up or down. Rounding its word \
          gives the cell q nearest to x in any mode; t is its center, h = x - t exact.") <|
      .let_ "s" (.add (v# 0) (.f32 dirM)) <|
      .let_ "q" (.shr (.iadd (.bits (v# 0)) (.word (BitVec.ofNat 32 (2 ^ (D.σ - 1))))) D.σ) <|
      .let_ "i" (.isub (v# 0) (.word (BitVec.ofNat 32 (dirM / 2 ^ D.σ - D.J)))) <|
      .rnd (.let_ "h" (.sub64 (.ext (v# 3)) (.ext (.sub (.ofBits (.shl (v# 1) D.σ)) (.f32 dirM))))
        (dirSIR D.l D.T)))
    (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g (.tcons (v# 0) .tnil))

/-- The program. -/
def dirFn (D : DirW) (slow : String) (g : Fn1) (name : String) : Fn1 := ⟨name, dirBody D slow g.body⟩

/-- **The program is its model.** -/
theorem dirFn_runM (D : DirW) (slow : String) (g : Fn1) (name : String) (m : Mode) (x : Binary32) :
    (dirFn D slow g name).runM m x = if dirIn D x then rndM m (dirKer D m x) else g.runM m x := by
  simp only [Fn1.runM, dirFn, dirBody, Exp.evalM, Env.get, decide_eq_true_eq, dirSIR_evalM, dirKeyIR_evalM, Env.pushT]
  rfl

/-- The program of both: to nearest the cells of `Mathri.Erf.estRnFn`, in the other modes these. -/
def estDirFn (W : EstW) (D : DirW) (slow : String) (g : Fn1) (name : String) : Fn1 :=
  F32.dualFn name (estRnFn W slow g name) (dirFn D slow g name)

theorem estDirFn_runM (W : EstW) (D : DirW) (slow : String) (g : Fn1) (name : String) (m : Mode) :
    (estDirFn W D slow g name).runM m =
      if m = .nearest then (estRnFn W slow g name).run else (dirFn D slow g name).runM m :=
  F32.dualFn_runM _ _ _ _

/-! ## The reduction -/

/-- What `dirIn` says: `x` is finite, not zero, and below the bound. -/
theorem dirIn_spec {D : DirW} (hW : D.W < 2 ^ 31) {x : Binary32} (h : dirIn D x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < D.W := by
  have hb := F32.bits32_lt x
  unfold dirIn at h
  replace h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) <<< 1 - 1#32).toNat <
      (BitVec.ofNat 32 (2 * D.W - 1)).toNat := by
    revert h
    unfold dirKey
    cases D.X with
    | none => exact id
    | some w =>
      dsimp only
      split_ifs
      · intro h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
      · exact id
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq] at h
  omega

private theorem centre {D : DirW} (hσ : D.σ = 5 ∨ D.σ = 6) {j : ℤ} (hj : |j| ≤ 200) (m : Mode) :
    F32.Fin32 (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (dirM + j * 2 ^ D.σ).toNat)
        (ExecFloat.Binary.ofNatBits dirM) m : Binary32) ∧
      F32.val (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (dirM + j * 2 ^ D.σ).toNat)
        (ExecFloat.Binary.ofNatBits dirM) m : Binary32) = j * 2 ^ D.σ / 1024 := by
  obtain ⟨j1, j2⟩ := abs_le.1 hj
  have hH : (2 : ℤ) ^ D.σ = 32 ∨ (2 : ℤ) ^ D.σ = 64 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set k : ℤ := j * 2 ^ D.σ with hk
  have hkb : |k| ≤ 12800 := by rw [abs_le]; rcases hH with h | h <;> rw [hk, h] <;> constructor <;> omega
  obtain ⟨k1, k2⟩ := abs_le.1 hkb
  obtain ⟨F, hF⟩ : ∃ F : ℕ, (F : ℤ) = 4194304 + k := ⟨(4194304 + k).toNat, by omega⟩
  have hv := F32.val32_ofNatBits_normal false 140 F (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at hv
  have hw : (dirM + k).toNat = 140 * 2 ^ 23 + F := by unfold dirM; omega
  rw [hw]
  have hF' : ((2 ^ 23 + F : ℕ) : ℝ) = ((12582912 + k : ℤ) : ℝ) := by
    have : ((2 ^ 23 + F : ℕ) : ℤ) = 12582912 + k := by push_cast; omega
    exact_mod_cast this
  have := Mathri.FastM.big_sub m (b := 10) le_rfl hv.1 (k := k) (by omega)
    (by rw [hv.2, hF']; norm_num)
  rw [show wBig 10 = dirM from rfl] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [hk]; push_cast
  rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num]; ring

/-- **The reduction**, in any mode. -/
theorem dir_red (m : Mode) {D : DirW} (hσ : D.σ = 5 ∨ D.σ = 6) (hJ : D.J ≤ 200) {x : Binary32}
    (hx : F32.Fin32 x) (hb : |F32.val x| ≤ 4) :
    ∃ j : ℤ, |F32.val x - j * 2 ^ D.σ / 1024| ≤ 2 ^ D.σ / 2048 + 1 / 1024 ∧
      (0 ≤ D.J + j → (dirI D m x).toNat = D.J + j) ∧
      Fin64 (dirH D m x) ∧ val (dirH D m x) = F32.val x - j * 2 ^ D.σ / 1024 := by
  have hH : (2 : ℤ) ^ D.σ = 32 ∧ (2 : ℕ) ^ D.σ = 32 ∧ (2 : ℕ) ^ (D.σ - 1) = 16 ∧ (2 : ℝ) ^ D.σ = 32 ∨
      (2 : ℤ) ^ D.σ = 64 ∧ (2 : ℕ) ^ D.σ = 64 ∧ (2 : ℕ) ^ (D.σ - 1) = 32 ∧ (2 : ℝ) ^ D.σ = 64 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  obtain ⟨hBf, hBv⟩ := Mathri.FastM.big_spec (b := 10) le_rfl
  rw [show wBig 10 = dirM from rfl] at hBf hBv
  obtain ⟨hsf, hsv⟩ := Mathri.FastM.addM32_spec m hx hBf (by
    rw [hBv]
    refine (abs_add_le _ _).trans ?_
    have : (4 : ℝ) + |12582912 * (2 : ℝ) ^ (-((10 : ℕ) : ℤ))| ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hb])
  rw [hBv] at hsv
  obtain ⟨k, -, hkx, -, -, hbits⟩ := Mathri.FastM.big_round m (b := 10) le_rfl
    (by norm_num; linarith only [hb]) hsv
  rw [show wBig 10 = dirM from rfl] at hbits
  have hkb : |k| ≤ 4097 := by
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (F32.val x * 2 ^ 10)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)] at h1
    have : |(k : ℝ)| ≤ 4097 := by norm_num at h1 hkx ⊢; linarith only [h1, hkx, hb]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  obtain ⟨k1, k2⟩ := abs_le.1 hkb
  set S : ℕ := ExecFloat.Binary.toNatBits (ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits dirM) m)
    with hS
  have hSk : (S : ℤ) = dirM + k := hbits
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (k + 2 ^ (D.σ - 1)) / 2 ^ D.σ := ⟨_, rfl⟩
  have hσ1 : (2 : ℤ) ^ (D.σ - 1) = ((2 ^ (D.σ - 1) : ℕ) : ℤ) := by push_cast; rfl
  have hQ : ((dirQ D m x).toNat : ℤ) = dirM / 2 ^ D.σ + j := by
    unfold dirQ
    rw [← hS, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, hj, hσ1]
    unfold dirM at hSk ⊢
    rcases hH with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> rw [a, b, c] <;> push_cast <;> omega
  have hjb : |j| ≤ 200 := by
    rw [abs_le, hj, hσ1]
    rcases hH with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> rw [a, c] <;> push_cast <;> omega
  obtain ⟨j1, j2⟩ := abs_le.1 hjb
  -- the distance
  have hd : |F32.val x - j * 2 ^ D.σ / 1024| ≤ 2 ^ D.σ / 2048 + 1 / 1024 := by
    have h1 : |(k : ℝ) - j * 2 ^ D.σ| ≤ 2 ^ D.σ / 2 := by
      have : |2 * (k - j * 2 ^ D.σ)| ≤ 2 ^ D.σ := by
        rw [abs_le, hj, hσ1]
        rcases hH with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> rw [a, c] <;> push_cast <;> omega
      have h2 : |2 * ((k : ℝ) - j * 2 ^ D.σ)| ≤ 2 ^ D.σ := by exact_mod_cast this
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith only [h2]
    have h3 : F32.val x - j * 2 ^ D.σ / 1024 =
        ((F32.val x * 2 ^ 10 - k) + (k - j * 2 ^ D.σ)) / 1024 := by ring
    rw [h3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024), div_le_iff₀ (by norm_num)]
    exact (abs_add_le _ _).trans ((add_le_add hkx h1).trans (le_of_eq (by ring)))
  refine ⟨j, hd, fun h0 => ?_, ?_⟩
  · unfold dirI
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold dirM at hQ ⊢
    rcases hH with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> rw [a] at hQ <;> rw [b] <;> push_cast at hQ ⊢ <;> omega
  -- the centre
  have hc : (dirQ D m x <<< D.σ).toNat = (dirM + j * 2 ^ D.σ).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold dirM at hQ ⊢
    rcases hH with ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩ <;> rw [a] at hQ ⊢ <;> rw [b] <;> push_cast at hQ ⊢ <;> omega
  obtain ⟨tf, tv⟩ := centre hσ hjb m
  unfold dirH
  rw [hc]
  obtain ⟨xf, xv⟩ := extM_spec m hx
  obtain ⟨tf', tv'⟩ := extM_spec m tf
  rw [tv] at tv'
  have hHr : (32 : ℝ) ≤ 2 ^ D.σ ∧ (2 : ℝ) ^ D.σ ≤ 64 := by
    rcases hH with ⟨-, -, -, a⟩ | ⟨-, -, -, a⟩ <;> rw [a] <;> norm_num
  have hsmall : |F32.val x - j * 2 ^ D.σ / 1024| ≤ 1 := by linarith only [hd, hHr.2]
  have := subM_exact m xf tf' (by rw [xv, tv']; exact hsmall.trans (one_le_zpow₀ (by norm_num) (by norm_num))) (by
    rw [xv, tv']
    by_cases h0 : j = 0
    · rw [h0]; simp only [Int.cast_zero, zero_mul, zero_div, sub_zero]
      rw [← xv]; exact onGrid_val xf
    · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have hlow : (2 : ℝ) ^ (-7 : ℤ) ≤ |F32.val x| := by
        have h1 := abs_sub_abs_le_abs_sub (j * (2 : ℝ) ^ D.σ / 1024) (F32.val x)
        rw [abs_sub_comm, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D.σ),
          abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
        have h2 := mul_le_mul_of_nonneg_right hj1 (by positivity : (0 : ℝ) ≤ 2 ^ D.σ)
        norm_num
        linarith only [h1, h2, hd, hHr.1]
      obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) _ hlow
      obtain ⟨A, hA⟩ : ∃ A : ℤ, (A : ℝ) = j * 2 ^ D.σ * 2 ^ 20 := ⟨j * 2 ^ D.σ * 2 ^ 20, by push_cast; ring⟩
      have e : F32.val x - j * 2 ^ D.σ / 1024 = ((n - A : ℤ) : ℝ) * 2 ^ (-30 : ℤ) := by
        rw [hn]; push_cast; rw [hA]; norm_num; ring
      rw [e] at hsmall ⊢
      refine onGrid_of_int _ _ ?_ (by norm_num)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-30 : ℤ))] at hsmall
      have : |((n - A : ℤ) : ℝ)| ≤ 2 ^ 30 := by norm_num at hsmall ⊢; linarith only [hsmall]
      rw [← Int.cast_abs] at this
      have : |n - A| ≤ 2 ^ 30 := by exact_mod_cast this
      exact this.trans_lt (by norm_num))
  rw [xv, tv'] at this
  exact this

end Mathri.Erf
