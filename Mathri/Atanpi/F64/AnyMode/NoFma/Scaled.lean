/-
The SPMD directed path of asinpi_cr without FMA. On tiny normal inputs replace
the 64 by 192 bit integer product with the ordinary double-double and its
rounding test, scaled by 2^256. The original and scaled results are normal.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Spec
public import Mathri.Atanpi.F64.AnyMode.NoFma.WordRound
import Mathri.F64.ModeZiv
import Mathri.F64.ModeOut
import Mathri.F64.ModeEnds
import Mathri.F64.ModeDD
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Directed
import Mathri.Real.ArcsinTaylor
import Mathri.Atanpi.F64.AnyMode.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.Scaled

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

def wUp : Nat := 0x4ff0000000000000
def wDown : Nat := 0x2ff0000000000000

private theorem constants :
    Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (256 : ℤ) ∧
    Fin64 (d64 wDown) ∧ val (d64 wDown) = 2 ^ (-256 : ℤ) := by
  have u := of_decodes (w := wUp) (q := 2 ^ 256) (by decide +kernel)
  have d := of_decodes (w := wDown) (q := 1 / 2 ^ 256) (by decide +kernel)
  exact ⟨u.1, by rw [show val (d64 wUp) = _ from u.2]; norm_num,
    d.1, by rw [show val (d64 wDown) = _ from d.2]; norm_num⟩

private theorem near {x : ℝ} (lo : 1 / 2 ^ 1019 ≤ |x|) (hi : |x| ≤ 1 / 2 ^ 500) :
    |x| ≤ |arcsin x| ∧ |arcsin x| ≤ 2 * |x| ∧ |x - arcsin x| ≤ |x| / 2 ^ 120 := by
  have h : 0 < |x| := lt_of_lt_of_le (by norm_num) lo
  have h' : |x| ≤ 1 / 4096 := hi.trans (by norm_num)
  obtain ⟨a,b⟩ := Mathri.Real.arcsin_taylor3 h h'
  have p := pow_nonneg h.le 3
  have sq : |x| ^ 2 ≤ 1 / 2 ^ 121 := (pow_le_pow_left₀ h.le hi 2).trans (by norm_num)
  have cb : |x| ^ 3 ≤ |x| / 2 ^ 121 := by
    linarith only [mul_le_mul_of_nonneg_left sq h.le]
  have q : |x| ^ 5 ≤ |x| ^ 3 :=
    pow_le_pow_of_le_one h.le (h'.trans (by norm_num)) (by norm_num)
  have h0 : |x| ≤ arcsin |x| := by linarith only [a,p]
  have h1 : arcsin |x| ≤ |x| + |x| / 2 ^ 120 := by linarith only [b, cb, q,p]
  have hn := h.trans_le h0
  rcases le_total 0 x with t | t
  · rw [abs_of_nonneg t] at h h0 h1 hn ⊢
    rw [abs_of_pos hn, abs_of_nonpos (sub_nonpos.mpr h0)]
    exact ⟨h0, by linarith only [h,h1], by linarith only [h1]⟩
  · rw [abs_of_nonpos t, arcsin_neg] at h0 h1 hn
    rw [abs_of_nonpos t, abs_of_neg (by linarith only [hn] : arcsin x < 0),
      abs_of_nonneg (by linarith only [h0] : 0 ≤ x - arcsin x)]
    exact ⟨h0, by linarith only [t,h1], by linarith only [h1]⟩

private theorem scaleUp (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : 1 / 2 ^ 1019 ≤ |val x|) (hi : |val x| ≤ 1 / 2 ^ 500) :
    Fin64 (ExecFloat.Binary.mul x (d64 wUp) m) ∧
      val (ExecFloat.Binary.mul x (d64 wUp) m) = val x * 2 ^ (256 : ℤ) := by
  obtain ⟨fu, vu, -, -⟩ := constants
  have nx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| := le_trans (by norm_num) lo
  have ns : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x * 2 ^ (256 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact nx.trans (le_mul_of_one_le_right (abs_nonneg _) (by norm_num))
  have e := roundAtM_mul_two_zpow m 256 nx ns
  rw [roundAtM_of_onGrid m (onGrid_val hx)] at e
  obtain ⟨f,v⟩ := mulM_exact m hx fu (by
    rw [vu, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact (mul_le_mul_of_nonneg_right hi (two_zpow_pos _).le).trans (by norm_num))
    (by rw [vu, ← e]; exact onGrid_roundAtM m _)
  exact ⟨f, by rw [v,vu]⟩

private theorem scaleDown (m : Mode) {z : Binary64} {v : ℝ}
    (lo : 1 / 2 ^ 1021 ≤ |v|) (hi : |v| ≤ 1 / 2 ^ 256)
    (h : IsRound m (v * 2 ^ (256 : ℤ)) z) :
    IsRound m v (ExecFloat.Binary.mul z (d64 wDown) m) := by
  obtain ⟨-, -, fd, vd⟩ := constants
  have nv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := le_trans (by norm_num) lo
  have ns : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (256 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact nv.trans (le_mul_of_one_le_right (abs_nonneg _) (by norm_num))
  have e := roundAtM_mul_two_zpow m 256 nv ns
  have err := roundAtM_relErr m nv
  have r : |Model.roundAt fmt v m| ≤ 2 * |v| := by
    have k : 2 * u ≤ 1 := by norm_num [u]
    have a := (abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v).trans
      (err.trans (mul_le_of_le_one_left (abs_nonneg _) k))
    linarith only [a]
  have b : |Model.roundAt fmt v m| ≤ 2 / 2 ^ 256 := by linarith only [r,hi]
  have rs : |Model.roundAt fmt (v * 2 ^ (256 : ℤ)) m| ≤ maxR := by
    rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
    exact (mul_le_mul_of_nonneg_right b (two_zpow_pos _).le).trans
      (by norm_num [maxR, posMax_eq])
  rw [IsRound, ite_eq_left rs] at h
  have iz : val z * val (d64 wDown) = Model.roundAt fmt v m := by
    rw [h.2.1, e, vd, mul_assoc, ← zpow_add₀ (by norm_num)]
    norm_num
  obtain ⟨f,vz⟩ := mulM_exact m h.1 fd (by rw [iz]; exact b.trans (by norm_num))
    (by rw [iz]; exact onGrid_roundAtM m _)
  rw [IsRound, ite_eq_left (b.trans (by norm_num [maxR, posMax_eq]))]
  refine ⟨f, vz.trans iz, fun hz => ?_⟩
  rw [hz, zero_sub, abs_neg] at err
  exact False.elim ((mul_lt_of_lt_one_left (lt_of_lt_of_le (by norm_num) lo)
    (show 2 * u < 1 by norm_num [u])).not_ge err)

private theorem cube_zero (m : Mode) {x : Binary64} (a : (absW x).toNat < wIvTiny) :
    anpCube m wIvSixth x = d64 wZero64 := by
  have h : ¬ ((absW x - 0x2d30000000000000#64).toNat < (0x1110000000000000#64).toNat) := by
    rw [BitVec.toNat_sub, show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
      show (0x1110000000000000#64).toNat = 0x1110000000000000 from rfl]
    unfold wIvTiny at a
    omega
  unfold anpCube
  rw [ite_eq_right h]
  cases m <;> decide +kernel

/-- Reuse the usual no-FMA product and rounding test, moving a very small input up
256 binades and its result down again. Both multiplications are exact. -/
noncomputable def small (m : Mode) (x : Binary64) : Binary64 :=
  let h := if (absW x).toNat < wIvTiny then ExecFloat.Binary.mul x (d64 wUp) m else x
  let z := ivMulN m h (anpCube m wIvSixth x)
  let r := zivDDN m (d64 wIvE) z.1 z.2
  if (absW x).toNat < wIvTiny then ExecFloat.Binary.mul r (d64 wDown) m else r

private theorem tiny_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hw : 0x0040000000000000 ≤ (absW x).toNat) (a : (absW x).toNat < wIvTiny) :
    small m x = d64 0x7ff8000000000000 ∨ IsRound m (asinpiR (val x)) (small m x) := by
  have lo : 1 / 2 ^ 1019 ≤ |val x| := by
    rw [sp64_absW] at hw
    have l := (le_abs_of_word hx (T := 4) (by decide) (by omega)).1
    norm_num at l ⊢
    exact l
  have hi : |val x| ≤ 1 / 2 ^ 500 := by
    have ha := a
    rw [sp64_absW] at ha
    unfold wIvTiny at ha
    have l := abs_lt_of_word hx (T := 523) (by decide) (by omega)
    norm_num at l ⊢
    exact l.le
  obtain ⟨hl, hh, he⟩ := near lo hi
  have av : 1 / 2 ^ 1019 ≤ |arcsin (val x)| := lo.trans hl
  have bv : |arcsin (val x)| ≤ 2 / 2 ^ 500 := by linarith only [hh, hi]
  have al : 1 / 2 ^ 1021 ≤ |asinpiR (val x)| := by
    rw [asinpiR, abs_div, abs_of_pos pi_pos, le_div_iff₀ pi_pos]
    linarith only [av, pi_lt_four]
  have ah : |asinpiR (val x)| ≤ 1 / 2 ^ 256 := by
    rw [asinpiR, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
    linarith only [bv, pi_gt_three]
  obtain ⟨fu, vu⟩ := scaleUp m hx lo hi
  obtain ⟨fz, vz⟩ := sp64_zero64
  let R := arcsin (val x) * 2 ^ (256 : ℤ)
  have rl : 1 / 2 ^ 892 ≤ |R| := by
    unfold R
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right av (two_zpow_pos _).le)
  have rh : |R| ≤ 4 := by
    unfold R
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact (mul_le_mul_of_nonneg_right bv (two_zpow_pos _).le).trans (by norm_num)
  have er : |val (ExecFloat.Binary.mul x (d64 wUp) m) + val (d64 wZero64) - R| ≤
      11 / 2 ^ 66 * |R| := by
    unfold R
    rw [vu, vz, add_zero, ← sub_mul, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,hl,lo]) (abs_nonneg _)
  obtain ⟨p,q,e,el,l,h⟩ := ivMulN_spec m fu fz er (by rw [vz,abs_zero]; positivity) rl rh
  have t := zivDDN_spec m (anp_dd p q e el (le_trans (by norm_num) l) h)
  unfold small
  simp only [a, ↓reduceIte, cube_zero m a]
  rcases t with ht | ht
  · left
    rw [ht]
    cases m <;> decide +kernel
  · right
    have re : R / π = asinpiR (val x) * 2 ^ (256 : ℤ) := by unfold R asinpiR; ring
    rw [re] at ht
    exact scaleDown m al ah ht

/-- Only the small-input part of the SPMD `asinpi_cr` changes. -/
noncomputable def run (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < (0x3e40000000000000#64).toNat then small m x else ansCR m x

theorem run_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| < 1) (hw : 0x0040000000000000 ≤ (absW x).toNat) :
    run m x = d64 0x7ff8000000000000 ∨ IsRound m (asinpiR (val x)) (run m x) := by
  by_cases t : (absW x).toNat < wIvTiny
  · rw [run, ite_eq_left (t.trans (by decide))]
    exact tiny_spec m hx hw t
  have e : run m x = ansCR m x := by
    unfold run
    split_ifs with s
    · have ht : ¬ (absW x).toNat < wAnTiny := fun l => t (l.trans (by decide))
      have ea : ansArc m x = (x, anpCube m wIvSixth x) := by unfold ansArc; exact ite_eq_left s
      unfold small ansCR ansHL
      rw [ite_eq_right t, ite_eq_right t, ite_eq_right ht, ea]
    · rfl
  rw [e]
  rw [sp64_absW] at hw
  exact ansCR_spec hm hx h1 hw

def scaleIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word 0x20b0000000000000#64)

def smallIR : Exp [.f64] .f64 :=
  .note (.rem "Below 2^-500, scale up by 2^256 to keep the product and its rounding test normal.") <|
    .unpack (ts := [.f64, .f64]) (names := ["x0", "l"]) (anpSmallIR wIvSixth)
      (.let_ "h" (.ite (scaleIR (v# 1)) (.mul64 (v# 1) (.f64 wUp)) (v# 1))
        (.let_ "z" (.let_ "lo" (v# 1) (anpMid (zivDDNIR wIvE)))
          (.ite (scaleIR (v# 3)) (.mul64 (v# 0) (.f64 wDown)) (v# 0))))

def fn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
    smallIR
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) ansArcIR (anpMid (zivDDNIR wIvE)))⟩

theorem fn_runM (name : String) (m : Mode) (x : Binary64) :
    (fn name).runM m x = run m x := by
  unfold fn Fn1D.runM run
  simp only [smallIR, scaleIR, Exp.evalM, anpMid, ansArcIR_evalM, anpSmallIR_evalM,
    ivMulNIR_evalM, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, zivDDNIR_evalM]
  change (if _ then _ else _) = _
  by_cases s : (absW x).toNat < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left s, ite_eq_left s]; rfl
  · have ht : ¬ (absW x).toNat < wAnTiny := fun l => s (l.trans (by decide))
    rw [ite_eq_right s, ite_eq_right s, ansCR, ite_eq_right ht]
    rfl

/-- The scalar path uses a single high product. The vector path shares the
scaled double-double test across its small and tiny lanes. -/
def scalar (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3df0000000000000#64))
    WordTiny.directedIR
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anpSmallIR wIvSixth) (anpMid (zivDDNIR wIvE)))
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) ansArcIR (anpMid (zivDDNIR wIvE))))⟩

theorem scalar_runM (name : String) (m : Mode) (x : Binary64) :
    (scalar name).runM m x = if (absW x).toNat < 0x3df0000000000000
      then WordTiny.directed m x else ansCR m x := by
  unfold scalar Fn1D.runM
  simp only [Exp.evalM, anpMid, ansArcIR_evalM, anpSmallIR_evalM, ivMulNIR_evalM, Env.pushT,
    List.reverseAux, WordTiny.directedIR_evalM, Env.get, decide_eq_true_eq]
  rw [show absW x = (bits64 x &&& 0x7fffffffffffffff#64) from rfl, show (0x3df0000000000000#64).toNat = 0x3df0000000000000 from rfl]
  by_cases t : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3df0000000000000
  · rw [ite_eq_left t, ite_eq_left t]
  rw [ite_eq_right t, ite_eq_right t]
  have h : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny :=
    fun u => t (u.trans (by decide))
  unfold ansCR
  rw [ite_eq_right h]
  by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left s]
    have a : ansArc m x = (x, anpCube m wIvSixth x) := by unfold ansArc; exact ite_eq_left s
    unfold ansHL
    rw [a]
    simp only [zivDDNIR_evalM]
  · rw [ite_eq_right s]
    simp only [zivDDNIR_evalM, ansHL]

theorem scalar_spec (name : String) {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (h1 : |val x| < 1) (hw : 0x0040000000000000 ≤ (absW x).toNat) :
    (scalar name).runM m x = d64 0x7ff8000000000000 ∨
      IsRound m (asinpiR (val x)) ((scalar name).runM m x) := by
  rw [scalar_runM]
  split_ifs with h
  · exact WordTiny.directed_spec tnReal_asinpi (fun t => by
      unfold asinpiR
      rw [arcsin_neg, neg_div]) hm h
  rw [sp64_absW] at hw
  exact ansCR_spec hm hx h1 hw

end Mathri.Atanpi.F64.AnyMode.Scaled
