/-
The faithful programs of `Mathri.Expm1.F64.AnyMode.WideFn`: the product with `log b` for a tiny `x` (`mulFix_close`,
`mulFix2_close`), and the program of a base on every finite `x` (`bxWideP_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.WideFn
public import Mathri.Expm1.F64.AnyMode.NoFma.BaseSpec
public import Mathri.F64.Special
import Mathri.Expm1.F64.AnyMode.NoFma.BaseSq
import Mathri.Expm1.F64.AnyMode.NoFma.BaseTinyCR
import Mathri.Exp2.F64.AnyMode.NoFma.Ends
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.ModeDD
import Mathri.F64.ModeFix
import Mathri.F64.FastSum
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Err
import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The product below `2^-56` -/

/-- `X·c` against `e^(X·L) - 1`. -/
theorem tinyProd_err {X c L δ : ℝ} (hX : |X| ≤ 1 / 2 ^ 56) (hL : 69 / 100 ≤ L) (hL' : L ≤ 231 / 100)
    (hc : |c - L| ≤ δ * L / 2 ^ 54) (hδ : δ + L / 4 ≤ 15 / 16) :
    |X * c - (Real.exp (X * L) - 1)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.exp (X * L) - 1| ∧
      |X| / 2 ≤ |Real.exp (X * L) - 1| ∧ |Real.exp (X * L) - 1| ≤ 3 * |X| := by
  have L0 : 0 < L := by linarith only [hL]
  have x0 := abs_nonneg X
  have hP : |X * L| = |X| * L := by rw [abs_mul, abs_of_pos L0]
  have p0 : 0 ≤ |X| * L := mul_nonneg x0 L0.le
  have pL : |X| * L ≤ L / 4 / 2 ^ 54 := by
    have := mul_le_mul_of_nonneg_right hX L0.le
    linarith only [this]
  have e := Real.abs_exp_sub_one_sub_id_le (x := X * L) (by rw [hP]; linarith only [pL, hL'])
  have e' : |Real.exp (X * L) - 1 - X * L| ≤ L / 4 / 2 ^ 54 * (|X| * L) := by
    refine e.trans ?_
    rw [← sq_abs, hP, sq]
    exact mul_le_mul_of_nonneg_right pL p0
  have d : |X * c - X * L| ≤ δ / 2 ^ 54 * (|X| * L) := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hc x0
    linarith only [this]
  have t := abs_sub_le (X * c) (X * L) (Real.exp (X * L) - 1)
  rw [abs_sub_comm (X * L)] at t
  have sum : |X * c - (Real.exp (X * L) - 1)| ≤ 15 / 16 / 2 ^ 54 * (|X| * L) := by
    have := mul_le_mul_of_nonneg_right hδ p0
    linarith only [this, t, e', d]
  have k : L / 4 / 2 ^ 54 * (|X| * L) ≤ 1 / 2 ^ 54 * (|X| * L) :=
    mul_le_mul_of_nonneg_right (by linarith only [hL']) p0
  have lo : |X| * L * (1 - 1 / 2 ^ 54) ≤ |Real.exp (X * L) - 1| := by
    have := abs_sub_abs_le_abs_sub (X * L) (Real.exp (X * L) - 1)
    rw [abs_sub_comm (X * L), hP] at this
    linarith only [this, e', k]
  have hi : |Real.exp (X * L) - 1| ≤ |X| * L * (1 + 1 / 2 ^ 54) := by
    have := abs_sub_abs_le_abs_sub (Real.exp (X * L) - 1) (X * L)
    rw [hP] at this
    linarith only [this, e', k]
  have l1 := mul_le_mul_of_nonneg_left hL x0
  have l2 := mul_le_mul_of_nonneg_left hL' x0
  refine ⟨?_, ?_, ?_⟩
  · linarith only [sum, lo, p0]
  · linarith only [lo, l1, x0]
  · linarith only [hi, l2, x0]

/-- `y + 2e` is the corrected rounding of `V = x·c + t`, with `y` and `e` the roundings of `V` and `V - y`. -/
theorem fixR_fma {m : Mode} {x c y d : Binary64} {V : ℝ} (fx : Fin64 x) (fc : Fin64 c) (fy : Fin64 y)
    (fd : Fin64 d) (hV : |V| ≤ 1) (vy : val y = Model.roundAt fmt V m) (vd : val x * val c + val d = V - val y) :
    let z := ExecFloat.Binary.fma (ExecFloat.Binary.fma x c d m) (d64 0x4000000000000000) y m
    Fin64 z ∧ val z = fixR m V := by
  obtain ⟨f2, v2⟩ : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have r : ∀ z : ℝ, |z| ≤ 4 → |Model.roundAt fmt z m| ≤ 2 * |z| + 1 := fun z hz => by
    have e := roundAtM_err m z
    have a := abs_sub_abs_le_abs_sub (Model.roundAt fmt z m) z
    have hη : 2 * η ≤ 1 / 2 := by unfold η; norm_num
    have hu : 2 * u * |z| ≤ 1 / 2 := by rw [u_eq]; linarith only [hz]
    have := abs_nonneg z
    have e' := e.trans (add_le_add hu hη)
    linarith only [e', a, this]
  have hy := r V (hV.trans (by norm_num))
  rw [← vy] at hy
  have hVy : |V - val y| ≤ 4 := (abs_sub _ _).trans (by linarith only [hy, hV])
  obtain ⟨fe, ve⟩ := fmaM_val m fx fc fd (by rw [vd]; linarith only [hVy, big])
  rw [vd] at ve
  have he := r (V - val y) hVy
  rw [← ve] at he
  obtain ⟨fz, vz⟩ := fmaM_val m fe f2 fy (by
    rw [v2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith only [he, hVy, hy, hV, big])
  refine ⟨fz, ?_⟩
  rw [vz, v2, ve, vy]
  unfold fixR
  rw [mul_comm, add_comm]

/-- `mulFix` is faithful. -/
theorem mulFix_close {x c : Binary64} {L δ : ℝ} {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (fc : Fin64 c) (fx : Fin64 x) (hX : |val x| ≤ 1 / 2 ^ 56) (h0 : (2 : ℝ) ^ (-999 : ℤ) ≤ |val x|)
    (hL : 69 / 100 ≤ L) (hL' : L ≤ 231 / 100) (hc : |val c - L| ≤ δ * L / 2 ^ 54) (hδ : δ + L / 4 ≤ 15 / 16) :
    Fin64 (mulFix m c x) ∧ |val (mulFix m c x) - (Real.exp (val x * L) - 1)| ≤ ulp (Real.exp (val x * L) - 1) := by
  obtain ⟨e, lo, hi⟩ := tinyProd_err hX hL hL' hc hδ
  have hV : |val x * val c| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val x * val c) (Real.exp (val x * L) - 1)
    linarith only [this, e, hi, hX]
  obtain ⟨fy, vy⟩ := mulM_spec m fx fc (hV.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  obtain ⟨fz, vz⟩ := fixR_fma (V := val x * val c) fx fc fy (neg_fin fy) hV vy (by rw [val_neg fy]; ring)
  refine ⟨fz, ?_⟩
  change |val (ExecFloat.Binary.fma _ _ _ m) - _| ≤ _
  rw [vz]
  refine fixR_faithful hm (le_trans ?_ lo) e
  rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-999 : ℤ) / 2 by
    rw [show (-1000 : ℤ) = -999 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]]
  exact div_le_div_of_nonneg_right h0 (by norm_num)

private theorem sub_grid {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h : |v - u| ≤ |u| / 2) :
    OnGrid (u - v) := by
  have h' := abs_le.1 h
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h'
    rw [← sterbenz hu hv (by linarith only [h'.1]) (by linarith only [h'.2, h0])]
    exact onGrid_roundAt _
  · rw [abs_of_neg h0] at h'
    have := onGrid_roundAt (-u - -v)
    rw [sterbenz (onGrid_neg hu) (onGrid_neg hv) (by linarith only [h'.2]) (by linarith only [h'.1, h0])] at this
    have := onGrid_neg this
    rwa [show -(-u - -v) = u - v by ring] at this

/-- `mulFix2` is faithful, `c` close to `L - 2`. -/
theorem mulFix2_close {x c : Binary64} {L δ : ℝ} {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (fc : Fin64 c) (fx : Fin64 x) (hX : |val x| ≤ 1 / 2 ^ 56) (h0 : (2 : ℝ) ^ (-999 : ℤ) ≤ |val x|)
    (hL : 69 / 100 ≤ L) (hL' : L ≤ 231 / 100) (hc : |val c + 2 - L| ≤ δ * L / 2 ^ 54) (hδ : δ + L / 4 ≤ 15 / 16)
    (c0 : 0 ≤ val c) (c1 : val c ≤ 1 / 2) :
    Fin64 (mulFix2 m c x) ∧ |val (mulFix2 m c x) - (Real.exp (val x * L) - 1)| ≤ ulp (Real.exp (val x * L) - 1) := by
  obtain ⟨e, lo, hi⟩ := tinyProd_err hX hL hL' hc hδ
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hx0 := abs_nonneg (val x)
  obtain ⟨ft, vt⟩ := addM_spec m fx fx (by
    refine (abs_add_le _ _).trans ?_
    linarith only [hX, big])
  rw [← two_mul, roundAtM_of_onGrid m (onGrid_two_mul (onGrid_val fx))] at vt
  have hV : |val x * (val c + 2)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val x * (val c + 2)) (Real.exp (val x * L) - 1)
    linarith only [this, e, hi, hX]
  have eV : val x * val c + val (ExecFloat.Binary.add x x m) = val x * (val c + 2) := by rw [vt]; ring
  obtain ⟨fy, vy⟩ := fmaM_val m fx fc ft (by rw [eV]; exact hV.trans big)
  rw [eV] at vy
  set t := ExecFloat.Binary.add x x m with ht
  set y := ExecFloat.Binary.fma x c t m with hy
  have g : OnGrid (val t - val y) := by
    refine sub_grid (onGrid_val ft) (onGrid_val fy) ?_
    have r := roundAtM_err m (val x * (val c + 2))
    rw [← vy] at r
    have hη : 2 * η ≤ |val x| / 2 ^ 20 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
      unfold η; norm_num
    have v5 : |val x * (val c + 2)| ≤ |val x| * (5 / 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ val c + 2 by linarith only [c0])]
      exact mul_le_mul_of_nonneg_left (by linarith only [c1]) hx0
    have hu : 2 * u * |val x * (val c + 2)| ≤ |val x| / 2 ^ 20 := by
      rw [u_eq]; linarith only [v5, hx0]
    have cx : |val x * val c| ≤ |val x| / 2 := by
      rw [abs_mul, abs_of_nonneg c0]
      have := mul_le_mul_of_nonneg_left c1 hx0
      linarith only [this]
    have s := abs_add_le (val y - val x * (val c + 2)) (val x * val c)
    rw [show val y - val x * (val c + 2) + val x * val c = val y - val t by rw [vt]; ring] at s
    rw [show |val t| = 2 * |val x| by rw [vt, abs_mul, abs_two]]
    have r' := r.trans (add_le_add hu hη)
    linarith only [s, r', cx, hx0]
  obtain ⟨fd, vd⟩ := subM_exact m ft fy (by
    have a := onGrid_val fy
    refine (abs_sub _ _).trans ?_
    have r := roundAtM_err m (val x * (val c + 2))
    rw [← vy] at r
    have hη : 2 * η ≤ 1 / 4 := by unfold η; norm_num
    have hu : 2 * u * |val x * (val c + 2)| ≤ 1 / 4 := by rw [u_eq]; linarith only [hV]
    have b := abs_sub_abs_le_abs_sub (val y) (val x * (val c + 2))
    have b4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
      le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [vt, abs_mul, abs_two]
    have r' := r.trans (add_le_add hu hη)
    linarith only [r', b, hV, hX, b4]) g
  obtain ⟨fz, vz⟩ := fixR_fma (V := val x * (val c + 2)) fx fc fy fd hV vy (by rw [vd, ← eV]; ring)
  refine ⟨fz, ?_⟩
  change |val (ExecFloat.Binary.fma _ _ _ m) - _| ≤ _
  rw [vz]
  refine fixR_faithful hm (le_trans ?_ lo) e
  rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-999 : ℤ) / 2 by
    rw [show (-1000 : ℤ) = -999 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]]
  exact div_le_div_of_nonneg_right h0 (by norm_num)

/-! ## The program of a base -/

/-- **The faithful program of a base** in the directed modes, on every finite `x`, for ends within `2^p` ulp below
`2^-56`. -/
theorem bxWideP_spec {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    {lam T F bnd s q n : ℝ} {p : ℤ} {ends : Exp [.f64] .f64}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (hS : SqOK B lam F bnd s q n)
    (hk : KerEval ker kerIR) (hp : 0 ≤ p) (ht : wTinyB.toNat ≤ B.aPoly.toNat)
    (hPD : B.aPoly.toNat < B.wSq.toNat) (hDT : B.wSq.toNat < B.wTop.toNat + 1) (hn : 1 ≤ n)
    (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      let y := ends.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
      (Fin64 y ∧ |val y - (Real.exp (val x * lam) - 1)| ≤ 2 ^ p * ulp (Real.exp (val x * lam) - 1)) ∧
        (val x = 0 → y = x))
    (hE' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      ends.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne) :
    let y := (bxWidePFn B kerIR ends name).runM m x
    let t := Real.exp (val x * lam) - 1
    ((val x < n → Fin64 y ∧ |val y - t| ≤ 2 ^ p * ulp t) ∧ (n ≤ val x → y = inf64)) ∧
      (val x = 0 → y = x) := by
  intro y t
  have hw := toNatBits_lt64 x
  have hT := hS.top_lt
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have hSq := abs_cmp hx hS.sq_word hS.sq_val
  have hN := abs_cmp hx (hS.top_word.trans (Nat.le_succ _)) hS.next_val
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have s690 : 0 < s := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hlam0.le
    linarith only [this, hS.sq_lam]
  have lift : ∀ {y : Binary64}, (Fin64 y ∧ |val y - t| ≤ ulp t) → Fin64 y ∧ |val y - t| ≤ 2 ^ p * ulp t :=
    fun h => F64.close_mono (m := 0) (by rw [zpow_zero, one_mul]; exact h) hp
  have far : ∀ m : Mode, val x ≤ -s → Fin64 (emNfFar m) ∧ |val (emNfFar m) - t| ≤ ulp t := fun m h => by
    have h40 : val x * lam ≤ -40 := by
      have a := mul_le_mul_of_nonneg_right h hlam0.le
      linarith only [a, hS.sq_lam]
    exact ⟨(farNf_spec m h40).1, (farNf_spec m h40).2.2⟩
  have run := wideFn_runM ht hPD hDT (by omega) (bxBigIR B.toBaseW kerIR armFixIR)
    (bxArmIR B.toBaseW bxFixIR) (topIR (sqTopIR kerIR)) ends name m x
  change y = _ at run
  -- the middle: the program below the bound of the kernel
  have mid : |val x| < s → y = bxF B.toBaseW ker m x →
      ((val x < n → Fin64 y ∧ |val y - t| ≤ 2 ^ p * ulp t) ∧ (n ≤ val x → y = inf64)) ∧
        (val x = 0 → y = x) := fun hb e => by
    refine ⟨⟨fun _ => by rw [e]; exact lift (bx_spec hB hm hx (hb.trans_le hS.sq_bnd)), fun h => ?_⟩, fun h => by
      rw [e]; exact bx_zero hB m hx h⟩
    exact absurd h (not_le.2 (by
      linarith only [(le_abs_self _).trans_lt hb, hS.sq_top, hS.top_next]))
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat ∨
      B.wTop.toNat + 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left c1] at run
    by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat
    · obtain ⟨e, z⟩ := hE c2
      rw [← run] at e z
      refine ⟨⟨fun _ => e, fun h => absurd h (not_le.2 ?_)⟩, z⟩
      have a := (le_abs_self _).trans_lt (h56.1 c2)
      linarith only [a, hn]
    · have big := hN.2 (not_lt.2 (c1.resolve_left c2))
      rw [hE' c2] at run
      have n0 : 0 < n := by linarith only [hn]
      split_ifs at run with hs
      · rw [abs_of_nonneg (s1 hs)] at big
        exact ⟨⟨fun h => absurd big (not_le.2 h), fun _ => run⟩, fun z => by linarith only [z, big, n0]⟩
      · rw [abs_of_nonpos (s2 (not_lt.1 hs))] at big
        have f := far .down (by linarith only [big, hS.sq_top, hS.top_next])
        rw [show emNfFar .down = d64 wMOne from by decide +kernel, ← run] at f
        exact ⟨⟨fun _ => lift f, fun h => by linarith only [h, big, n0]⟩, fun z => by
          linarith only [z, big, n0]⟩
  rw [ite_eq_right c1] at run
  have abw : (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aPoly.toNat
  · rw [ite_eq_left c2, bxArmIR_evalM, bxFixIR_evalM] at run
    refine mid (hSq.1 (by omega)) (run.trans ?_)
    unfold bxF
    rw [abw, ite_eq_left c2, ite_eq_right (fun h => c1 (Or.inl h))]
  rw [ite_eq_right c2] at run
  by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.wSq.toNat
  · rw [ite_eq_left c3, bxBigIR_evalM hk, armFixIR_evalM] at run
    refine mid (hSq.1 c3) (run.trans ?_)
    unfold bxF
    rw [abw, ite_eq_right c2]
  rw [ite_eq_right c3, topIR_evalM] at run
  have big := hSq.2 c3
  have n0 : 0 < n := by linarith only [hn]
  split_ifs at run with hs
  · rw [abs_of_nonpos (s2 hs)] at big
    have f := far m (by linarith only [big])
    rw [← run] at f
    exact ⟨⟨fun _ => lift f, fun h => by linarith only [h, big, n0, s690]⟩, fun z => by
      linarith only [z, big, s690]⟩
  · have x0 := s1 (not_le.1 hs)
    rw [abs_of_nonneg x0] at big
    rw [sqTopIR_evalM hk] at run
    have lt : val x < n := by
      have := hN.1 (not_le.1 fun h => c1 (Or.inr h))
      rwa [abs_of_nonneg x0] at this
    have le : val x ≤ q := (sqOK_cases hS hx).resolve_right (not_le.2 lt)
    refine ⟨⟨fun _ => lift ?_, fun h => absurd lt (not_lt.2 h)⟩, fun z => by linarith only [z, big, s690]⟩
    rw [run]
    refine sqBase_spec hB hm hx ?_ ?_ ?_ rfl
    · exact hS.sq_lam.trans (mul_le_mul_of_nonneg_right big hlam0.le)
    · have := mul_le_mul_of_nonneg_right le hlam0.le
      linarith only [this, hS.top_lam]
    · rw [abs_of_nonneg (by linarith only [x0])]
      linarith only [le, hS.top_bnd]

/-! ## The ends of a base -/

/-- The ends for `p = 0`: `tiny` within an ulp from `2^-960` up, and the paths of `bxF` below. -/
theorem bxEndsPIR_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (ht : wTinyB.toNat ≤ B.aPoly.toNat) (bn : 1 / 2 ^ 56 < bnd)
    {tiny : Exp [.f64, .f64] .f64} {f : Mode → Binary64 → Binary64} {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (pool : ℕ → Binary32) {x : Binary64} (hx : Fin64 x)
    (hT : tiny.evalM m pool (.cons x (.cons x .nil)) = f m x)
    (hf : |val x| ≤ 1 / 2 ^ 56 → (2 : ℝ) ^ (-999 : ℤ) ≤ |val x| →
      Fin64 (f m x) ∧ |val (f m x) - (Real.exp (val x * lam) - 1)| ≤ ulp (Real.exp (val x * lam) - 1)) :
    let y := (bxEndsPIR B wTinyB.toNat tiny).evalM m pool (.cons x .nil)
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      (Fin64 y ∧ |val y - (Real.exp (val x * lam) - 1)| ≤ 2 ^ (0 : ℤ) * ulp (Real.exp (val x * lam) - 1)) ∧
        (val x = 0 → y = x)) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      y = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne) := by
  intro y
  have hlo := smallE_iff m pool x (S := wLowB) (by decide)
  have hy : y = if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wLowB then
      (bxTinyIR B).evalM m pool (.cons x .nil) else
      (endsPIR wTinyB.toNat tiny).evalM m pool (.cons x .nil) := by
    change (Exp.ite (.expect (smallE wLowB) false) _ _).evalM _ _ _ = _
    simp only [Exp.evalM, hlo]
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have h960 := abs_cmp hx (c := wLowB) (T := 2 ^ (-960 : ℤ)) (by decide)
    (by unfold wordAbs; norm_num [wLowB])
  have lt : wLowB < wTinyB.toNat := by decide
  rw [endsPIR_evalM (by decide)] at hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [zpow_zero, one_mul]
    by_cases l : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wLowB
    · rw [ite_eq_left l, bxTinyIR_evalM] at hy
      have e : y = bxF B ker m x := by
        rw [hy]
        unfold bxF
        rw [show (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from
          word64_abs_toNat x, ite_eq_left (h.trans_le ht), ite_eq_left h]
      rw [e]
      exact ⟨bx_spec hB hm hx ((h56.1 h).trans bn), fun z => bx_zero hB m hx z⟩
    · rw [ite_eq_right l, ite_eq_left h, hT] at hy
      have a := h960.2 l
      rw [hy]
      refine ⟨hf (h56.1 h).le (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) a), fun z => ?_⟩
      rw [z, abs_zero] at a
      exact absurd a (not_le.2 (two_zpow_pos _))
  · rw [hy, ite_eq_right (by omega), ite_eq_right h]

/-- The ends for `p ≥ 2`: one product. -/
theorem mulEnds_spec {w : ℕ} {lam : ℝ} {p : ℤ} (ha : BxSlope (d64 w) lam (1 / 2 ^ 56) p) (hp : 2 ≤ p)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (pool : ℕ → Binary32) {x : Binary64} (hx : Fin64 x) :
    let y := (endsPIR wTinyB.toNat (.mul64 (v# 0) (.f64 w))).evalM m pool (.cons x .nil)
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      (Fin64 y ∧ |val y - (Real.exp (val x * lam) - 1)| ≤ 2 ^ p * ulp (Real.exp (val x * lam) - 1)) ∧
        (val x = 0 → y = x)) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      y = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne) := by
  intro y
  have hy : y = _ := endsPIR_evalM (by decide) _ m pool x
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at hy
    have e := bxMul_close ha (Or.inr hp) hm hx (h56.1 h).le
    have e1 : y = bxMul m (d64 w) x p := by
      rw [hy]; unfold bxMul; rw [ite_eq_right (by omega)]; rfl
    rw [e1]
    exact e
  · rw [hy, ite_eq_right h]

/-! ## The correctly rounding programs -/

/-- `2^1023 + 2^1023` is the rounding of every value from `2^1024` up. -/
theorem overAdd_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {v : ℝ} (h : 2 ^ 1024 ≤ v) :
    IsRound m v (overAdd m) := by
  have := Mathri.Exp2.NoFmaEnds.isRound_over hm 0#64 h
  rwa [show Mathri.Exp2.NoFmaEnds.prod m (Mathri.Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64)
    (Mathri.Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64) = overAdd m by
      rcases hm with rfl | rfl | rfl <;> decide +kernel] at this

/-- The far end is the rounding of `e^t - 1`, `t ≤ -40`. -/
theorem far_isRound (m : Mode) {t : ℝ} (ht : t ≤ -40) : IsRound m (Real.exp t - 1) (emNfFar m) := by
  obtain ⟨f, v, -⟩ := farNf_spec m ht
  refine isRound_fin f v ?_
  have e : Real.exp t ≤ 1 / 2 := (exp_small ht).le.trans (by norm_num)
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [abs_sub_comm]
  exact h900.trans (le_trans (by linarith only [e]) (le_abs_self _))

/-- **The correctly rounding program of a base**: NaN, or `e^(x·λ) - 1` rounded in the mode, for finite `x` with
`2^-1021 ≤ |x|`. -/
theorem bxWideCR_spec {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    {lam T₀ F bnd s q n o : ℝ} {T : ℕ}
    (hB : BaseOK B.toBaseW ker lam T₀ F bnd) (hS : SqOK B lam F bnd s q n)
    (hk : KerEval ker kerIR) (ht : wTinyB.toNat ≤ B.aPoly.toNat)
    (hPD : B.aPoly.toNat < B.wSq.toNat) (hDT : B.wSq.toNat < T) (hT : T < 2 ^ 63) (hTo : wordAbs T = o)
    (ho : ∀ v : ℝ, o ≤ v → 2 ^ 1024 ≤ Real.exp (v * lam) - 1)
    (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) :
    (bxWideCRFn B kerIR T name).runM m x = altNaN64 ∨
      IsRound m (Real.exp (val x * lam) - 1) ((bxWideCRFn B kerIR T name).runM m x) := by
  have h56 := abs_cmp hx (c := wTinyB.toNat) (T := 1 / 2 ^ 56) (by decide)
    (by unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl])
  have hSq := abs_cmp hx hS.sq_word hS.sq_val
  have hO := abs_cmp hx (hS.sq_word.trans hDT.le) hTo
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have far : val x ≤ -s → IsRound m (Real.exp (val x * lam) - 1) (emNfFar m) := fun h => by
    refine far_isRound m ?_
    have a := mul_le_mul_of_nonneg_right h hlam0.le
    linarith only [a, hS.sq_lam]
  have run := wideFn_runM ht hPD hDT hT (bxBigIR B.toBaseW kerIR armZwIR)
    (bxArmIR B.toBaseW bxZwIR) (topIR nanIR) (bxEndsCRIR B.toBaseW wTinyB.toNat) name m x
  change (bxWideCRFn B kerIR T name).runM m x = _ at run
  set y := (bxWideCRFn B kerIR T name).runM m x
  have abw : (ux64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have mid : 1 / 2 ^ 56 ≤ |val x| → |val x| < s → y = bxCRF B.toBaseW ker m x →
      y = altNaN64 ∨ IsRound m (Real.exp (val x * lam) - 1) y := fun h1 h2 e => by
    rw [e]; exact bxCR_spec hB m hx h1 (h2.trans_le hS.sq_bnd)
  by_cases c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat ∨ T ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left c1, bxEndsCRIR_evalM (by decide)] at run
    split_ifs at run with c2 hs
    · rw [mulCRIR_evalM] at run
      rw [run]
      exact tinyDDCR_spec hB m (fun hx h0 h1 => dd_spec hB m hx
        (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0)
        (h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) hx h0 (h56.1 c2).le
    · have big := hO.2 (not_lt.2 (c1.resolve_left c2))
      rw [abs_of_nonneg (s1 hs)] at big
      rw [run]
      exact .inr (overAdd_isRound hm (ho _ big))
    · have big := hSq.2 (not_lt.2 (hDT.le.trans (c1.resolve_left c2)))
      rw [abs_of_nonpos (s2 (not_lt.1 hs))] at big
      rw [run, show ExecFloat.Binary.add (d64 wMOne) (d64 wP97) m = emNfFar m by
        rcases hm with rfl | rfl | rfl <;> decide +kernel]
      exact .inr (far (by linarith only [big]))
  rw [ite_eq_right c1] at run
  have a56 := h56.2 (fun h => c1 (Or.inl h))
  by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.aPoly.toNat
  · rw [ite_eq_left c2, bxArmIR_evalM, bxZwIR_evalM] at run
    refine mid a56 (hSq.1 (by omega)) (run.trans ?_)
    unfold bxCRF
    rw [abw, ite_eq_left c2]
  rw [ite_eq_right c2] at run
  by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < B.wSq.toNat
  · rw [ite_eq_left c3, bxBigIR_evalM hk, armZwIR_evalM] at run
    refine mid a56 (hSq.1 c3) (run.trans ?_)
    unfold bxCRF
    rw [abw, ite_eq_right c2]
  rw [ite_eq_right c3, topIR_evalM] at run
  split_ifs at run with hs
  · have big := hSq.2 c3
    rw [abs_of_nonpos (s2 hs)] at big
    rw [run]
    exact .inr (far (by linarith only [big]))
  · exact .inl run

end Mathri.Expm1
