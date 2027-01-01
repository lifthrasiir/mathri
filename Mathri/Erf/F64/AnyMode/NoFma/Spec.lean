/-
The promises of the FMA-free binary64 `erf` in the caller's mode: `erf_cr`'s fast path gives NaN or `erf x`
rounded in the mode, `erf_in` a strict enclosure of `erf x` in every mode.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Model
public import Mathri.Erf.F64.IN.Spec
public import Mathri.Promise.AltDir64
import Mathri.Erf.F64.Range
import Mathri.F64.ModeOut
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.EnclNeg
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg erf_zero)

set_option exponentiation.threshold 2000

/-! ## Rounded values -/

theorem abs_le_big {t : ℝ} (h : |t| ≤ 2 ^ (900 : ℤ)) : |t| ≤ maxR := by
  refine h.trans ?_
  rw [maxR, posMax_eq]
  calc (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num

theorem rnd_rng (m : Mode) {v : ℝ} (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) (h2 : |v| ≤ 2 ^ (900 : ℤ)) :
    |Model.roundAt fmt v m| ≤ 2 ^ (900 : ℤ) ∧ Model.roundAt fmt v m ≠ 0 := by
  have g1 : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (900 : ℤ)) := by simpa using onGrid_of_int 1 900 (by norm_num) (by norm_num)
  have p1 := two_zpow_pos (-1022)
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at h1 h2
    obtain ⟨a, b⟩ := roundAtM_between m g1 g2 h1 h2
    exact ⟨by rw [abs_of_pos (p1.trans_le a)]; exact b, (p1.trans_le a).ne'⟩
  · rw [abs_of_nonpos h] at h1 h2
    obtain ⟨a, b⟩ := roundAtM_between m (onGrid_neg g2) (onGrid_neg g1)
      (by linarith only [h2] : -(2 : ℝ) ^ (900 : ℤ) ≤ v) (by linarith only [h1])
    have hn : Model.roundAt fmt v m < 0 := by linarith only [b, p1]
    exact ⟨by rw [abs_of_neg hn]; linarith only [a], hn.ne⟩

theorem isRound_norm {m : Mode} {v : ℝ} {z : Binary64} (fz : Fin64 z) (vz : val z = Model.roundAt fmt v m)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) (h2 : |v| ≤ 2 ^ (900 : ℤ)) : IsRound m v z := by
  have key := rnd_rng m h1 h2
  unfold IsRound
  rw [ite_eq_left (abs_le_big key.1)]
  exact ⟨fz, vz, fun h => absurd h key.2⟩

/-! ## Signs -/

theorem nearDD_neg {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) :
    NearDD E (-h) (-l) (-v) e B := by
  refine ⟨neg_fin H.fh, neg_fin H.fl, H.fE, H.hE, H.he1, H.hB0, H.hBe, ?_, ?_, ?_, ?_⟩
  · rw [val_neg H.fh, val_neg H.fl, abs_neg, show -val h + -val l - -v = -(val h + val l - v) by ring, abs_neg]
    exact H.hv
  · rw [val_neg H.fl, abs_neg, abs_neg]; exact H.hl
  · rw [abs_neg]; exact H.h1
  · rw [abs_neg]; exact H.h2

theorem abs_word {x : Binary64} (hx : Fin64 x) (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [val_word hx h, abs_mul, abs_of_pos (wordAbs_pos _)]
  split_ifs <;> simp

private theorem sign_val {x : Binary64} (hx : Fin64 x) (_h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    val x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then |val x| else -|val x| := by
  obtain ⟨p1, p2, -, -⟩ := val_word_sign x hx
  split_ifs with hs
  · rw [abs_of_nonneg (p1 hs)]
  · rw [abs_of_nonpos (p2 (not_lt.1 hs)), neg_neg]

theorem erf_sgn {x : Binary64} (hx : Fin64 x) (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    erf (val x) = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then erf |val x| else -erf |val x| := by
  have hs := sign_val hx h
  split_ifs at hs ⊢ with hs'
  · rw [← hs]
  · rw [← erf_neg, ← hs]

/-! ## `erf_cr`'s fast path -/

private theorem nan_mul (m : Mode) {s : Binary64} (h : s = f64w nfDn ∨ s = f64w 0x3ff0000000000000) :
    ExecFloat.Binary.mul altNaN64 s m = altNaN64 := by
  rcases h with rfl | rfl <;> cases m <;> decide +kernel

private theorem nfIk_cases (a : BitVec 64) : nfIk a = f64w nfDn ∨ nfIk a = f64w 0x3ff0000000000000 := by
  unfold nfIk; split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem nfOne_spec (x : Binary64) :
    Fin64 (nfOne x) ∧ val (nfOne x) = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1 := by
  unfold nfOne
  rw [sign_mask]
  have h1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have h2 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at h1 h2
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, decide_eq_false (by omega)]
    exact h1
  · rw [ite_eq_right hs, decide_eq_true (by omega)]
    exact h2

/-- **The fast path** of `erf_cr`: NaN, or `erf x` rounded in the mode. -/
theorem nfDir_ok {f : Bool} {T : List (BitVec 64)} (hT : NfRowsOK f T) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h1 : nfMin ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    nfDirM f m T x = altNaN64 ∨ IsRound m (erf (val x)) (nfDirM f m T x) := by
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold nfMin at h1; omega
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have av := abs_word hx h52
  unfold nfDirM
  dsimp only
  by_cases c1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · rw [ite_eq_left c1]
    have r : wTiny64 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat ∧
        (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 := by
      rw [BitVec.toNat_sub, show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at c1
      have := (bits64 x &&& 0x7fffffffffffffff#64).isLt
      unfold wTiny64 wBig64 at *
      omega
    obtain ⟨e, B, H⟩ := nfRow_near f m hT r.1 r.2
    rw [hax, ← av] at H
    have H' : NearDD (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.2
        (a64Sgn (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).1 x)
        (a64Sgn (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.1 x) (erf (val x)) e B := by
      rw [sp64_sgn, sp64_sgn, erf_sgn hx h52]
      split_ifs
      · exact H
      · exact nearDD_neg H
    exact zivDDN_spec m H'
  rw [ite_eq_right c1]
  by_cases c2 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny64
  · rw [ite_eq_left c2]
    have hs : |val x| < 1 / 2 ^ 30 := by
      have e : wordAbs wTiny64 = 1 / 2 ^ 30 := by unfold wordAbs wTiny64; norm_num
      rw [av, ← e, ← hax]
      exact wordAbs_lt (by omega) c2
    have hl : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| := by
      have e : wordAbs nfMin = 2 ^ (-1022 : ℤ) := by unfold wordAbs nfMin; norm_num
      rw [av, ← e]
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]
      · exact (wordAbs_lt (by unfold nfMin; norm_num) h).le
    obtain ⟨k, hk, fik, vik, v210, vlo, H⟩ := nfTiny_near m hx hl hs
    have big : (2 : ℝ) ^ (210 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have av2 : |2 ^ k * erf (val x)| = |erf (val x)| * 2 ^ k := by
      rw [abs_mul, abs_of_pos (two_zpow_pos k), mul_comm]
    have k1 : (1 : ℝ) ≤ 2 ^ k := by
      rcases hk with h | h
      · rw [h, zpow_zero]
      · rw [h]; exact one_le_zpow₀ (by norm_num) (by norm_num)
    have l1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |2 ^ k * erf (val x)| := by
      rw [av2]; exact vlo.trans (le_mul_of_one_le_right (abs_nonneg _) k1)
    rcases zivDDN_spec m H with h | h
    · left
      rw [h]; exact nan_mul m (nfIk_cases _)
    right
    generalize zivDDN m (f64w nfEt) (nfTiny m x).1 (nfTiny m x).2 = z at h ⊢
    have key := rnd_rng m l1 (by rw [av2]; exact v210.trans big)
    unfold IsRound at h
    rw [ite_eq_left (abs_le_big key.1)] at h
    obtain ⟨fz, vz, -⟩ := h
    have v1 : |erf (val x)| ≤ 2 ^ (900 : ℤ) := by
      refine le_trans ?_ (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 900))
      rw [abs_le]
      have a := FloatLib.Numerics.erf_lt_one (val x)
      have b := FloatLib.Numerics.erf_lt_one (-val x)
      rw [erf_neg] at b
      exact ⟨by linarith only [b], a.le⟩
    have ez : val z = Model.roundAt fmt (erf (val x)) m * 2 ^ k := by
      rw [vz, mul_comm (2 ^ k : ℝ)]
      exact roundAtM_mul_two_zpow m k vlo (by rw [abs_mul, abs_of_pos (two_zpow_pos k), ← av2]; exact l1)
    have eq : val z * val (nfIk (bits64 x &&& 0x7fffffffffffffff#64)) = Model.roundAt fmt (erf (val x)) m := by
      rw [ez, vik, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have r1 := rnd_rng m vlo v1
    have r2 : |Model.roundAt fmt (erf (val x)) m| ≤ 2 ^ (1023 : ℤ) := by
      exact r1.1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨fy, vy⟩ := mulM_exact m fz fik (by rw [eq]; exact r2) (by rw [eq]; exact onGrid_roundAtM m _)
    exact isRound_norm fy (vy.trans eq) vlo v1
  · rw [ite_eq_right c2]
    right
    have hbig : wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [BitVec.toNat_sub, show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at c1
      have := (bits64 x &&& 0x7fffffffffffffff#64).isLt
      rw [← hax]
      unfold wTiny64 wBig64 at *
      omega
    have h95 : 95 / 16 ≤ |val x| := by
      have e : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
      rw [av, ← e]
      rcases eq_or_lt_of_le hbig with h | h
      · rw [← h]
      · exact (wordAbs_lt (by unfold wBig64; norm_num) h).le
    obtain ⟨b1, b2⟩ := erf_big64 h95
    obtain ⟨fs, vs⟩ := nfOne_spec x
    have es := erf_sgn hx h52
    have as1 : |val (nfOne x)| = 1 := by rw [vs]; split_ifs <;> norm_num
    refine stepM_isRound hm fs ?_ ?_ ?_ ?_
    · rw [as1]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    · rw [as1]; exact one_le_zpow₀ (by norm_num) (by norm_num)
    · simp only [Bool.false_eq_true, ite_false]
      rw [vs, es]
      split_ifs <;> nlinarith only [b1, b2]
    · rw [as1, vs, es]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [b1, b2]

/-! ## `erf_in` -/

/-- Enclosures scale by a power of two where the ends and the value's neighbours are representable. -/
private theorem enclX_scale {a b a' b' : Binary64} {w c : ℝ} (hc : 0 < c) (h : EnclX a b w) (fa : Fin64 a)
    (fb : Fin64 b) (fa' : Fin64 a') (fb' : Fin64 b') (va : val a' = val a * c) (vb : val b' = val b * c)
    (na : val a ≠ 0) (nb : val b ≠ 0) (eq : a = b → a' = b')
    (down : ∀ z : Binary64, Fin64 z → val a' < val z → val z < val b' → ∃ y, Fin64 y ∧ val y * c = val z)
    (up : ∀ z : Binary64, Fin64 z → val z = w * c → ∃ y, Fin64 y ∧ val y = w) :
    EnclX a' b' (w * c) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, -, -⟩ := h
  have la : val a ≤ w := (h1.resolve_left fun e => ninf_not_fin (e ▸ fa)).2
  have ub : w ≤ val b := (h2.resolve_left fun e => pinf_not_fin (e ▸ fb)).2
  refine ⟨⟨.inr ⟨fa', by rw [va]; exact mul_le_mul_of_nonneg_right la hc.le⟩,
    .inr ⟨fb', by rw [vb]; exact mul_le_mul_of_nonneg_right ub hc.le⟩, fun z fz z1 z2 => ?_⟩,
    fun ne z fz e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩
  · have z1' := (z1.resolve_left fun e => ninf_not_fin (e ▸ fa')).2
    have z2' := (z2.resolve_left fun e => pinf_not_fin (e ▸ fb')).2
    obtain ⟨y, fy, vy⟩ := down z fz z1' z2'
    rw [va, ← vy] at z1'
    rw [vb, ← vy] at z2'
    exact h3 y fy (.inr ⟨fa, lt_of_mul_lt_mul_right z1' hc.le⟩) (.inr ⟨fb, lt_of_mul_lt_mul_right z2' hc.le⟩)
  · obtain ⟨y, fy, vy⟩ := up z fz e
    exact h4 (fun e' => ne (eq e')) y fy vy
  · rw [va] at e; exact absurd e (mul_ne_zero na hc.ne')
  · rw [vb] at e; exact absurd e (mul_ne_zero nb hc.ne')

private theorem pow2_fin (k : ℤ) (h1 : -1074 ≤ k) (h2 : k ≤ 900) : ∃ y : Binary64, Fin64 y ∧ val y = 2 ^ k := by
  have g : OnGrid ((2 : ℝ) ^ k) := by simpa using onGrid_of_int 1 k (by norm_num) h1
  refine exists_of_grid g ?_
  rw [abs_of_pos (two_zpow_pos k), maxR, posMax_eq]
  calc (2 : ℝ) ^ k ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by norm_num

private theorem scale_mul (m : Mode) {a s : Binary64} (fa : Fin64 a) (fs : Fin64 s) {k : ℤ} (vs : val s = 2 ^ k)
    (hg : OnGrid (val a * 2 ^ k)) (hb : |val a * 2 ^ k| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul a s m) ∧ val (ExecFloat.Binary.mul a s m) = val a * 2 ^ k := by
  have h := mulM_exact m fa fs (by rw [vs]; exact hb) (by rw [vs]; exact hg)
  exact ⟨h.1, h.2.trans (by rw [vs])⟩

/-- A binary64 value times `2^k` is on the grid, for `k ≥ 0`. -/
private theorem grid_up {a : Binary64} (fa : Fin64 a) {k : ℤ} (hk : 0 ≤ k) : OnGrid (val a * 2 ^ k) := by
  obtain ⟨n, e, hv, hn, he⟩ := onGrid_val fa
  exact ⟨n, e + k, by rw [hv, zpow_add₀ (by norm_num)]; ring, hn, by omega⟩

/-- A binary64 value of size at least `2^t` times `2^-k` is on the grid, for `t - k ≥ -1021`. -/
private theorem grid_down {a : Binary64} (fa : Fin64 a) {k t : ℤ} (ha : (2 : ℝ) ^ t ≤ |val a|)
    (h : -1022 ≤ t - k) : OnGrid (val a * 2 ^ (-k)) := by
  obtain ⟨n, e, hv, hn, -⟩ := onGrid_val fa
  refine ⟨n, e - k, by rw [hv, sub_eq_add_neg, zpow_add₀ (by norm_num)]; ring, hn, ?_⟩
  have h2 : |val a| < 2 ^ (53 + e) := by
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos e), zpow_add₀ (by norm_num)]
    refine mul_lt_mul_of_pos_right ?_ (two_zpow_pos e)
    exact_mod_cast hn
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (ha.trans_lt h2)
  omega

private theorem erf_abs_lt (t : ℝ) : |erf t| < 1 := by
  have a := FloatLib.Numerics.erf_lt_one t
  have b := FloatLib.Numerics.erf_lt_one (-t)
  rw [erf_neg] at b
  rw [abs_lt]; exact ⟨by linarith only [b], a⟩

/-- The ends of a value of size in `[2^(-1022+k), 2^k)` are finite and of that size. -/
private theorem ends_scaled {a b : Binary64} {w : ℝ} {k : ℤ} (h : EnclX a b w) (k0 : 0 ≤ k) (k6 : k ≤ 600)
    (h1 : (2 : ℝ) ^ (-1022 + k) ≤ |w|) (h2 : |w| < 2 ^ k) :
    Fin64 a ∧ Fin64 b ∧ (2 : ℝ) ^ (-1022 + k) ≤ |val a| ∧ |val a| ≤ 2 ^ k ∧
      (2 : ℝ) ^ (-1022 + k) ≤ |val b| ∧ |val b| ≤ 2 ^ k := by
  obtain ⟨⟨c1, c2, c3⟩, c4, -, -⟩ := h
  obtain ⟨t, ft, vt⟩ := pow2_fin (-1022 + k) (by omega) (by omega)
  obtain ⟨o, fo, vo⟩ := pow2_fin k (by omega) (by omega)
  have nt := neg_fin ft
  have no := neg_fin fo
  have vnt : val (-t) = -2 ^ (-1022 + k) := by rw [val_neg ft, vt]
  have vno : val (-o) = -2 ^ k := by rw [val_neg fo, vo]
  have p := two_zpow_pos (-1022 + k)
  obtain ⟨l1, l2⟩ := abs_lt.1 h2
  have fa : Fin64 a := by
    rcases c1 with e | ⟨f, -⟩
    · exfalso
      refine c3 (-o) no (.inl e) ?_
      rcases c2 with e2 | ⟨f2, u⟩
      · exact .inl e2
      · exact .inr ⟨f2, by rw [vno]; linarith only [u, l1]⟩
    · exact f
  have la : val a ≤ w := (c1.resolve_left fun e => ninf_not_fin (e ▸ fa)).2
  have fb : Fin64 b := by
    rcases c2 with e | ⟨f, -⟩
    · exfalso
      exact c3 o fo (.inr ⟨fa, by rw [vo]; linarith only [la, l2]⟩) (.inl e)
    · exact f
  have ub : w ≤ val b := (c2.resolve_left fun e => pinf_not_fin (e ▸ fb)).2
  have nb : ∀ z : Binary64, Fin64 z → val a < val z → val z < val b → False := fun z fz x y =>
    c3 z fz (.inr ⟨fa, x⟩) (.inr ⟨fb, y⟩)
  have a_lo : -2 ^ k ≤ val a := by
    by_contra c
    push Not at c
    exact nb (-o) no (by rw [vno]; exact c) (by rw [vno]; linarith only [l1, ub])
  have b_hi : val b ≤ 2 ^ k := by
    by_contra c
    push Not at c
    exact nb o fo (by rw [vo]; linarith only [la, l2]) (by rw [vo]; exact c)
  have ne : ∀ (s : Binary64), Fin64 s → val s = w → a = b := fun s fs e => by
    by_contra c; exact c4 c s fs e
  refine ⟨fa, fb, ?_⟩
  rcases le_total 0 w with hv | hv
  · rw [abs_of_nonneg hv] at h1 h2
    have a_pos : (2 : ℝ) ^ (-1022 + k) ≤ val a := by
      by_contra c
      push Not at c
      rcases eq_or_lt_of_le h1 with e | lt
      · have := ne t ft (vt.trans e)
        subst this
        linarith only [c, ub, e]
      · exact nb t ft (by rw [vt]; exact c) (by rw [vt]; linarith only [lt, ub])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos (p.trans_le a_pos)]; exact a_pos
    · rw [abs_of_pos (p.trans_le a_pos)]; linarith only [la, h2]
    · rw [abs_of_pos (by linarith only [ub, h1, p])]; linarith only [ub, h1]
    · rw [abs_of_pos (by linarith only [ub, h1, p])]; linarith only [b_hi]
  · rw [abs_of_nonpos hv] at h1 h2
    have b_neg : val b ≤ -2 ^ (-1022 + k) := by
      by_contra c
      push Not at c
      rcases eq_or_lt_of_le h1 with e | lt
      · have := ne (-t) nt (by rw [vnt, e, neg_neg])
        subst this
        linarith only [c, la, e]
      · exact nb (-t) nt (by rw [vnt]; linarith only [lt, la]) (by rw [vnt]; exact c)
    have bn : val b < 0 := by linarith only [b_neg, p]
    have an : val a < 0 := by linarith only [la, h1, p]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_neg an]; linarith only [la, h1]
    · rw [abs_of_neg an]; linarith only [a_lo]
    · rw [abs_of_neg bn]; linarith only [b_neg]
    · rw [abs_of_neg bn]; linarith only [ub, h2]

private theorem tiny_in {m : Mode} {x : Binary64} (hx : Fin64 x)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|) (h2 : |val x| < 1 / 2 ^ 30)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    EnclX (nfTinyEnds m x).1 (nfTinyEnds m x).2 (erf (val x)) := by
  have hx0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos _).trans_le h1)
  obtain ⟨k, hk, fsc, vsc, fik, vik, -, -⟩ := nf_scale hx h1 h2
  obtain ⟨k', hk', fik', vik', v210, vlo, H⟩ := nfTiny_near m hx h1 h2
  have ekk : k' = k := by
    have h : (2 : ℝ) ^ (-k') = 2 ^ (-k) := vik'.symm.trans vik
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h
    omega
  subst ekk
  have k0 : 0 ≤ k' := by omega
  have k6 : k' ≤ 600 := by omega
  have A := acc_encl hx hx0 hb
  set v := erf (val x) with hv
  set a := (nfAcc (bits64 x &&& 0x8000000000000000#64) x).1 with had
  set b := (nfAcc (bits64 x &&& 0x8000000000000000#64) x).2 with hbd
  change EnclX a b v at A
  obtain ⟨fa, fb, la, ua, lb, ub⟩ : Fin64 a ∧ Fin64 b ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a| ∧ |val a| ≤ 1 ∧
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |val b| ∧ |val b| ≤ 1 := by
    have h := ends_scaled (k := 0) A le_rfl (by norm_num) (by rwa [add_zero]) (by
      rw [zpow_zero]; exact erf_abs_lt _)
    rwa [add_zero, zpow_zero] at h
  set sc := nfSc_ (bits64 x &&& 0x7fffffffffffffff#64) with hsc
  set ik := nfIk (bits64 x &&& 0x7fffffffffffffff#64) with hik
  have pk := two_zpow_pos k'
  have big : (2 : ℝ) ^ (600 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have kle : (2 : ℝ) ^ k' ≤ 2 ^ (600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) k6
  have upb : ∀ t : ℝ, |t| ≤ 1 → |t * 2 ^ k'| ≤ 2 ^ (900 : ℤ) := fun t ht => by
    rw [abs_mul, abs_of_pos pk]
    exact (mul_le_mul_of_nonneg_right ht pk.le).trans (by rw [one_mul]; exact kle.trans big)
  have to1023 : ∀ t : ℝ, |t| ≤ 2 ^ (900 : ℤ) → |t| ≤ 2 ^ (1023 : ℤ) := fun t ht =>
    ht.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fa', va'⟩ := scale_mul m fa fsc vsc (grid_up fa k0) (to1023 _ (upb _ ua))
  obtain ⟨fb', vb'⟩ := scale_mul m fb fsc vsc (grid_up fb k0) (to1023 _ (upb _ ub))
  have nz : ∀ {t : ℝ}, (2 : ℝ) ^ (-1022 : ℤ) ≤ |t| → t ≠ 0 := fun h =>
    abs_pos.1 ((two_zpow_pos _).trans_le h)
  -- the scaled slow ends enclose `2^k·v`
  have S : EnclX (ExecFloat.Binary.mul a sc m) (ExecFloat.Binary.mul b sc m) (2 ^ k' * v) := by
    rw [mul_comm]
    refine enclX_scale pk A fa fb fa' fb' va' vb' (nz la) (nz lb) (fun e => by rw [e]) (fun z fz z1 z2 => ?_)
      (fun z fz e => ?_)
    · -- between the scaled ends: `z·2^-k` is a binary64
      have zb : |val z| ≤ 2 ^ (900 : ℤ) := by
        rw [va'] at z1; rw [vb'] at z2
        have l1 := (abs_le.1 (upb _ ua)).1
        have l2 := (abs_le.1 (upb _ ub)).2
        rw [abs_le]; constructor <;> linarith only [z1, z2, l1, l2]
      have zl : (2 : ℝ) ^ (-1022 + k') ≤ |val z| := by
        rw [zpow_add₀ (by norm_num)]
        rw [va'] at z1; rw [vb'] at z2
        have sa : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ k' ≤ |val a * 2 ^ k'| := by
          rw [abs_mul (val a), abs_of_pos pk]; exact mul_le_mul_of_nonneg_right la pk.le
        have sb : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ k' ≤ |val b * 2 ^ k'| := by
          rw [abs_mul (val b), abs_of_pos pk]; exact mul_le_mul_of_nonneg_right lb pk.le
        -- the ends have the sign of `v`
        have la' := (A.1.1.resolve_left fun e => ninf_not_fin (e ▸ fa)).2
        have ub' := (A.1.2.1.resolve_left fun e => pinf_not_fin (e ▸ fb)).2
        rcases le_total 0 (val z) with s | s
        · rw [abs_of_nonneg s]
          have apos : 0 ≤ val a := by
            by_contra c
            push Not at c
            have bneg : val b < 0 := by
              by_contra d
              push Not at d
              have bpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := by rwa [abs_of_nonneg d] at lb
              have aneg : val a ≤ -2 ^ (-1022 : ℤ) := by rw [abs_of_neg c] at la; linarith only [la]
              obtain ⟨o, fo, vo⟩ := exists_of_grid onGrid_zero (by
                rw [abs_zero]; exact (abs_nonneg (0 : ℝ)).trans (abs_le_big (by rw [abs_zero]; positivity)))
              have p := two_zpow_pos (-1022)
              exact A.1.2.2 o fo (.inr ⟨fa, by rw [vo]; linarith only [aneg, p]⟩)
                (.inr ⟨fb, by rw [vo]; linarith only [bpos, p]⟩)
            have := mul_neg_of_neg_of_pos bneg pk
            linarith only [this, s, z2]
          rw [abs_of_nonneg (mul_nonneg apos pk.le)] at sa
          linarith only [sa, z1]
        · rw [abs_of_nonpos s]
          have bneg : val b ≤ 0 := by
            by_contra c
            push Not at c
            have apos : 0 < val a := by
              by_contra d
              push Not at d
              have bpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := by rwa [abs_of_pos c] at lb
              have aneg : val a ≤ -2 ^ (-1022 : ℤ) := by rw [abs_of_nonpos d] at la; linarith only [la]
              obtain ⟨o, fo, vo⟩ := exists_of_grid onGrid_zero (by
                rw [abs_zero]; exact (abs_nonneg (0 : ℝ)).trans (abs_le_big (by rw [abs_zero]; positivity)))
              have p := two_zpow_pos (-1022)
              exact A.1.2.2 o fo (.inr ⟨fa, by rw [vo]; linarith only [aneg, p]⟩)
                (.inr ⟨fb, by rw [vo]; linarith only [bpos, p]⟩)
            have := mul_pos apos pk
            linarith only [this, s, z1]
          rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg bneg pk.le)] at sb
          linarith only [sb, z2]
      have g := grid_down fz (k := k') zl (by omega)
      have yb : |val z * 2 ^ (-k')| ≤ maxR := by
        refine abs_le_big ?_
        rw [abs_mul, abs_of_pos (two_zpow_pos _)]
        have : (2 : ℝ) ^ (-k') ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        exact (mul_le_mul zb this (two_zpow_pos _).le (two_zpow_pos _).le).trans (by rw [mul_one])
      obtain ⟨y, fy, vy⟩ := exists_of_grid g yb
      exact ⟨y, fy, by rw [vy, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]⟩
    · have g := grid_down fz (k := k') (t := -1022 + k') (by
        rw [e, abs_mul, abs_of_pos pk, zpow_add₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_right vlo pk.le) (by omega)
      have ev : val z * 2 ^ (-k') = v := by
        rw [e, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
      obtain ⟨y, fy, vy⟩ := exists_of_grid (ev ▸ g) (abs_le_big ((erf_abs_lt _).le.trans
        (one_le_zpow₀ (by norm_num) (by norm_num))))
      exact ⟨y, fy, vy⟩
  have E := endsDD_enclX m H (slow := (ExecFloat.Binary.mul a sc m, ExecFloat.Binary.mul b sc m)) S
  unfold nfTinyEnds
  dsimp only
  rw [← had, ← hbd, ← hsc, ← hik]
  set p := endsDD m (f64w nfEt) (nfTiny m x).1 (nfTiny m x).2
    (ExecFloat.Binary.mul a sc m, ExecFloat.Binary.mul b sc m) with hp
  -- scale back
  have av2 : |2 ^ k' * v| = |v| * 2 ^ k' := by rw [abs_mul, abs_of_pos pk, mul_comm]
  have w1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |2 ^ k' * v| := by
    rw [av2]; exact vlo.trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_zpow₀ (by norm_num) k0))
  -- the ends of `2^k·v`: finite, of size in `[2^(-1022+k), 2^k]`
  obtain ⟨f1, f2, l1, u1, l2, u2⟩ : Fin64 p.1 ∧ Fin64 p.2 ∧ (2 : ℝ) ^ (-1022 + k') ≤ |val p.1| ∧
      |val p.1| ≤ 2 ^ k' ∧ (2 : ℝ) ^ (-1022 + k') ≤ |val p.2| ∧ |val p.2| ≤ 2 ^ k' := by
    have vk : (2 : ℝ) ^ (-1022 + k') ≤ |2 ^ k' * v| := by
      rw [av2, zpow_add₀ (by norm_num)]; exact mul_le_mul_of_nonneg_right vlo pk.le
    have vb : |2 ^ k' * v| < 2 ^ k' := by
      rw [av2]; exact (mul_lt_mul_of_pos_right (erf_abs_lt _) pk).trans_eq (one_mul _)
    exact ends_scaled E k0 k6 vk vb
  have down1 : ∀ t : ℝ, |t| ≤ 2 ^ k' → |t * 2 ^ (-k')| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    exact (mul_le_mul_of_nonneg_right ht (two_zpow_pos _).le).trans_eq (by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero])
  have one900 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨g1, v1⟩ := scale_mul m f1 fik vik (grid_down f1 l1 (by omega)) ((down1 _ u1).trans one900)
  obtain ⟨g2, v2⟩ := scale_mul m f2 fik vik (grid_down f2 l2 (by omega)) ((down1 _ u2).trans one900)
  have fin := enclX_scale (c := 2 ^ (-k')) (two_zpow_pos _) E f1 f2 g1 g2 v1 v2
    (abs_pos.1 ((two_zpow_pos _).trans_le l1)) (abs_pos.1 ((two_zpow_pos _).trans_le l2))
    (fun e => by rw [e]) (fun z fz z1 z2 => ?_) (fun z fz e => ?_)
  · have ev : 2 ^ k' * v * 2 ^ (-k') = v := by
      rw [mul_comm (2 ^ k' : ℝ), mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    rwa [ev] at fin
  · have zb : |val z| ≤ 1 := by
      rw [v1] at z1; rw [v2] at z2
      have a1 := (abs_le.1 (down1 _ u1)).1
      have a2 := (abs_le.1 (down1 _ u2)).2
      rw [abs_le]; constructor <;> linarith only [z1, z2, a1, a2]
    have yb : |val z * 2 ^ k'| ≤ maxR := by
      refine abs_le_big ?_
      rw [abs_mul, abs_of_pos pk]
      exact (mul_le_mul_of_nonneg_right zb pk.le).trans (by rw [one_mul]; exact kle.trans big)
    obtain ⟨y, fy, vy⟩ := exists_of_grid (grid_up fz k0) yb
    exact ⟨y, fy, by rw [vy, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]⟩
  · have ev : val z = v := by
      rw [e, mul_comm (2 ^ k' : ℝ), mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have yb : |val z * 2 ^ k'| ≤ maxR := by
      refine abs_le_big ?_
      rw [ev, abs_mul, abs_of_pos pk]
      exact (mul_le_mul (erf_abs_lt _).le kle pk.le (by norm_num)).trans (by rw [one_mul]; exact big)
    obtain ⟨y, fy, vy⟩ := exists_of_grid (grid_up fz k0) yb
    exact ⟨y, fy, by rw [vy, ev, mul_comm]⟩

/-- **`erf_in`** encloses strictly, in every mode, on every `x`. -/
theorem nfIn_ok {f : Bool} {T : List (BitVec 64)} (hT : NfRowsOK f T) (m : Mode) : ErfSpec64In (nfInM f m T) := by
  have inf : ∀ (x : Binary64), (bits64 x &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 →
      nfInM f m T x = if (bits64 x).toNat < 0x8000000000000000 then (f64w eOne64, f64w eOne64)
        else (f64w eMOne64, f64w eMOne64) := by
    intro x h
    unfold nfInM
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (show bits64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 from
      BitVec.eq_of_toNat_eq h)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    have fin : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := by
      rw [hax]; have := (fin_iff_word64 x).1 hx; omega
    unfold nfInM
    dsimp only
    rw [ite_eq_left fin]
    by_cases c0 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64
    swap
    · rw [ite_eq_right c0]
      rw [hax] at c0
      exact big_encl hx (abs_pos.1 (by
        have h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wBig64 at c0; omega
        rw [abs_word hx h]; exact wordAbs_pos _)) c0
    rw [ite_eq_left c0]
    have hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 := hax ▸ c0
    by_cases c1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
    · rw [ite_eq_left c1]
      have r : wTiny64 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat := by
        rw [BitVec.toNat_sub, show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at c1
        have := (bits64 x &&& 0x7fffffffffffffff#64).isLt
        unfold wTiny64 wBig64 at *
        omega
      have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [← hax]; unfold wTiny64 at r; omega
      have av := abs_word hx h52
      have h0 : val x ≠ 0 := abs_pos.1 (by rw [av]; exact wordAbs_pos _)
      obtain ⟨e, B, H⟩ := nfRow_near f m hT r c0
      rw [hax, ← av] at H
      -- the slow ends enclose `erf |x|`
      have S : EnclX (nfAcc 0#64 x).1 (nfAcc 0#64 x).2 (erf |val x|) := by
        obtain ⟨-, n63, k1, k2⟩ := ea_cell hx h0 hb
        rw [← sp64_bits] at n63 k1 k2
        have p : 0 < erf |val x| := FloatLib.Numerics.erf_pos (abs_pos.2 h0)
        have h := cellIn_enclX false (n := eaN F64.CR.AccData.D (bits64 x).toNat) (by omega) (v := erf |val x|)
          (by rwa [abs_of_pos p]) (by rwa [abs_of_pos p]) (by simp [not_lt.2 p.le])
        unfold nfAcc cellEndsF
        rw [eaNR_eq x hb]
        exact h
      have E := endsDD_enclX m H S
      unfold oddEnds
      rw [erf_sgn hx h52]
      split_ifs
      · exact E
      · exact enclX_neg E
    rw [ite_eq_right c1]
    by_cases c2 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfMin
    · rw [ite_eq_left c2]
      by_cases c3 : bits64 x &&& 0x7fffffffffffffff#64 = 0#64
      · rw [ite_eq_left c3]
        have v0 : val x = 0 := by
          have h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by rw [← hax, c3]; rfl
          exact (val_word_sign x hx).2.2.2 h
        dsimp only
        rw [v0, erf_zero]
        have := encl_self hx
        rw [v0] at this
        exact ⟨this, fun ne => absurd rfl ne, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · rw [ite_eq_right c3]
        have h0 : val x ≠ 0 := by
          refine (val_ne_zero_of_word hx fun h => c3 (BitVec.eq_of_toNat_eq ?_))
          rw [hax, h]; rfl
        exact acc_encl hx h0 hb
    rw [ite_eq_right c2]
    have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [← hax]; unfold nfMin at c2; omega
    have av := abs_word hx h52
    have ct : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny64 := by
      rw [BitVec.toNat_sub, show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at c1
      unfold wTiny64 wBig64 at *
      omega
    refine tiny_in hx ?_ ?_ hb
    · have e : wordAbs nfMin = 2 ^ (-1022 : ℤ) := by unfold wordAbs nfMin; norm_num
      rw [av, ← e, ← hax]
      rcases eq_or_lt_of_le (not_lt.1 c2) with h | h
      · rw [← h]
      · exact (wordAbs_lt (by unfold nfMin; norm_num) h).le
    · have e : wordAbs wTiny64 = 1 / 2 ^ 30 := by unfold wordAbs wTiny64; norm_num
      rw [av, ← e, ← hax]
      exact wordAbs_lt (by unfold nfMin at c2; omega) ct
  · rw [inf _ (by decide +kernel), ite_eq_left (by decide +kernel)]; rfl
  · rw [inf _ (by decide +kernel), ite_eq_right (by decide +kernel)]; rfl
  · have h : 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra c
      rcases eq_or_lt_of_le (not_lt.1 c) with e | lt
      · have := toNatBits_lt64 x
        have d : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
            ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x] at hx
        rcases d with d | d <;> rw [d] at hx <;> exact absurd hx (by decide +kernel)
      · exact nan_not_fin hx ((fin_iff_word64 x).2 (by omega))
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    have e : nfInM f m T x = (altNaN64, altNaN64) := by
      unfold nfInM
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (fun c => by rw [c] at hax; simp at hax; omega)]
      rfl
    rw [e]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · have h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra c
      exact val_ne_zero_of_word hx c h0
    have ax : bits64 x &&& 0x7fffffffffffffff#64 = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [sp64_absW x, h]; rfl)
    unfold nfInM
    dsimp only
    rw [ax]
    rfl

end Mathri.Erf
