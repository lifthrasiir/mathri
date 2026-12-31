/-
**`hypot3f` is correctly rounded** (`hypF_spec`), with no axiom: the argument of `hypotf`
(`Mathri.Hypot.F32`) with a third square.
-/
module

public import Mathri.Special.Hypot3.F32.Fn
public import Mathri.Special.Hypot3.F32.Err
import Mathri.Special.Cathetus.F32.Words
import Mathri.Special.F32.RootRound
import Mathri.Special.F64.RootScale
public import Mathri.Hypot.F32.Err
import Mathri.Hypot.F32.CR.Spec
import Mathri.F64.FastSum
import Mathri.F64.Next
import Mathri.F64.Sign
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.Special.Hypot3
open Mathri.Hypot (IsInf32 ovf32)
open Mathri.F32 (inf32 zero32)
open Mathri.Special.Cathetus.F32 (wAbs_toNat fin_iff_wAbs inf_iff_wAbs nan_wAbs)

set_option exponentiation.threshold 2000

/-- **`m² − big` is exact.** -/
private theorem mm_big {m b : Binary64} (fm : Fin64 m) (fb : Fin64 b) {j f k e : ℤ}
    (hm : val m = j * 2 ^ f) (hj0 : 0 < j) (hj : j < 2 ^ 25) (hf : -150 ≤ f)
    (hb : val b = (k : ℝ) ^ 2 * 2 ^ (2 * e)) (hk : |k| < 2 ^ 24) (he : -149 ≤ e)
    (h1 : val b ≤ 2 * val m ^ 2) (h2 : val m ^ 2 ≤ 4 * val b) (hB : val b ≤ 2 ^ (900 : ℤ)) :
    Fin64 (m * m - b) ∧ val (m * m - b) = val m ^ 2 - val b := by
  have b0 : 0 ≤ val b := hb ▸ mul_nonneg (sq_nonneg _) (two_zpow_pos _).le
  have T : (8 : ℝ) * 2 ^ (900 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 900 + 100 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have T' : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have m4 : val m ^ 2 ≤ 2 ^ (1000 : ℤ) := by
    have := two_zpow_pos (900 : ℤ)
    linarith only [h2, hB, T, this]
  have pf : ∀ i : ℤ, ((2 : ℝ) ^ i) ^ 2 = 2 ^ (2 * i) := fun i => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  have em : val m ^ 2 = (j : ℝ) ^ 2 * 2 ^ (2 * f) := by rw [hm, mul_pow, pf]
  have gmm : OnGrid (val m * val m) := by
    rw [← sq, em]
    refine ⟨j ^ 2, 2 * f, by push_cast; rfl, ?_, by omega⟩
    have : j ^ 2 < 2 ^ 25 * 2 ^ 25 := by rw [sq]; exact mul_lt_mul'' hj hj hj0.le hj0.le
    rw [abs_of_nonneg (sq_nonneg _)]; omega
  have fmm : Fin64 (m * m) := mul_fin fm fm (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact m4.trans T')
  have vmm : val (m * m) = val m ^ 2 := by rw [mul_val fmm, roundAt_of_onGrid gmm, sq]
  -- the difference is on the grid
  have gd : OnGrid (val m ^ 2 - val b) := by
    have k2 : k ^ 2 < 2 ^ 48 := by
      have := mul_lt_mul'' hk hk (abs_nonneg _) (abs_nonneg _)
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at this
      rw [sq]; omega
    have j2 : j ^ 2 < 2 ^ 50 := by
      have : j ^ 2 < 2 ^ 25 * 2 ^ 25 := by rw [sq]; exact mul_lt_mul'' hj hj hj0.le hj0.le
      omega
    have key : ∀ g : ℤ, -1074 ≤ g → ∀ n : ℤ, val m ^ 2 - val b = n * 2 ^ g →
        |val m ^ 2 - val b| < 2 ^ 53 * 2 ^ g → OnGrid (val m ^ 2 - val b) := by
      intro g hg n hn hlt
      refine ⟨n, g, hn, ?_, hg⟩
      rw [hn, abs_mul, abs_of_pos (two_zpow_pos g)] at hlt
      have := lt_of_mul_lt_mul_right hlt (two_zpow_pos g).le
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have split : ∀ {a c : ℤ}, c ≤ a → (2 : ℝ) ^ a = (2 ^ (a - c).toNat : ℤ) * 2 ^ c := fun {a c} h => by
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have m0 : 0 ≤ val m ^ 2 := sq_nonneg _
    have dabs : |val m ^ 2 - val b| ≤ 3 * val b ∧ |val m ^ 2 - val b| ≤ val m ^ 2 := by
      constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2, b0, m0]
    rcases le_total (2 * e) (2 * f) with c | c
    · refine key (2 * e) (by omega) (j ^ 2 * 2 ^ (2 * f - 2 * e).toNat - k ^ 2) ?_ ?_
      · rw [em, hb, split c]; push_cast; ring
      · refine dabs.1.trans_lt ?_
        have : (k : ℝ) ^ 2 < 2 ^ 48 := by exact_mod_cast k2
        have := mul_lt_mul_of_pos_right this (two_zpow_pos (2 * e))
        rw [← hb] at this
        have p := two_zpow_pos (2 * e)
        linarith only [this, p]
    · refine key (2 * f) (by omega) (j ^ 2 - k ^ 2 * 2 ^ (2 * e - 2 * f).toNat) ?_ ?_
      · rw [em, hb, split c]; push_cast; ring
      · refine dabs.2.trans_lt ?_
        have : (j : ℝ) ^ 2 < 2 ^ 50 := by exact_mod_cast j2
        have := mul_lt_mul_of_pos_right this (two_zpow_pos (2 * f))
        rw [← em] at this
        have p := two_zpow_pos (2 * f)
        linarith only [this, p]
  have fd : Fin64 (m * m - b) := sub_fin fmm fb (by
    rw [vmm]
    refine le_trans ?_ T'
    rw [abs_le]
    constructor <;> linarith only [m4, h1, b0, sq_nonneg (val m), h2, hB, T, two_zpow_pos (900 : ℤ)])
  exact ⟨fd, by rw [sub_val fd, vmm, roundAt_of_onGrid gd]⟩

/-- **`RN(a − mid) = sm` only if `a − mid = sm`**, for `0 ≤ sm ≤ mid`. -/
private theorem rn_sub_eq {a mid sm : ℝ} (ga : OnGrid a) (gm : OnGrid mid) (_gs : OnGrid sm) (s0 : 0 ≤ sm)
    (sm' : sm ≤ mid) (hm : mid = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ mid) (h : Model.roundAt fmt (a - mid) = sm) :
    a - mid = sm := by
  have m0 : 0 ≤ mid := s0.trans sm'
  rcases hm with hm | hm
  · rw [hm, sub_zero] at h ⊢
    rwa [roundAt_of_onGrid ga] at h
  have mp : 0 < mid := (two_zpow_pos _).trans_le hm
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow mp (one_lt_two (α := ℝ))
  have hE : -1022 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hm.trans_lt hE2)
    omega
  have g2 : OnGrid (2 * mid) := by
    obtain ⟨n, e, hn, hn', he⟩ := gm
    exact ⟨n, e + 1, by rw [hn, zpow_add_one₀ (by norm_num)]; ring, hn', by omega⟩
  by_cases h1 : a ≤ 2 * mid
  · by_cases h2 : mid ≤ 2 * a
    · rw [sterbenz ga gm h1 h2] at h; exact h
    · exfalso
      have gh : OnGrid (-(2 : ℝ) ^ (-1023 : ℤ)) :=
        onGrid_neg (by simpa using onGrid_of_int 1 (-1023) (by norm_num) (by norm_num))
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 * 2 ^ (-1023 : ℤ) := by
        rw [show (-1022 : ℤ) = -1023 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      have : Model.roundAt fmt (a - mid) ≤ -(2 : ℝ) ^ (-1023 : ℤ) := by
        rw [← roundAt_of_onGrid gh]
        exact Model.roundAt_mono fmt (by linarith only [not_le.1 h2, hm, e])
      linarith only [this, h, s0, two_zpow_pos (-1023 : ℤ)]
  · exfalso
    have big := next_ge g2 (E := E + 1) (by rw [zpow_add_one₀ (by norm_num)]; linarith only [hE1]) ga
      (not_le.1 h1)
    have nx := onGrid_next hE gm hE1 hE2
    have u := two_zpow_pos (E - 52)
    have e2 : (2 : ℝ) ^ (E + 1 - 52) = 2 * 2 ^ (E - 52) := by
      rw [show E + 1 - 52 = E - 52 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    have : mid + 2 ^ (E - 52) ≤ Model.roundAt fmt (a - mid) := by
      rw [← roundAt_of_onGrid nx]
      exact Model.roundAt_mono fmt (by linarith only [big, e2, u])
    linarith only [this, h, sm', u]

/-- The word test of a finite value: zero, and else its sign. -/
private theorem sign_word {e : Binary64} (fe : Fin64 e) :
    (((word e &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat) ↔ val e = 0) ∧
    (val e ≠ 0 → ((word e).toNat < (0x8000000000000000#64).toNat ↔ 0 < val e)) := by
  have hw := toNatBits_lt64 e
  have c1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  have c2 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have c3 : (1#64).toNat = 1 := rfl
  have ew : (word e).toNat = ExecFloat.Binary.toNatBits e := toNat_ofNat_bits e
  rw [BitVec.toNat_and, c1, Nat.and_two_pow_sub_one_eq_mod, ew, c2, c3]
  obtain ⟨sp, sn, nz, zz⟩ := val_word_sign e fe
  have z : ExecFloat.Binary.toNatBits e % 2 ^ 63 = 0 ↔ val e = 0 :=
    ⟨zz, fun h => by by_contra c; exact nz c h⟩
  refine ⟨by rw [← z]; omega, fun ne => ?_⟩
  refine ⟨fun h => lt_of_le_of_ne (sp h) (Ne.symm ne), fun h => ?_⟩
  by_contra c
  exact absurd h (not_lt.2 (sn (not_lt.1 c)))

set_option maxRecDepth 8000 in
/-- **The side of the midpoint**: `m` nudged toward `h = √(big + mid + sm)`, or `m` on a tie. -/
theorem side_spec {mb : BitVec 64} {big mid sm : Binary64} (hbig : Sq big) (hmid : Sq mid)
    (hsm : Sq sm) (hle : val sm ≤ val mid)
    (fm : Fin64 (ExecFloat.Binary.ofNatBits mb.toNat : Binary64)) {j f : ℤ}
    (hm : val (ExecFloat.Binary.ofNatBits mb.toNat : Binary64) = j * 2 ^ f) (hj0 : 0 < j)
    (hj : j < 2 ^ 25) (hf : -150 ≤ f)
    (h1 : val big ≤ 2 * val (ExecFloat.Binary.ofNatBits mb.toNat : Binary64) ^ 2)
    (h2 : val (ExecFloat.Binary.ofNatBits mb.toNat : Binary64) ^ 2 ≤ 4 * val big) :
    let m2 := val (ExecFloat.Binary.ofNatBits mb.toNat : Binary64) ^ 2
    let N := val big + val mid + val sm
    (m2 = N → side mb big mid sm = ExecFloat.Binary.ofNatBits mb.toNat) ∧
      (N < m2 → side mb big mid sm = ExecFloat.Binary.ofNatBits (mb - 1#64).toNat) ∧
      (m2 < N → side mb big mid sm = ExecFloat.Binary.ofNatBits (mb + 1#64).toNat) := by
  intro m2 N
  obtain ⟨fb, -, k, e, hv, hk, he, bB⟩ := hbig
  obtain ⟨m, hmd⟩ : ∃ m : Binary64, m = ExecFloat.Binary.ofNatBits mb.toNat := ⟨_, rfl⟩
  rw [← hmd] at fm hm h1 h2
  have em2 : m2 = val m ^ 2 := by rw [hmd]
  have B900 : val big ≤ 2 ^ (900 : ℤ) := bB.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fd, vd⟩ := mm_big fm fb hm hj0 hj hf hv hk he h1 h2 B900
  have mid0 := sq_nn hmid
  have sm0 := sq_nn hsm
  have big0 : 0 ≤ val big := hv ▸ mul_nonneg (sq_nonneg _) (two_zpow_pos _).le
  have small : ∀ {a : Binary64}, Sq a → val a ≤ 2 ^ (900 : ℤ) := fun h => by
    obtain ⟨-, -, -, -, -, -, -, c⟩ := h
    exact c.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have midB := small hmid
  have smB := small hsm
  have T : (16 : ℝ) * 2 ^ (900 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 900 + 100 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have T' : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have T0 := two_zpow_pos (900 : ℤ)
  have dB : |val (m * m - big)| ≤ 4 * 2 ^ (900 : ℤ) := by
    rw [vd, abs_le]
    constructor <;> linarith only [h2, B900, big0, sq_nonneg (val m), T0]
  have fin : ∀ z : ℝ, |z| ≤ 16 * 2 ^ (900 : ℤ) → |z| ≤ 2 ^ (1023 : ℤ) := fun z h => h.trans (T.trans T')
  have fbm : Fin64 ((m * m - big) - mid) := sub_fin fd hmid.1 (fin _ (by
    have := abs_sub (val (m * m - big)) (val mid)
    rw [abs_of_nonneg mid0] at this
    linarith only [this, dB, midB, T0]))
  have vb := sub_val fbm
  have bB' : |val ((m * m - big) - mid)| ≤ 8 * 2 ^ (900 : ℤ) := by
    have g : OnGrid (8 * (2 : ℝ) ^ (900 : ℤ)) := by
      have : (8 : ℝ) * 2 ^ (900 : ℤ) = 2 ^ (903 : ℤ) := by
        rw [show (903 : ℤ) = 900 + 3 by norm_num, zpow_add₀ (by norm_num), mul_comm]; norm_num
      rw [this]; simpa using onGrid_of_int 1 903 (by norm_num) (by norm_num)
    have a := abs_le.1 dB
    rw [vb, abs_le]
    constructor
    · rw [← roundAt_of_onGrid (onGrid_neg g)]
      exact Model.roundAt_mono fmt (by linarith only [a.1, midB, T0])
    · conv_rhs => rw [← roundAt_of_onGrid g]
      exact Model.roundAt_mono fmt (by linarith only [a.2, mid0, T0])
  have fe : Fin64 (((m * m - big) - mid) - sm) := sub_fin fbm hsm.1 (fin _ (by
    have := abs_sub (val ((m * m - big) - mid)) (val sm)
    rw [abs_of_nonneg sm0] at this
    linarith only [this, bB', smB, T0]))
  have ve := sub_val fe
  -- the sign of `e` is that of `m² − N`
  have gd : OnGrid (val (m * m - big)) := onGrid_val fd
  have gmid : OnGrid (val mid) := onGrid_val hmid.1
  have gsm : OnGrid (val sm) := onGrid_val hsm.1
  have gb : OnGrid (val ((m * m - big) - mid)) := onGrid_val fbm
  have norm : ∀ {a : Binary64}, Sq a → val a = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := fun h =>
    (sq_low h).imp id (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have eN : m2 - N = val (m * m - big) - val mid - val sm := by
    rw [vd, em2]; simp only [N]; ring
  have key : (val (((m * m - big) - mid) - sm) = 0 ↔ m2 = N) ∧
      (N < m2 → 0 < val (((m * m - big) - mid) - sm)) ∧
      (m2 < N → val (((m * m - big) - mid) - sm) < 0) := by
    have ex : val ((m * m - big) - mid) = val sm → val (m * m - big) - val mid = val sm := fun h =>
      rn_sub_eq gd gmid gsm sm0 hle (norm hmid) (vb ▸ h)
    have zero : val (((m * m - big) - mid) - sm) = 0 → val ((m * m - big) - mid) = val sm := fun h => by
      have := rn_sub_eq gb gsm onGrid_zero le_rfl sm0 (norm hsm) (ve ▸ h)
      linarith only [this]
    have up : N < m2 → 0 < val (((m * m - big) - mid) - sm) := fun h => by
      have c : val sm < val (m * m - big) - val mid := by linarith only [h, eN]
      have b1 : val sm ≤ val ((m * m - big) - mid) := by
        rw [vb, ← roundAt_of_onGrid gsm]; exact Model.roundAt_mono fmt c.le
      have b2 : val sm ≠ val ((m * m - big) - mid) := fun h' => c.ne' (ex h'.symm)
      have e0 : 0 ≤ val (((m * m - big) - mid) - sm) :=
        ve ▸ roundAt_nonneg (by linarith only [b1])
      exact lt_of_le_of_ne e0 (fun h' => b2 (zero h'.symm).symm)
    have down : m2 < N → val (((m * m - big) - mid) - sm) < 0 := fun h => by
      have c : val (m * m - big) - val mid < val sm := by linarith only [h, eN]
      have b1 : val ((m * m - big) - mid) ≤ val sm := by
        rw [vb]
        conv_rhs => rw [← roundAt_of_onGrid gsm]
        exact Model.roundAt_mono fmt c.le
      have b2 : val ((m * m - big) - mid) ≠ val sm := fun h' => c.ne (ex h')
      have e0 : val (((m * m - big) - mid) - sm) ≤ 0 := by
        rw [ve, ← roundAt_of_onGrid onGrid_zero]
        exact Model.roundAt_mono fmt (by linarith only [b1])
      exact lt_of_le_of_ne e0 (fun h' => b2 (zero h'))
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, up, down⟩
    · rcases lt_trichotomy N m2 with c | c | c
      · exact absurd h (up c).ne'
      · exact c.symm
      · exact absurd h (down c).ne
    · have c : val (m * m - big) - val mid = val sm := by linarith only [h, eN]
      have vb' : val ((m * m - big) - mid) = val sm := by rw [vb, c, roundAt_of_onGrid gsm]
      rw [ve, vb', sub_self, roundAt_of_onGrid onGrid_zero]
  obtain ⟨z, up, down⟩ := key
  have sg := sign_word fe
  unfold side
  rw [← hmd]
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (sg.1.2 (z.2 h))]
  · have p := up h
    rw [ite_eq_right (fun c => p.ne' (sg.1.1 c)), ite_eq_left ((sg.2 p.ne').2 p)]
  · have p := down h
    rw [ite_eq_right (fun c => p.ne (sg.1.1 c)),
      ite_eq_right (fun c => absurd ((sg.2 p.ne).1 c) (not_lt.2 p.le))]

set_option maxRecDepth 8000 in
/-- **The kernel rounds as `h`.** -/
private theorem hk_round {x y z : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hz : F32.Fin32 z)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2) :
    Fin64 (hkF (X64 x) (X64 y) (X64 z)) ∧ 0 ≤ val (hkF (X64 x) (X64 y) (X64 z)) ∧
      Model.roundAt F32.fmt (norm3 (F32.val x) (F32.val y) (F32.val z)) =
        Model.roundAt F32.fmt (val (hkF (X64 x) (X64 y) (X64 z))) := by
  have sP := sq_sqF hx
  have sQ := sq_sqF hy
  have sR := sq_sqF hz
  have vP := (sqF_spec hx).2
  have vQ := (sqF_spec hy).2
  have vR := (sqF_spec hz).2
  obtain ⟨N, hN⟩ : ∃ N, N = val (sqF x) + val (sqF y) + val (sqF z) := ⟨_, rfl⟩
  have eN : F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 = N := by rw [hN, vP, vQ, vR]
  have hN0 : 0 < N := eN ▸ h0
  have u0 := two_zpow_pos (-53 : ℤ)
  have ss := sum_spec hx hy hz h0
  dsimp only at ss
  rw [eN] at ss
  obtain ⟨⟨f2, gs, sB, hsN⟩, hNg⟩ := ss
  obtain ⟨fr, vr, r149, herr⟩ := root_err f2 gs hsN hNg
  set s := sqF x + sqF y + sqF z with hsdef
  obtain ⟨r, hr_def⟩ : ∃ r, r = ExecFloat.Binary.sqrt s := ⟨_, rfl⟩
  rw [← hr_def] at fr vr r149 herr
  have hs0 : 0 < val s := (two_zpow_pos _).trans_le gs
  have r0 : 0 ≤ val r := (two_zpow_pos _).le.trans r149
  have hcath : norm3 (F32.val x) (F32.val y) (F32.val z) = Real.sqrt N := by rw [norm3, eN]
  rw [hcath]
  have h0N := Real.sqrt_nonneg N
  have hu51 : (2 + 1 / 2 ^ 28) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 51 := by rw [zpow_neg]; norm_num
  have h51 : |val r - Real.sqrt N| ≤ Real.sqrt N / 2 ^ 51 := by
    refine herr.trans ((mul_le_mul_of_nonneg_right hu51 h0N).trans_eq ?_); ring
  have hh : |Real.sqrt N - val r| ≤ 9 / 4 * 2 ^ (-53 : ℤ) * val r := by
    rw [abs_sub_comm]
    have a := abs_le.1 h51
    have c : (2 + 1 / 2 ^ 28) * Real.sqrt N ≤ 9 / 4 * val r := by linarith only [a.1, h0N]
    refine herr.trans ?_
    have := mul_le_mul_of_nonneg_right c u0.le
    linarith only [this]
  have e : hkF (X64 x) (X64 y) (X64 z) =
      if ((word r + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then
        hkSlow (sqF x) (sqF y) (sqF z) (word r)
      else r := by
    have er : ExecFloat.Binary.ofNatBits (word r).toNat = r := by
      rw [show (word r).toNat = _ from toNat_ofNat_bits r, ExecFloat.Binary.ofNatBits_toNatBits]
    unfold hkF
    dsimp only
    change (if ((word (ExecFloat.Binary.sqrt s) + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then
        hkSlow (sqF x) (sqF y) (sqF z) (word (ExecFloat.Binary.sqrt s))
      else ExecFloat.Binary.ofNatBits (word (ExecFloat.Binary.sqrt s)).toNat) = _
    rw [← hr_def, er]
  have wn : (word r).toNat = ExecFloat.Binary.toNatBits r := toNat_ofNat_bits r
  rw [e]
  simp only [near_iff, wn]
  by_cases hr : (2 : ℝ) ^ (-126 : ℤ) ≤ val r
  swap
  · have ht : Model.roundAt F32.fmt (Real.sqrt N) = Model.roundAt F32.fmt (val r) := by
      obtain ⟨a, ha⟩ := F32_onGrid_int (F32.onGrid_val hx)
      obtain ⟨b, hb⟩ := F32_onGrid_int (F32.onGrid_val hy)
      obtain ⟨c, hc⟩ := F32_onGrid_int (F32.onGrid_val hz)
      have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
        rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      have hM : (Real.sqrt N) ^ 2 = 4 * ((a ^ 2 + b ^ 2 + c ^ 2 : ℤ) : ℝ) * (2 ^ (-150 : ℤ)) ^ 2 := by
        rw [Real.sq_sqrt hN0.le, ← eN, ha, hb, hc, e149]; push_cast; ring
      exact Mathri.Special.RootRound.round_tiny_sq h0N hM r0 (not_le.1 hr) h51
    split_ifs
    · have hW : (word r).toNat < wSub.toNat := by
        rw [wn, show wSub.toNat = 0x3810000000000000 from rfl]
        obtain ⟨-, hw52, hwv⟩ := pos_word fr
          ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ -149 by norm_num)).trans r149)
        by_contra hc
        have hbb := (wordAbs_bounds 0x3810000000000000).1
        have hle : wordAbs 0x3810000000000000 ≤ val r := by
          rw [hwv]
          rcases eq_or_lt_of_le (not_lt.1 hc) with h | h
          · rw [h]
          · exact (wordAbs_lt (by norm_num) h).le
        refine hr (le_trans ?_ (hbb.trans hle))
        norm_num
      unfold hkSlow
      rw [ite_eq_left hW, wn, ExecFloat.Binary.ofNatBits_toNatBits]
      exact ⟨fr, r0, ht⟩
    · exact ⟨fr, r0, ht⟩
  split_ifs with hn
  swap
  · exact ⟨fr, r0, Mathri.Special.RootRound.round_fast9 fr hr hh hn⟩
  obtain ⟨hs63, hE, -⟩ := word_normal fr hr
  obtain ⟨fm, fp, fn, ⟨j, f, hm, hj0, hj, hf⟩, pp, pn, hmr, hup, hdn⟩ :=
    Mathri.Special.RootRound.round_mid9 fr hr hh hn
  have hms : |val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) - Real.sqrt (val s)| ≤
      Real.sqrt (val s) / 8 := by
    have hp := two_zpow_pos (-126)
    have hq := round_err (Real.sqrt (val s))
    rw [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    refine mid_close (Real.sqrt_nonneg _) (hp.le.trans hr) ?_ hq ?_ ?_ hmr
    · rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-126 : ℤ) / 2 ^ 40 := by
        rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    · rw [one_div, ← zpow_natCast, ← zpow_neg,
        show (2 : ℝ) * 2 ^ (-52 : ℤ) = 2 ^ (-51 : ℤ) by
          rw [show (-51 : ℤ) = -52 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hm0 : 0 < val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) := by
    rw [hm]; exact mul_pos (by exact_mod_cast hj0) (two_zpow_pos _)
  obtain ⟨b1, b2, b3⟩ := mb_toNat (word r) (by rw [wn]; exact hs63)
  rw [wn] at b1 b2 b3
  unfold hkSlow
  have hW : ¬ (word r).toNat < wSub.toNat := by
    rw [wn, show wSub.toNat = 0x3810000000000000 from rfl]; omega
  rw [ite_eq_right hW]
  dsimp only
  -- the squares in order
  obtain ⟨shi, vhi⟩ := max_spec sP sQ
  obtain ⟨slo, vlo⟩ := min_spec sP sQ
  obtain ⟨stm, vtm⟩ := min_spec shi sR
  obtain ⟨sbig, vbig⟩ := max_spec shi sR
  obtain ⟨smid, vmid⟩ := max_spec slo stm
  obtain ⟨ssm, vsm⟩ := min_spec slo stm
  set big := maxW (maxW (sqF x) (sqF y)) (sqF z) with hbigd
  set mid := maxW (minW (sqF x) (sqF y)) (minW (maxW (sqF x) (sqF y)) (sqF z)) with hmidd
  set sm := minW (minW (sqF x) (sqF y)) (minW (maxW (sqF x) (sqF y)) (sqF z)) with hsmd
  have esum : val big + val mid + val sm = N := by
    have a := max_add_min (val (sqF x)) (val (sqF y))
    have b := max_add_min (val (maxW (sqF x) (sqF y))) (val (sqF z))
    have c := max_add_min (val (minW (sqF x) (sqF y))) (val (minW (maxW (sqF x) (sqF y)) (sqF z)))
    rw [← vhi, ← vlo] at a
    rw [← vbig, ← vtm] at b
    rw [← vmid, ← vsm] at c
    rw [hN]; linarith only [a, b, c]
  have le1 : val sm ≤ val mid := by rw [vsm, vmid]; exact min_le_max
  have le2 : val mid ≤ val big := by
    rw [vmid, vbig, vlo, vtm, vhi]
    exact max_le (min_le_max.trans (le_max_left _ _))
      ((min_le_right _ _).trans (le_max_right _ _))
  have hq0 := Real.sqrt_nonneg (val s)
  have qq := Real.sq_sqrt hs0.le
  have mm := abs_le.1 hms
  have mlo : 49 / 64 * val s ≤ val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ 7 / 8 * Real.sqrt (val s) by linarith only [hq0])
      (show 7 / 8 * Real.sqrt (val s) ≤ val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) by
        linarith only [mm.1]) 2
    rw [mul_pow, qq] at this
    linarith only [this]
  have mhi : val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ^ 2 ≤ 81 / 64 * val s := by
    have := pow_le_pow_left₀ hm0.le
      (show val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ≤ 9 / 8 * Real.sqrt (val s) by
        linarith only [mm.2]) 2
    rw [mul_pow, qq] at this
    linarith only [this]
  generalize hk : 2 * (2 : ℝ) ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2 = k at hsN
  have close := abs_le.1 hsN
  have sN : (999 : ℝ) / 1000 * N ≤ val s ∧ val s ≤ 1001 / 1000 * N := by
    have c : k ≤ 1 / 1000 := by rw [← hk, zpow_neg]; norm_num
    have := mul_le_mul_of_nonneg_right c hN0.le
    constructor <;> linarith only [close.1, close.2, this]
  have h1 : val big ≤ 2 * val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ^ 2 := by
    linarith only [mlo, sN.1, esum, le1, le2, sq_nn ssm, sq_nn smid, hN0]
  have h2 : val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ^ 2 ≤ 4 * val big := by
    linarith only [mhi, sN.2, esum, le1, le2, hN0]
  have bn : (BitVec.toNat (word r >>> 29 <<< 29 + 0x10000000#64)) = midWord r := b1
  have sd := side_spec (mb := word r >>> 29 <<< 29 + 0x10000000#64) sbig smid ssm le1
    (by rw [bn]; exact fm) (j := j) (f := f) (by rw [bn]; exact hm) hj0 hj hf
    (by rw [bn]; exact h1) (by rw [bn]; exact h2)
  dsimp only at sd
  rw [esum, bn, b2, b3] at sd
  obtain ⟨tie, above, below⟩ := sd
  rcases lt_trichotomy (val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ^ 2) N with c | c | c
  · rw [below c]
    refine ⟨fp, pp.le, hup ?_⟩
    rw [Real.lt_sqrt hm0.le]; exact c
  · rw [tie c]
    refine ⟨fm, hm0.le, ?_⟩
    rw [← c, Real.sqrt_sq hm0.le]
  · rw [above c]
    refine ⟨fn, pn.le, hdn ?_⟩
    rw [Real.sqrt_lt' hm0]; exact c

/-- The overflow threshold as a numeral. -/
theorem ovf32_eq : ovf32 = 340282356779733661637539395458142568448 := by
  rw [Mathri.Hypot.ovf32_def]; norm_num

set_option maxRecDepth 8000 in
/-- **The binary32 kernel** on finite inputs. -/
theorem ker_spec {x y z : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hz : F32.Fin32 z) :
    (norm3 (F32.val x) (F32.val y) (F32.val z) < ovf32 →
      F32.Fin32 (ker x y z) ∧
        F32.val (ker x y z) = Model.roundAt F32.fmt (norm3 (F32.val x) (F32.val y) (F32.val z))) ∧
    (ovf32 ≤ norm3 (F32.val x) (F32.val y) (F32.val z) → ker x y z = inf32) := by
  by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2
  swap
  · have q := sq_nonneg (F32.val x)
    have r := sq_nonneg (F32.val y)
    have t := sq_nonneg (F32.val z)
    have hx0 : F32.val x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have hy0 : F32.val y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have hz0 : F32.val z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [h0, q, r, t])
    have k0 : ker x y z = zero32 := by
      unfold ker
      rw [abs_zero_word hx hx0, abs_zero_word hy hy0, abs_zero_word hz hz0]
      decide +kernel
    have n0 : norm3 (F32.val x) (F32.val y) (F32.val z) = 0 := by
      rw [norm3, hx0, hy0, hz0]; norm_num
    rw [n0, k0]
    refine ⟨fun _ => ⟨by decide, ?_⟩, fun h => ?_⟩
    · have h' : ExecFloat.Binary.toRat? (zero32 : Binary32) = some 0 := by decide +kernel
      have v0 := ExecFloat.Binary.toReal_of_toRat?_eq_some h'
      have : F32.val zero32 = 0 := by simpa using v0
      rw [this]; exact (F32.roundAt_of_onGrid F32.onGrid_zero).symm
    · rw [ovf32_eq] at h
      exact absurd h (by norm_num)
  obtain ⟨fz, z0, hzr⟩ := hk_round hx hy hz h0
  have hh0 : 0 ≤ norm3 (F32.val x) (F32.val y) (F32.val z) := Real.sqrt_nonneg _
  rw [ovf32_eq]
  unfold ker
  simp only [X64] at fz z0 hzr
  generalize hkF (extF (ExecFloat.Binary.abs x)) (extF (ExecFloat.Binary.abs y))
    (extF (ExecFloat.Binary.abs z)) = w at fz z0 hzr ⊢
  generalize norm3 (F32.val x) (F32.val y) (F32.val z) = h at hzr hh0
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · by_cases hzl : val w < 340282356779733661637539395458142568448
    · obtain ⟨f1, v1⟩ := rnd_spec_ovf fz z0 hzl
      exact ⟨f1, v1.trans hzr.symm⟩
    · exfalso
      have h1 := round32_le_max hh0 hl
      rw [hzr] at h1
      exact round32_gt_max (not_lt.1 hzl) ((le_abs_self _).trans h1)
  · by_cases hzl : val w < 340282356779733661637539395458142568448
    · exfalso
      have h1 := round32_le_max z0 hzl
      rw [← hzr] at h1
      exact round32_gt_max hl ((le_abs_self _).trans h1)
    · exact rnd_inf fz (not_lt.1 hzl)

set_option maxRecDepth 8000 in
/-- **`hypot3f` is correctly rounded.** -/
theorem hypF_spec : Spec32CR hypF := by
  have T : ∀ x : Binary32, (wAbs x).toNat < 2 ^ 31 := fun x => by
    rw [wAbs_toNat]; exact Nat.mod_lt _ (by norm_num)
  have test : ∀ x y z : Binary32,
      (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) ||| (wAbs z + 0x800000#32)).toNat <
        (0x80000000#32).toNat ↔ F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z := by
    intro x y z
    rw [fin_iff_wAbs, fin_iff_wAbs, fin_iff_wAbs]
    have e : ∀ x : Binary32, (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := fun x => by
      have := T x
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_or, BitVec.toNat_or, e, e, e, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    have hx := T x
    have hy := T y
    have hz := T z
    constructor
    · intro h
      have h1 := Nat.left_le_or.trans_lt h
      have h3 := Nat.right_le_or.trans_lt h
      have h2 := Nat.left_le_or.trans_lt h1
      have h4 := Nat.right_le_or.trans_lt h1
      omega
    · intro ⟨h1, h2, h3⟩
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) (by omega)
  have other : ∀ x y z : Binary32, ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) →
      hypF x y z = if wAbs x = 0x7f800000#32 then inf32
        else if wAbs y = 0x7f800000#32 then inf32
        else if wAbs z = 0x7f800000#32 then inf32
        else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    intro x y z h
    unfold hypF
    rw [ite_eq_right (fun h' => h ((test x y z).1 (of_decide_eq_true h')))]
    simp only [decide_eq_true_eq]
    rfl
  have fin : ∀ x y z : Binary32, F32.Fin32 x → F32.Fin32 y → F32.Fin32 z → hypF x y z = ker x y z := by
    intro x y z hx hy hz
    unfold hypF
    rw [ite_eq_left (decide_eq_true ((test x y z).2 ⟨hx, hy, hz⟩))]
  have nf : ∀ x : Binary32, IsInf32 x → ¬ F32.Fin32 x := by
    rintro x (rfl | rfl) <;> decide
  have nanf : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := by
    intro x h hf
    have := nan_wAbs h
    have := (fin_iff_wAbs x).1 hf
    omega
  refine ⟨fun x y z hx hy hz hl => ?_, fun x y z hx hy hz hl => ?_, fun x y z h => ?_,
    fun x y z hn hi => ?_, fun x y z hx hy hz x0 y0 z0 => ?_⟩
  · rw [fin x y z hx hy hz]; exact (ker_spec hx hy hz).1 hl
  · rw [fin x y z hx hy hz]; exact (ker_spec hx hy hz).2 hl
  · have nfin : ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) := by
      rintro ⟨fx, fy, fz⟩
      rcases h with h | h | h
      exacts [nf x h fx, nf y h fy, nf z h fz]
    rw [other x y z nfin]
    split_ifs with a b c
    any_goals rfl
    rcases h with h | h | h
    exacts [absurd ((inf_iff_wAbs x).1 h) a, absurd ((inf_iff_wAbs y).1 h) b,
      absurd ((inf_iff_wAbs z).1 h) c]
  · have nfin : ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) := by
      rintro ⟨fx, fy, fz⟩
      rcases hn with h | h | h
      exacts [nanf x h fx, nanf y h fy, nanf z h fz]
    rw [other x y z nfin, ite_eq_right (fun c => hi (.inl ((inf_iff_wAbs x).2 c))),
      ite_eq_right (fun c => hi (.inr (.inl ((inf_iff_wAbs y).2 c)))),
      ite_eq_right (fun c => hi (.inr (.inr ((inf_iff_wAbs z).2 c))))]
    decide
  · rw [fin x y z hx hy hz]
    have n0 : norm3 (F32.val x) (F32.val y) (F32.val z) = 0 := by
      rw [norm3, x0, y0, z0]; norm_num
    unfold ker
    rw [abs_zero_word hx x0, abs_zero_word hy y0, abs_zero_word hz z0]
    decide +kernel

end Mathri.Special.Hypot3.F32
