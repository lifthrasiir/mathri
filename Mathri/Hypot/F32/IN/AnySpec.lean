/-
**The enclosure of `hypotf_in` in every rounding mode.** The kernel `ikFA m` of
`Mathri.Hypot.F32.IN.AnyKer`, every operation rounding in the mode `m`, returns `[lo, hi]` around
`h = √(x² + y²)` with no binary32 strictly between, and `lo = hi` exactly when `h` is a binary32
(`ikA_enclX`); the whole function keeps `HypotSpec32In` in every mode (`hypotfInA_spec`).

* No binary32 lies strictly between `h` and `c`, nor at `h` unless it is `c` (`sandwich`): every
  rounding is monotone and exact on its grid, and binary32 squares are binary64 values.
* The sign of `E = sl - d` is that of `x² + y² - c²` (`e_sign`): `t = s - big` is exact (Sterbenz,
  `big ≤ s ≤ 2·big`), `d = c² - s` is exact (Sterbenz above `2^-140`, a short multiple of `2^-298`
  below), and `sl = rnd(x² + y² - s)` is exact in the nearest modes and has the sign of
  `x² + y² - s`, the same as that of `s - c²`, in the others.
-/
module

public import Mathri.Hypot.F32.IN.AnyKer
public import Mathri.F32.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-! ## The values -/

private theorem maxR_eq : F32.maxR = 16777215 * 2 ^ (104 : ℤ) := F32.posMax_eq

private theorem grid_maxR : F32.OnGrid F32.maxR := by
  rw [maxR_eq]; exact_mod_cast F32.onGrid_of_int 16777215 104 (by norm_num) (by norm_num)

/-- A binary32 square is at most `2^256`. -/
private theorem sq_le256 {x : Binary32} (hx : F32.Fin32 x) : F32.val x ^ 2 ≤ 2 ^ (256 : ℤ) := by
  have h := F32.abs_val_le_max hx
  rw [maxR_eq] at h
  have h2 : (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ (128 : ℤ) := by norm_num
  have h3 : |F32.val x| ^ 2 ≤ ((2 : ℝ) ^ (128 : ℤ)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (h.trans h2) 2
  rw [sq_abs] at h3
  exact h3.trans (le_of_eq (by norm_num))

private theorem le1023 {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ 2 * 2 ^ (256 : ℤ)) : |z| ≤ 2 ^ (1023 : ℤ) := by
  rw [abs_of_nonneg h0]
  refine h.trans ?_
  rw [show (2 : ℝ) * 2 ^ (256 : ℤ) = 2 ^ (257 : ℤ) by
    rw [show (257 : ℤ) = 1 + 256 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `P = x²`, exact in every mode. -/
theorem PM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (ExecFloat.Binary.mul (X64 x) (X64 x) m) ∧
      val (ExecFloat.Binary.mul (X64 x) (X64 x) m) = F32.val x ^ 2 := by
  obtain ⟨f, v⟩ := ext_spec (F32.abs_fin hx)
  rw [F32.val_abs hx] at v
  have e : val (X64 x) * val (X64 x) = F32.val x ^ 2 := by
    show val (extF (ExecFloat.Binary.abs x)) * val (extF (ExecFloat.Binary.abs x)) = _
    rw [v, ← sq, sq_abs]
  have r := mulM_exact m (a := X64 x) (b := X64 x) f f
    (by rw [e]; exact le1023 (sq_nonneg _) ((sq_le256 hx).trans (by norm_num)))
    (by rw [e]; exact grid32_sq (F32.onGrid_val hx))
  exact ⟨r.1, r.2.trans e⟩

/-- `s = rnd(x² + y²)`. -/
theorem sM_spec (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul (X64 x) (X64 x) m)
        (ExecFloat.Binary.mul (X64 y) (X64 y) m) m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.mul (X64 x) (X64 x) m)
        (ExecFloat.Binary.mul (X64 y) (X64 y) m) m) =
        Model.roundAt fmt (F32.val x ^ 2 + F32.val y ^ 2) m := by
  obtain ⟨fP, vP⟩ := PM_spec m hx
  obtain ⟨fQ, vQ⟩ := PM_spec m hy
  have := addM_spec m fP fQ (by
    rw [vP, vQ]
    exact le1023 (by positivity) (by linarith only [sq_le256 hx, sq_le256 hy]))
  rwa [vP, vQ] at this

/-! ## The sandwich -/

theorem roundAt32M_of_onGrid (m : Mode) {z : ℝ} (h : F32.OnGrid z) : Model.roundAt F32.fmt z m = z :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff z).2 h) m

/-- `√(rnd(N))` rounded, against a binary32 `z ≥ 0`: on the same side as `√N`. -/
theorem sandwich (m : Mode) {N : ℝ} (hN : 0 ≤ N) {z : ℝ} (hz : F32.OnGrid z) (z0 : 0 ≤ z) :
    (z ≤ Real.sqrt N → z ≤ Model.roundAt fmt (Real.sqrt (Model.roundAt fmt N m)) m) ∧
      (Real.sqrt N ≤ z → Model.roundAt fmt (Real.sqrt (Model.roundAt fmt N m)) m ≤ z) := by
  have g := grid32_64 hz
  have g2 := grid32_sq hz
  have hzs : Real.sqrt (z ^ 2) = z := Real.sqrt_sq z0
  constructor
  · intro h
    have h1 : z ^ 2 ≤ N := by
      have := pow_le_pow_left₀ z0 h 2; rwa [Real.sq_sqrt hN] at this
    have h2 := Model.roundAt_mono fmt h1 m
    rw [roundAtM_of_onGrid m g2] at h2
    have h3 := Real.sqrt_le_sqrt h2
    rw [hzs] at h3
    have h4 := Model.roundAt_mono fmt h3 m
    rwa [roundAtM_of_onGrid m g] at h4
  · intro h
    have h1 : N ≤ z ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg N) h 2; rwa [Real.sq_sqrt hN] at this
    have h2 := Model.roundAt_mono fmt h1 m
    rw [roundAtM_of_onGrid m g2] at h2
    have h3 := Real.sqrt_le_sqrt h2
    rw [hzs] at h3
    have h4 := Model.roundAt_mono fmt h3 m
    rwa [roundAtM_of_onGrid m g] at h4

/-- The same through the rounding to binary32. -/
theorem sandwich32 (m : Mode) {q : ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hq : q = Model.roundAt fmt (Real.sqrt (Model.roundAt fmt N m)) m) {z : ℝ} (hz : F32.OnGrid z)
    (z0 : 0 ≤ z) :
    (z ≤ Real.sqrt N → z ≤ Model.roundAt F32.fmt q m) ∧
      (Real.sqrt N ≤ z → Model.roundAt F32.fmt q m ≤ z) := by
  obtain ⟨a, b⟩ := sandwich m hN hz z0
  rw [← hq] at a b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Model.roundAt_mono F32.fmt (a h) m; rwa [roundAt32M_of_onGrid m hz] at this
  · have := Model.roundAt_mono F32.fmt (b h) m; rwa [roundAt32M_of_onGrid m hz] at this

/-- The binary64 word of the largest finite binary32. -/
theorem wM_spec : Fin64 (ExecFloat.Binary.ofNatBits wM : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wM : Binary64) = F32.maxR := by
  have f : Fin64 (ExecFloat.Binary.ofNatBits wM : Binary64) := F64.fin_of_word (by unfold wM; norm_num)
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM : Binary64) = wM :=
    F64.bits_lt64 _ (by unfold wM; norm_num)
  refine ⟨f, ?_⟩
  rw [F64.val_eq_wordVal f (by rw [hb]; unfold wM; norm_num), hb, maxR_eq]
  unfold F64.wordVal F64.wordAbs wM
  norm_num

/-! ## Fast2Sum in every mode -/

/-- Fast2Sum in the mode `m`: `s - big` is exact, so `small - (s - big)` is the rounding of
`big + small - s`. -/
theorem f2sM (m : Mode) {big small s : Binary64} (fb : Fin64 big) (fsm : Fin64 small) (fs : Fin64 s)
    (hs : val s = Model.roundAt fmt (val big + val small) m) (h0 : 0 ≤ val small)
    (hle : val small ≤ val big ∨ val big = 0)
    (hB : val big ≤ 2 ^ (1000 : ℤ)) (hS : val small ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (ExecFloat.Binary.sub small (ExecFloat.Binary.sub s big m) m) ∧
      val (ExecFloat.Binary.sub small (ExecFloat.Binary.sub s big m) m) =
        Model.roundAt fmt (val big + val small - val s) m := by
  obtain ⟨e1, e2, g1⟩ := pow1000
  have T0 := two_zpow_pos (1000 : ℤ)
  have gb := onGrid_val fb
  have hb0 : 0 ≤ val big := by
    rcases hle with h | h
    · exact h0.trans h
    · exact h.ge
  have hsb : val big ≤ val s :=
    calc val big = Model.roundAt fmt (val big) m := (roundAtM_of_onGrid m gb).symm
      _ ≤ Model.roundAt fmt (val big + val small) m := Model.roundAt_mono fmt (by linarith only [h0]) m
      _ = val s := hs.symm
  have hsu : val s ≤ 2 ^ (1001 : ℤ) :=
    calc val s = Model.roundAt fmt (val big + val small) m := hs
      _ ≤ Model.roundAt fmt (2 ^ (1001 : ℤ)) m := Model.roundAt_mono fmt (by
          rw [e1]; linarith only [hB, hS]) m
      _ = 2 ^ (1001 : ℤ) := roundAtM_of_onGrid m g1
  have hg1 : OnGrid (val s - val big) := by
    rcases hle with hle | hz
    · have st := sterbenz (onGrid_val fs) gb ?_ (by linarith only [hsb, hb0])
      · have := onGrid_roundAtM .nearest (val s - val big)
        rwa [st] at this
      calc val s = Model.roundAt fmt (val big + val small) m := hs
        _ ≤ Model.roundAt fmt (2 * val big) m := Model.roundAt_mono fmt (by linarith only [hle]) m
        _ = 2 * val big := roundAtM_of_onGrid m (onGrid_two_mul gb)
    · rw [hz, sub_zero]; exact onGrid_val fs
  rw [e1] at hsu
  obtain ⟨f1, v1⟩ := subM_exact m fs fb (by
    rw [abs_of_nonneg (by linarith only [hsb])]
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at hsu e2 T0
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    linarith only [hsu, hb0, e2, T0]) hg1
  obtain ⟨f2, v2⟩ := subM_spec m fsm f1 (by
    rw [v1, abs_le]
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at hsu hS e2 T0
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> linarith only [hsu, hsb, hb0, h0, hS, e2, T0])
  exact ⟨f2, by rw [v2, v1]; ring_nf⟩

/-- `sl = rnd(x² + y² - s)`, whichever of the squares the words pick as the larger. -/
theorem slM_spec (m : Mode) {P Q s : Binary64} (fP : Fin64 P) (fQ : Fin64 Q) (fs : Fin64 s)
    (vs : val s = Model.roundAt fmt (val P + val Q) m)
    (hP : val P = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val P) (hQ : val Q = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val Q)
    (bP : val P ≤ 2 ^ (1000 : ℤ)) (bQ : val Q ≤ 2 ^ (1000 : ℤ)) (cc : Bool)
    (hcc : cc = true ↔ ExecFloat.Binary.toNatBits P < ExecFloat.Binary.toNatBits Q) :
    Fin64 (ExecFloat.Binary.sub (if cc = true then P else Q)
        (ExecFloat.Binary.sub s (if cc = true then Q else P) m) m) ∧
      val (ExecFloat.Binary.sub (if cc = true then P else Q)
        (ExecFloat.Binary.sub s (if cc = true then Q else P) m) m) =
        Model.roundAt fmt (val P + val Q - val s) m := by
  have p0 : 0 ≤ val P := by rcases hP with h | h <;> [exact h.ge; exact (two_zpow_pos _).le.trans h]
  have q0 : 0 ≤ val Q := by rcases hQ with h | h <;> [exact h.ge; exact (two_zpow_pos _).le.trans h]
  have ch := f2s_choice fP fQ hP hQ
  cases cc
  · simp only [Bool.false_eq_true, ite_false]
    have hle := ch.2 (fun h => absurd (hcc.2 h) (by simp))
    exact f2sM m fP fQ fs vs q0 hle bP bQ
  · simp only [ite_true]
    have hle := ch.1 (hcc.1 rfl)
    have := f2sM m fQ fP fs (by rw [vs, add_comm]) p0 hle bQ bP
    rwa [add_comm (val Q)] at this

/-! ## The sign of `E` -/

/-- The sign of `rnd(rnd(a + b - s) - (C2 - s))`, `s = rnd(a + b)`: that of `a + b - C2`, when
`C2 ≤ s` rounding down and `s ≤ C2` rounding up. -/
theorem e_sign (m : Mode) {a b s C2 : ℝ} (ga : OnGrid a) (gb : OnGrid b) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ma : ∃ k : ℤ, a = k * 2 ^ (-298 : ℤ)) (mb : ∃ k : ℤ, b = k * 2 ^ (-298 : ℤ))
    (mC : ∃ k : ℤ, C2 = k * 2 ^ (-298 : ℤ)) (hs : s = Model.roundAt fmt (a + b) m)
    (hdn : IsDn m → C2 ≤ s) (hup : IsUp m → s ≤ C2) :
    (Model.roundAt fmt (Model.roundAt fmt (a + b - s) m - (C2 - s)) m = 0 ↔ a + b = C2) ∧
      (0 < Model.roundAt fmt (Model.roundAt fmt (a + b - s) m - (C2 - s)) m ↔ C2 < a + b) := by
  have mN := mult_add ma mb
  obtain ⟨ks, hks⟩ := roundAtM_mult m (by norm_num) mN.choose_spec
  rw [← hs] at hks
  have mNs := mult_sub mN ⟨ks, hks⟩
  obtain ⟨kl, hkl⟩ := roundAtM_mult m (by norm_num) mNs.choose_spec
  obtain ⟨j, hj⟩ := mult_sub ⟨kl, hkl⟩ (mult_sub mC ⟨ks, hks⟩)
  rw [(roundAtM_sign m hj).1, (roundAtM_sign m hj).2]
  have sl := roundAtM_sign m mNs.choose_spec
  set l := Model.roundAt fmt (a + b - s) m with hl
  rcases mode_kinds m with hm | hm | hm
  · have : l = a + b - s := by
      rw [hl, hs]; exact roundAtM_of_onGrid m (add_err_onGridM hm ga gb)
    rw [this]
    constructor <;> constructor <;> intro h <;> linarith
  · have hsN : s ≤ a + b := hs ▸ dn_le fmt hm (by linarith)
    have hC := hdn hm
    have l0 : 0 ≤ l := by
      rcases eq_or_lt_of_le (sub_nonneg.2 hsN) with h | h
      · exact (sl.1.2 h.symm).ge
      · exact (sl.2.2 h).le
    constructor
    · constructor
      · intro h
        have e1 : l = 0 := by linarith
        have e2 := sl.1.1 e1
        linarith
      · intro h
        have e2 : a + b - s = 0 := by linarith
        have := sl.1.2 e2
        linarith
    · constructor
      · intro h
        by_contra hc
        have e2 : a + b - s = 0 := by linarith
        have := sl.1.2 e2
        linarith
      · intro h
        rcases eq_or_lt_of_le hsN with e | e
        · linarith
        · have := sl.2.2 (by linarith)
          linarith
  · have hsN : a + b ≤ s := hs ▸ up_ge fmt hm (by linarith)
    have hC := hup hm
    have l0 : l ≤ 0 := by
      rcases eq_or_lt_of_le (sub_nonpos.2 hsN) with h | h
      · exact (sl.1.2 h).le
      · by_contra hc
        have := sl.2.1 (lt_of_not_ge hc)
        linarith
    constructor
    · constructor
      · intro h
        have e1 : l = 0 := by linarith
        have e2 := sl.1.1 e1
        linarith
      · intro h
        have e2 : a + b - s = 0 := by linarith
        have := sl.1.2 e2
        linarith
    · constructor
      · intro h; linarith
      · intro h; linarith

set_option exponentiation.threshold 2000 in
/-- `c² - s` is a binary64 value, `c` the binary32 rounding of the binary64 rounding of `√s`. -/
theorem d_exact (m : Mode) {s : ℝ} (gs : OnGrid s) (ms : ∃ k : ℤ, s = k * 2 ^ (-298 : ℤ)) (s0 : 0 ≤ s)
    {c : ℝ} (gc : F32.OnGrid c)
    (hc : c = Model.roundAt F32.fmt (Model.roundAt fmt (Real.sqrt s) m) m) :
    OnGrid (c ^ 2 - s) := by
  set r := Real.sqrt s with hr
  set q := Model.roundAt fmt r m with hq
  have r0 : 0 ≤ r := Real.sqrt_nonneg s
  have z64 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have q0 : 0 ≤ q := by have := Model.roundAt_mono fmt r0 m; rwa [z64] at this
  have c0 : 0 ≤ c := by
    have := Model.roundAt_mono F32.fmt q0 m
    rwa [roundAt32M_of_onGrid m (F32.onGrid_zero), ← hc] at this
  have eq := roundAtM_err m r
  rw [← hq, abs_of_nonneg r0] at eq
  have ec := roundAt32M_err m q
  rw [← hc, abs_of_nonneg q0] at ec
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  rw [hu] at eq
  have e23 : (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 := by norm_num
  have e149 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  rw [e23, e149] at ec
  obtain ⟨a1, a2⟩ := abs_le.1 eq
  obtain ⟨b1, b2⟩ := abs_le.1 ec
  obtain ⟨j, hj⟩ := mult_sub (grid32_sq_mult gc) ms
  by_cases hj53 : |j| < 2 ^ 53
  · rw [hj]; exact onGrid_of_int j (-298) hj53 (by norm_num)
  have hp := two_zpow_pos (-298 : ℤ)
  have big : 2 ^ 53 * (2 : ℝ) ^ (-298 : ℤ) ≤ |c ^ 2 - s| := by
    rw [hj, abs_mul, abs_of_pos hp]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hj53
  have e245 : 2 ^ 53 * (2 : ℝ) ^ (-298 : ℤ) = 1 / 2 ^ 245 := by norm_num
  rw [e245] at big
  have hrs : r ^ 2 = s := Real.sq_sqrt s0
  by_cases hsmall : r ≤ 1 / 2 ^ 140
  · exfalso
    have hcs : c ≤ 1 / 2 ^ 138 := by
      have : q ≤ 2 / 2 ^ 140 := by linarith only [a2, hsmall, hη, r0]
      linarith only [b2, this, q0]
    have hc2 : c ^ 2 ≤ 1 / 2 ^ 276 := by
      have := pow_le_pow_left₀ c0 hcs 2
      rw [div_pow, one_pow, ← pow_mul] at this; exact this
    have hs2 : s ≤ 1 / 2 ^ 280 := by
      have := pow_le_pow_left₀ r0 hsmall 2
      rw [div_pow, one_pow, ← pow_mul, hrs] at this; exact this
    have : |c ^ 2 - s| ≤ 1 / 2 ^ 276 := by
      rw [abs_le]; constructor <;> nlinarith only [hc2, hs2, s0, sq_nonneg c]
    linarith only [this, big]
  · have hr1 : 1 / 2 ^ 140 < r := lt_of_not_ge hsmall
    have hq1 : q ≤ 101 / 100 * r := by linarith only [a2, hr1, hη]
    have hq2 : 99 / 100 * r ≤ q := by linarith only [a1, hr1, hη]
    have hc1 : c ≤ 6 / 5 * r := by linarith only [b2, hq1, q0, hr1]
    have hc2 : 4 / 5 * r ≤ c := by linarith only [b1, hq2, q0, hr1]
    have l1 : (4 / 5 * r) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith only [r0]) hc2 2
    have l2 : c ^ 2 ≤ (6 / 5 * r) ^ 2 := pow_le_pow_left₀ c0 hc1 2
    have st := sterbenz (grid32_sq gc) gs (by nlinarith only [l2, hrs, r0])
      (by nlinarith only [l1, hrs, r0])
    have := onGrid_roundAtM .nearest (c ^ 2 - s)
    rwa [st] at this

set_option maxRecDepth 8000 in
/-- The word tests of the kernel on a multiple `e` of `2^-298`. -/
theorem signTestM {e : Binary64} (fe : Fin64 e) (he : ∃ k : ℤ, val e = k * 2 ^ (-298 : ℤ)) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) &&& 0x7fffffffffffffff#64).toNat <
      (1#64).toNat) ↔ val e = 0) ∧
    (val e ≠ 0 → ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e)).toNat <
      (0x8000000000000000#64).toNat ↔ 0 < val e)) := by
  obtain ⟨k, hk⟩ := he
  refine sign_test fe (roundAt_of_onGrid (onGrid_val fe)).symm (int_gap (M := 4 * k) ?_)
  rw [hk]; push_cast
  rw [show (-298 : ℤ) = 2 + -300 by norm_num, zpow_add₀ (by norm_num)]; ring

/-! ## The kernel -/

private theorem w_pm (n : ℕ) (h0 : 0 < n) (h1 : n < 2 ^ 32 - 1) :
    (BitVec.ofNat 32 n + 1#32).toNat = n + 1 ∧ (BitVec.ofNat 32 n - 1#32).toNat = n - 1 := by
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega

private theorem max_word : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
  have f : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) := F32.fin_of_word (by norm_num)
  refine ⟨f, ?_⟩
  rw [F32.val_eq_wordVal f (by rw [F32.bits_lt32 _ (by norm_num)]; norm_num),
    F32.bits_lt32 _ (by norm_num), maxR_eq]
  unfold F32.wordVal F32.wordAbs32
  norm_num

private theorem ninf_ne_of_fin {a : Binary32} (ha : F32.Fin32 a) : a ≠ F32.ninf := by
  rintro rfl; exact absurd ha (by decide)

private theorem pinf_ne_of_fin {a : Binary32} (ha : F32.Fin32 a) : a ≠ F32.pinf := by
  rintro rfl; exact absurd ha (by decide)

/-- `rnd` in the mode `m` up to the largest finite binary32. -/
private theorem rndM_spec' (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a)
    (hr : val a ≤ F32.maxR) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  have hr' : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal := by rw [abs_of_nonneg h0]; exact hr
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr'
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- The kernel in the mode `m`, on `ext |x|` and `ext |y|` as the program computes them. -/
def inKerA (m : Mode) (x y : Binary32) : Binary32 × Binary32 × Unit :=
  ikFA m (extM m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs y))

theorem inKerA_eq (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    inKerA m x y = ikFA m (X64 x) (X64 y) := by
  unfold inKerA X64
  rw [extM_eq m (F32.abs_fin hx), extM_eq m (F32.abs_fin hy)]

private theorem sq_zero_or' {x : Binary32} (hx : F32.Fin32 x) :
    F32.val x ^ 2 = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ F32.val x ^ 2 := by
  have := sq_zero_or hx; rwa [(sqF_spec hx).2] at this

set_option exponentiation.threshold 2000 in
set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **The kernel encloses `h` strictly in every mode** on finite inputs not both zero. -/
theorem ikA_enclX (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) :
    F32.EnclX (inKerA m x y).1 (inKerA m x y).2.1 (norm (F32.val x) (F32.val y)) := by
  set h := norm (F32.val x) (F32.val y) with hh
  set N := F32.val x ^ 2 + F32.val y ^ 2 with hNd
  have hh0 : 0 < h := Real.sqrt_pos.2 h0
  have hhN : h ^ 2 = N := Real.sq_sqrt h0.le
  -- constants
  have gB : OnGrid ((2 : ℝ) ^ (257 : ℤ)) := by
    simpa using onGrid_of_int 1 257 (by norm_num) (by norm_num)
  have eB : (2 : ℝ) ^ (257 : ℤ) = 2 * 2 ^ (256 : ℤ) := by
    rw [show (257 : ℤ) = 1 + 256 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have eC : 4 * (2 : ℝ) ^ (257 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 2 + 257 + 764 by norm_num, zpow_add₀ (by norm_num),
      zpow_add₀ (by norm_num)]
    have : (1 : ℝ) ≤ 2 ^ (764 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
    rw [h4]; nlinarith only [this, two_zpow_pos (257 : ℤ)]
  have e1000 : (2 : ℝ) ^ (256 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g298 : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
    simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
  have g149 : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
    simpa using F32.onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
  have z64 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have hx2 := sq_le256 hx
  have hy2 := sq_le256 hy
  have hN2 : N ≤ 2 ^ (257 : ℤ) := by rw [eB]; linarith only [hx2, hy2]
  -- the program
  rw [inKerA_eq m hx hy]
  simp only [ikFA, ikMainA]
  obtain ⟨fP, vP⟩ := PM_spec m hx
  obtain ⟨fQ, vQ⟩ := PM_spec m hy
  obtain ⟨fs, vs⟩ := sM_spec m hx hy
  generalize (ExecFloat.Binary.mul (X64 x) (X64 x) m : Binary64) = P at fP vP fs vs ⊢
  generalize (ExecFloat.Binary.mul (X64 y) (X64 y) m : Binary64) = Q at fQ vQ fs vs ⊢
  generalize (ExecFloat.Binary.add P Q m : Binary64) = s at fs vs ⊢
  have s0 : 0 ≤ val s := by
    rw [vs, ← z64]; exact Model.roundAt_mono fmt (by positivity) m
  have sB : val s ≤ 2 ^ (257 : ℤ) := by
    rw [vs, ← roundAtM_of_onGrid m gB]; exact Model.roundAt_mono fmt hN2 m
  obtain ⟨fq, vq⟩ := sqrtM_spec m fs s0
  generalize (ExecFloat.Binary.sqrt s m : Binary64) = q at fq vq ⊢
  have hq : val q = Model.roundAt fmt (Real.sqrt (Model.roundAt fmt N m)) m := by rw [vq, vs]
  have SW := fun {z : ℝ} (hz : F32.OnGrid z) (z0 : 0 ≤ z) => sandwich m h0.le hz z0
  rw [← hq] at SW
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ h := by
    rw [hh, Mathri.Hypot.norm, show (2 : ℝ) ^ (-149 : ℤ) = Real.sqrt (2 ^ (-298 : ℤ)) by
      rw [show (-298 : ℤ) = -149 * 2 by norm_num, zpow_mul, zpow_ofNat,
        Real.sqrt_sq (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt (norm2_ge hx hy h0)
  have q149 : (2 : ℝ) ^ (-149 : ℤ) ≤ val q := (SW g149 (two_zpow_pos _).le).1 h149
  obtain ⟨fM, vM⟩ := wM_spec
  by_cases hov : (ExecFloat.Binary.ofNatBits wM : Binary64) < q
  · -- past the largest finite binary32: `[M, +∞]`
    rw [ite_eq_left (decide_eq_true hov), ite_eq_left (decide_eq_true hov)]
    rw [lt_iff fM fq, vM] at hov
    have hM : F32.maxR < h := by
      by_contra hc
      exact absurd ((SW grid_maxR (by rw [maxR_eq]; positivity)).2 (not_lt.1 hc)) (not_le.2 hov)
    have e1 : (ExecFloat.Binary.ofNatBits (0x7f7fffff#32).toNat : Binary32) =
        ExecFloat.Binary.ofNatBits 0x7f7fffff := rfl
    have e2 : (ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat : Binary32) = F32.pinf := by decide
    rw [e1, e2]
    obtain ⟨fm, vm⟩ := max_word
    have he : F32.Encl (ExecFloat.Binary.ofNatBits 0x7f7fffff) F32.pinf h := by
      refine ⟨.inr ⟨fm, by rw [vm]; exact hM.le⟩, .inl rfl, fun z hz hlo hhi => ?_⟩
      rcases hlo with hlo | ⟨-, hlo⟩
      · exact ninf_ne_of_fin fm hlo
      · rw [vm] at hlo
        exact absurd ((le_abs_self _).trans (F32.abs_val_le_max hz)) (not_le.2 hlo)
    refine F32.enclX_of he (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (not_lt.2 hh0.le))
    · have := (le_abs_self _).trans (F32.abs_val_le_max hz)
      rw [e] at this; exact absurd this (not_le.2 hM)
    · rw [vm, maxR_eq] at e; norm_num at e
  · have hov' : ¬ decide ((ExecFloat.Binary.ofNatBits wM : Binary64) < q) = true :=
      fun e => hov (of_decide_eq_true e)
    rw [ite_eq_right hov', ite_eq_right hov']
    rw [lt_iff fM fq, vM, not_lt] at hov
    have q0 : 0 ≤ val q := (two_zpow_pos _).le.trans q149
    obtain ⟨fc, vc⟩ := rndM_spec' m fq q0 hov
    generalize (rndM m q : Binary32) = c at fc vc ⊢
    have SW32 : ∀ {z : ℝ}, F32.OnGrid z → 0 ≤ z →
        (z ≤ h → z ≤ F32.val c) ∧ (h ≤ z → F32.val c ≤ z) := by
      intro z hz z0
      obtain ⟨a, b⟩ := SW hz z0
      rw [vc]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := Model.roundAt_mono F32.fmt (a e) m; rwa [roundAt32M_of_onGrid m hz] at this
      · have := Model.roundAt_mono F32.fmt (b e) m; rwa [roundAt32M_of_onGrid m hz] at this
    have c149 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.val c := (SW32 g149 (two_zpow_pos _).le).1 h149
    have c0 : 0 < F32.val c := (two_zpow_pos _).trans_le c149
    obtain ⟨w0, w1⟩ := F32.word_pos fc c0
    obtain ⟨wp, wm⟩ := w_pm (ExecFloat.Binary.toNatBits c) w0 (by omega)
    simp only [toNat_ofNat_bits]
    generalize hcc : decide (ExecFloat.Binary.toNatBits P < ExecFloat.Binary.toNatBits Q) = cc
    -- multiples of `2^-298`
    have gx := F32.onGrid_val hx
    have gy := F32.onGrid_val hy
    have gc := F32.onGrid_val fc
    have ma := grid32_sq_mult gx
    have mb := grid32_sq_mult gy
    have mC := grid32_sq_mult gc
    have mN := mult_add ma mb
    obtain ⟨ks, hks⟩ := roundAtM_mult m (by norm_num) mN.choose_spec
    rw [← hNd, ← vs] at hks
    have ms : ∃ k : ℤ, val s = k * 2 ^ (-298 : ℤ) := ⟨ks, hks⟩
    -- `sl`
    have bP : val P ≤ 2 ^ (1000 : ℤ) := by rw [vP]; exact hx2.trans e1000
    have bQ : val Q ≤ 2 ^ (1000 : ℤ) := by rw [vQ]; exact hy2.trans e1000
    have vs' : val s = Model.roundAt fmt (val P + val Q) m := by rw [vs, vP, vQ]
    have hPz : val P = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val P := by rw [vP]; exact sq_zero_or' hx
    have hQz : val Q = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val Q := by rw [vQ]; exact sq_zero_or' hy
    obtain ⟨fsl, vsl⟩ := slM_spec m fP fQ fs vs' hPz hQz bP bQ cc (by rw [← hcc]; exact decide_eq_true_iff)
    generalize (ExecFloat.Binary.sub (if cc = true then P else Q)
      (ExecFloat.Binary.sub s (if cc = true then Q else P) m) m : Binary64) = sl at fsl vsl ⊢
    rw [vP, vQ, ← hNd] at vsl
    have slB : |val sl| ≤ 2 ^ (257 : ℤ) := by
      rw [vsl, abs_le]
      have := roundAtM_between m (onGrid_neg gB) gB (z := N - val s) (by linarith only [sB, h0])
        (by linarith only [hN2, s0])
      exact this
    -- `d = c² - s`, exact
    obtain ⟨fe, ve⟩ := extM_spec m fc
    have c2 : F32.val c ^ 2 ≤ 2 ^ (256 : ℤ) := sq_le256 fc
    have hcc2 : val (extM m c) * val (extM m c) = F32.val c ^ 2 := by rw [ve, sq]
    obtain ⟨fcc, vcc⟩ := mulM_exact m fe fe
      (by rw [hcc2, abs_of_nonneg (sq_nonneg _)]; linarith only [c2, eC, eB, two_zpow_pos (256 : ℤ)])
      (by rw [hcc2]; exact grid32_sq gc)
    rw [hcc2] at vcc
    generalize (ExecFloat.Binary.mul (extM m c) (extM m c) m : Binary64) = cc2 at fcc vcc ⊢
    have hcq : F32.val c = Model.roundAt F32.fmt (Model.roundAt fmt (Real.sqrt (val s)) m) m := by
      rw [vc, vq]
    have gd := d_exact m (onGrid_val fs) ms s0 gc hcq
    obtain ⟨fd, vd⟩ := subM_exact m fcc fs (by
      rw [vcc, abs_le]; constructor <;> linarith only [c2, sB, s0, sq_nonneg (F32.val c), eC, eB,
        two_zpow_pos (256 : ℤ)]) (by rw [vcc]; exact gd)
    rw [vcc] at vd
    generalize (ExecFloat.Binary.sub cc2 s m : Binary64) = d at fd vd ⊢
    -- `E`
    obtain ⟨fE, vE⟩ := subM_spec m fsl fd (by
      rw [vd]; rw [abs_le] at slB ⊢
      constructor <;> linarith only [slB.1, slB.2, c2, sB, s0, sq_nonneg (F32.val c), eC, eB,
        two_zpow_pos (256 : ℤ)])
    generalize (ExecFloat.Binary.sub sl d m : Binary64) = E at fE vE ⊢
    have hdn : IsDn m → F32.val c ^ 2 ≤ val s := fun hm => by
      have cq : F32.val c ≤ val q := vc ▸ dn_le F32.fmt hm q0
      have qs : val q ≤ Real.sqrt (val s) := vq ▸ dn_le fmt hm (Real.sqrt_nonneg _)
      have := pow_le_pow_left₀ c0.le (cq.trans qs) 2
      rwa [Real.sq_sqrt s0] at this
    have hup : IsUp m → val s ≤ F32.val c ^ 2 := fun hm => by
      have cq : val q ≤ F32.val c := vc ▸ up_ge F32.fmt hm q0
      have qs : Real.sqrt (val s) ≤ val q := vq ▸ up_ge fmt hm (Real.sqrt_nonneg _)
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (qs.trans cq) 2
      rwa [Real.sq_sqrt s0] at this
    have es := e_sign m (grid32_sq gx) (grid32_sq gy) (sq_nonneg _) (sq_nonneg _) ma mb mC
      (by rw [vs]) hdn hup
    rw [← hNd, ← vsl, ← vd, ← vE] at es
    have mE : ∃ k : ℤ, val E = k * 2 ^ (-298 : ℤ) := by
      obtain ⟨k1, hk1⟩ := roundAtM_mult m (by norm_num) (mult_sub mN ms).choose_spec
      rw [← hNd, ← vsl] at hk1
      have md : ∃ k : ℤ, val d = k * 2 ^ (-298 : ℤ) := by rw [vd]; exact mult_sub mC ms
      obtain ⟨k2, hk2⟩ := mult_sub ⟨k1, hk1⟩ md
      obtain ⟨k3, hk3⟩ := roundAtM_mult m (by norm_num) hk2
      exact ⟨k3, vE.trans hk3⟩
    have st0 := signTestM fE mE
    set v := N - F32.val c ^ 2 with hv
    have st : (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) &&& 0x7fffffffffffffff#64).toNat <
        (1#64).toNat) ↔ v = 0) ∧ (v ≠ 0 → ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E)).toNat <
        (0x8000000000000000#64).toNat ↔ 0 < v)) := by
      refine ⟨st0.1.trans (es.1.trans ⟨fun e => by rw [hv, e]; ring, fun e => by linarith⟩),
        fun hv0 => ?_⟩
      have hE0 : val E ≠ 0 := fun e => hv0 (by have := es.1.1 e; rw [hv, this]; ring)
      exact (st0.2 hE0).trans (es.2.trans ⟨fun e => by linarith, fun e => by linarith⟩)
    clear_value v
    unfold ikEnds
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · -- `h < c`: `[w - 1, c]`
      rw [ite_eq_right (fun h' => hv0.ne (st.1.1 h')),
        ite_eq_right (fun h' => absurd ((st.2 hv0.ne).1 h') (not_lt.2 hv0.le))]
      dsimp only
      rw [wm]
      have hhc : h < F32.val c := by
        rw [← abs_of_pos hh0, ← abs_of_pos c0]; exact sq_lt_sq.1 (by rw [hhN]; linarith only [hv0, hv])
      obtain ⟨fp, p0, pc, pz⟩ := F32.prev_spec (.inl ⟨fc, c0⟩)
      have below : F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32)
          < h := by
        by_contra hc
        exact absurd ((SW32 (F32.onGrid_val fp) p0).2 (not_lt.1 hc)) (not_le.2 (pc fc))
      have he : F32.Encl (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1)) c h := by
        refine ⟨.inr ⟨fp, below.le⟩, .inr ⟨fc, hhc.le⟩, fun z hz hlo hhi => ?_⟩
        rcases hlo with hlo | ⟨-, hlo⟩
        · exact ninf_ne_of_fin fp hlo
        rcases hhi with hhi | ⟨-, hhi⟩
        · exact pinf_ne_of_fin fc hhi
        exact absurd (pz z hz (.inr hhi)) (not_le.2 hlo)
      refine F32.enclX_of he (F32.encl_ne he (.inr ⟨fp, below⟩) (.inr ⟨fc, hhc⟩))
        (fun _ _ _ => ?_) (fun hn => absurd hn (not_lt.2 hh0.le))
      rw [F32.signBit_word _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    · -- `h = c`: `[c, c]`
      rw [ite_eq_left (st.1.2 hv0)]
      have : h = F32.val c := by
        rw [hh, Mathri.Hypot.norm, ← hNd, show N = F32.val c ^ 2 by linarith only [hv0, hv],
          Real.sqrt_sq c0.le]
      rw [this]; exact F32.enclX_self fc
    · -- `h > c`: `[c, w + 1]`
      rw [ite_eq_right (fun h' => hv0.ne' (st.1.1 h')), ite_eq_left ((st.2 hv0.ne').2 hv0)]
      dsimp only
      rw [wp]
      have hch : F32.val c < h := by
        rw [← abs_of_pos hh0, ← abs_of_pos c0]; exact sq_lt_sq.1 (by rw [hhN]; linarith only [hv0, hv])
      obtain ⟨nx, nz⟩ := F32.next_spec fc c0
      have above : ∀ z : Binary32, F32.Fin32 z → F32.val c < F32.val z → h < F32.val z := by
        intro z hz cz
        by_contra hc
        exact absurd ((SW32 (F32.onGrid_val hz) (c0.le.trans cz.le)).1 (not_lt.1 hc)) (not_le.2 cz)
      have hgt : F32.GtR (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) h := by
        rcases nx with nx | ⟨fn, cn⟩
        · exact .inl nx
        · exact .inr ⟨fn, above _ fn cn⟩
      have he : F32.Encl c (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) h := by
        refine ⟨.inr ⟨fc, hch.le⟩, ?_, fun z hz hlo hhi => ?_⟩
        · rcases hgt with g | ⟨fn, g⟩
          · exact .inl g
          · exact .inr ⟨fn, g.le⟩
        · rcases hlo with hlo | ⟨-, hlo⟩
          · exact ninf_ne_of_fin fc hlo
          obtain ⟨fn, nle⟩ := nz z hz hlo
          rcases hhi with hhi | ⟨-, hhi⟩
          · exact pinf_ne_of_fin fn hhi
          exact absurd nle (not_le.2 hhi)
      exact F32.enclX_of he (F32.encl_ne he (.inr ⟨fc, hch⟩) hgt) (fun _ _ e => absurd e c0.ne')
        (fun hn => absurd hn (not_lt.2 hh0.le))

set_option maxRecDepth 8000 in
/-- The kernel at two zeros: `[+0, +0]`, in every mode. -/
private theorem inKerA_zero (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hx0 : F32.val x = 0) (hy0 : F32.val y = 0) : inKerA m x y = (F32.zero32, F32.zero32, ()) := by
  unfold inKerA
  rw [abs_zero_word hx hx0, abs_zero_word hy hy0]
  cases m <;> decide

/-! ## The whole function -/

/-- `hypotf_in` in the mode `m`. -/
def hypotfInA (m : Mode) (x y : Binary32) : Binary32 × Binary32 :=
  ((hShellI (inKerA m) x y).1, (hShellI (inKerA m) x y).2.1)

/-- **`hypotf_in` encloses `hypot` in every rounding mode.** -/
theorem hypotfInA_spec (m : Mode) : HypotSpec32In (hypotfInA m) := by
  have zero_ends : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → F32.val x = 0 → F32.val y = 0 →
      (inKerA m x y).1 = F32.zero32 ∧ (inKerA m x y).2.1 = F32.zero32 := fun x y hx hy hx0 hy0 => by
    rw [inKerA_zero m hx hy hx0 hy0]; exact ⟨rfl, rfl⟩
  refine ⟨fun x y hx hy => ?_, ?_, ?_⟩
  · simp only [hypotfInA, (hShellI_ends (inKerA m) x y).1, (hShellI_ends (inKerA m) x y).2,
      hShell_fin _ hx hy]
    by_cases h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2
    · exact ikA_enclX m hx hy h0
    · have hx0 : F32.val x = 0 := by
        nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      have hy0 : F32.val y = 0 := by
        nlinarith only [h0, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
      obtain ⟨z1, z2⟩ := zero_ends x y hx hy hx0 hy0
      rw [z1, z2, Mathri.Hypot.norm, hx0, hy0]
      have h' : ExecFloat.Binary.toRat? (F32.zero32 : Binary32) = some 0 := by decide +kernel
      have hz := ExecFloat.Binary.toReal_of_toRat?_eq_some h'
      have fz : F32.Fin32 (F32.zero32 : Binary32) := by decide
      have vz : F32.val (F32.zero32 : Binary32) = Real.sqrt (0 ^ 2 + 0 ^ 2) := by
        norm_num; simpa using hz
      rw [← vz]; exact F32.enclX_self fz
  · have := hShell_ends (kerF := fun x y => (inKerA m x y).1) fun x y hx hy hx0 hy0 =>
      (zero_ends x y hx hy hx0 hy0).1
    simpa only [hypotfInA, (hShellI_ends (inKerA m) _ _).1] using this
  · have := hShell_ends (kerF := fun x y => (inKerA m x y).2.1) fun x y hx hy hx0 hy0 =>
      (zero_ends x y hx hy hx0 hy0).2
    simpa only [hypotfInA, (hShellI_ends (inKerA m) _ _).2] using this

end Mathri.Hypot.F32
