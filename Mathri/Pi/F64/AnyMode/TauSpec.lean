/-
The programs of `Mathri.Pi.F64.AnyMode.TauFn` keep the promises of the binary64 `tanpi` in the directed modes, for every
finite `x`: `tanpiTauF` is faithful and `tanpiTauLowF` within `2^19` ulp, both with the signed zeros and poles
(`tanpiTauF_spec`, `tanpiTauLowF_spec`), and `tanpiTauCR` is rounded in the mode, a signed zero, or NaN
(`tanpiTauCR_spec`). Its accurate path rests on `Mathri.TMD.tanpi_in_tmd`, as that of `mathri_tanpi_in` does.
-/
module

public import Mathri.Pi.F64.AnyMode.TauFn
public import Mathri.Pi.F64.AnyMode.TauTiny
public import Mathri.Pi.F64.AnyMode.NoFma.Prom
import all Mathri.Pi.F64.AnyMode.Spec
import all Mathri.Pi.F64.AnyMode.NoFma.Spec
import all Mathri.Pi.F64.AnyMode.NoFma.In
import all Mathri.Pi.F64.AnyMode.NoFma.Prom
import all Mathri.F64.ModeEnds
import Mathri.F64.TinyStep
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.Pi.F64.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 Mathri.TMD FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The kernel on the reduced argument -/

private theorem tau_wE : Fin64 (ExecFloat.Binary.ofNatBits wTauE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wTauE : Binary64) = 144 / 2 ^ 69 := by
  have := of_decodes (w := wTauE) (q := 144 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- **The exact points and the kernel**, for `y = 0` or `2^-60 ≤ |y| < 2^27`. -/
theorem tau_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) (m : Mode)
    {y : Binary64} (hy : Fin64 y) (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|) (hhi : |val y| < 2 ^ 27)
    {a : BitVec 32 × Binary64 × Binary64 × Binary64} (ha : a = tauArg m y) :
    (piExW a.2.1 a.1 63#32 0#32 = 0#64 ↔ ∃ j : ℤ, val y = j / 2) ∧
    (piExW a.2.1 a.1 31#32 0#32 = 0#64 ↔ ∃ j : ℤ, val y = j / 4) ∧
    (∀ j : ℤ, val y = j / 4 → (a.1.toNat : ℤ) % 2 ^ 32 = 32 * j % 2 ^ 32) ∧
    ((∀ j : ℤ, 2 * val y ≠ j) →
      NearDD (ExecFloat.Binary.ofNatBits wTauE) (tauKerM T.ws m a.1 a.2.1 a.2.2.1 a.2.2.2).1
        (tauKerM T.ws m a.1 a.2.1 a.2.2.1 a.2.2.2).2 (Real.tan (Real.pi * val y)) (144 / 2 ^ 69) (107 / 2 ^ 69) ∧
      Fin64 (tauKerLowM T.ws m a.1 a.2.1 a.2.2.1) ∧
      |val (tauKerLowM T.ws m a.1 a.2.1 a.2.2.1) - Real.tan (Real.pi * val y)| ≤
        1 / 2 ^ 42 * |Real.tan (Real.pi * val y)| ∧
      1 / 2 ^ 70 ≤ |Real.tan (Real.pi * val y)| ∧ |Real.tan (Real.pi * val y)| ≤ 2 ^ 70) := by
  obtain ⟨K, r, hK, ex, hr, f0, h0, er, frh, frl, hrh0, hrd, hred⟩ := tauArg_spec m hy hlo hhi
  rw [← ha] at hK f0 h0 er frh frl hrh0 hrd hred
  refine ⟨?_, ?_, fun j hj => ?_, fun hn => ?_⟩
  · rw [pi_exW f0, h0, pi_and63 hK]
    refine ⟨fun ⟨hr0, hm⟩ => ⟨K / 64, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
    · have e : K = K / 64 * 64 := by omega
      rw [ex, hr0, add_zero]
      conv_lhs => rw [e]
      push_cast; ring
    · have := pi_grid ex hr (j := 64 * j) (by rw [hj]; push_cast; ring)
      exact ⟨this.1, by omega⟩
  · rw [pi_exW f0, h0, pnf_and31 hK]
    refine ⟨fun ⟨hr0, hm⟩ => ⟨K / 32, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
    · have e : K = K / 32 * 32 := by omega
      rw [ex, hr0, add_zero]
      conv_lhs => rw [e]
      push_cast; ring
    · have := pi_grid ex hr (j := 32 * j) (by rw [hj]; push_cast; ring)
      exact ⟨this.1, by omega⟩
  · rw [hK, (pi_grid ex hr (j := 32 * j) (by rw [hj]; push_cast; ring)).2]
  have s1 := pi_sin_low (onGrid_val hy)
    (pi_nz hlo (fun h => hn 0 (by rw [h, mul_zero, Int.cast_zero])))
    (fun n h => hn (2 * n) (by rw [h]; push_cast; ring))
  have c1 := pi_cos_low (onGrid_val hy)
    (fun n h => hn (2 * n + 1) (by rw [h]; push_cast; ring))
  have eX : Real.pi * val y = K * Real.pi / 128 + r * Real.pi := by rw [ex]; ring
  have hi : (a.1.toNat : ℤ) % 256 = K % 256 := by omega
  obtain ⟨⟨k1, k2, k3, k4⟩, k5, k6⟩ := tauKerM_spec hok hcr hw m hi hr f0 frh frl er hrh0 hrd hred
    (by rw [← eX]; exact s1) (by rw [← eX]; exact c1)
  rw [← eX] at k3 k4 k6
  have c0 : 0 < |Real.cos (Real.pi * val y)| := lt_of_lt_of_le (by norm_num) c1
  have sb := Real.abs_sin_le_one (Real.pi * val y)
  have cb := Real.abs_cos_le_one (Real.pi * val y)
  have et : |Real.tan (Real.pi * val y)| =
      |Real.sin (Real.pi * val y)| / |Real.cos (Real.pi * val y)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div]
  have y1 : 1 / 2 ^ 70 ≤ |Real.tan (Real.pi * val y)| := by
    rw [et, le_div_iff₀ c0]; linarith only [s1, cb]
  have y2 : |Real.tan (Real.pi * val y)| ≤ 2 ^ 70 := by
    rw [et, div_le_iff₀ c0]; linarith only [c1, sb]
  refine ⟨⟨k1, k2, tau_wE.1, tau_wE.2, by norm_num, by norm_num, by norm_num, k3,
    k4.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), pnf_pow70.trans y1, y2.trans ?_⟩,
    k5, k6, y1, y2⟩
  rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The faithful programs -/

/-- A kernel within `2^p` ulp in the shell. -/
private theorem tauShell_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p : ℤ} (hp : 0 ≤ p)
    {G : Mode → BitVec 32 → Binary64 → Binary64 → Binary64 → Binary64}
    (near : ∀ {y : Binary64}, Fin64 y → (val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|) → |val y| < 2 ^ 27 →
      (piExW (tauArg m y).2.1 (tauArg m y).1 63#32 0#32 = 0#64 ↔ ∃ j : ℤ, val y = j / 2) ∧
      (∀ j : ℤ, val y = j / 4 → ((tauArg m y).1.toNat : ℤ) % 2 ^ 32 = 32 * j % 2 ^ 32) ∧
      ((∀ j : ℤ, 2 * val y ≠ j) → Acc64 (some p)
        (G m (tauArg m y).1 (tauArg m y).2.1 (tauArg m y).2.2.1 (tauArg m y).2.2.2) (Real.tan (Real.pi * val y))))
    {x : Binary64} (hx : Fin64 x) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (tauShell G m x) (Real.tan (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tauShell G m x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tauShell G m x) =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  unfold tauShell
  by_cases huge : ¬alt64Cond wPiNfAll x
  · rw [ite_eq_left huge]
    obtain ⟨j, hj⟩ := pnf_even hx huge
    refine ⟨fun h => absurd (show 2 * val x = ((4 * j : ℤ) : ℝ) by rw [hj]; push_cast; ring) (h _),
      fun n hn => ?_, fun n hn => absurd hn (pnf_not_half hj n)⟩
    have en : n = 2 * j := by
      have : (n : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; exact hn.symm.trans hj
      exact_mod_cast this
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW, en, Int.natAbs_mul]
    unfold zeroOf64
    have := toNatBits_lt64 x
    rw [show Int.natAbs 2 = 2 from rfl]
    omega
  rw [ite_eq_right huge]
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have hs := (piTiny_cond hx).1 h
    refine ⟨fun hni => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · exact pnf_acc hp (piNfSmall_spec Real.tan_neg tiny_tan118 hm hx
        (fun h0 => hni 0 (by simp [h0])) hs)
    · obtain ⟨n0, x0⟩ := pi_int_zero hs hn
      rw [piNfSmall_zero hx x0 m, n0]
      unfold zeroOf64
      have := toNatBits_lt64 x
      rw [Int.natAbs_zero, add_zero, Nat.mod_eq_of_lt (show _ < 2 by omega)]
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
  rw [ite_eq_right h]
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx (pnf_not_tiny hx h)
  set y := piArg m x with hyd
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + (2 * j : ℤ) * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi]
  obtain ⟨ex, hk, val_⟩ := near fy hylo hy27
  by_cases hex : piExW (tauArg m y).2.1 (tauArg m y).1 63#32 0#32 = 0#64
  · rw [ite_eq_left hex]
    obtain ⟨n, hn⟩ := ex.1 hex
    have e3 := hk (2 * n) (by rw [hn]; push_cast; ring)
    rw [show 32 * (2 * n) = 64 * n by ring] at e3
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _)]
    have hxn : val x = ((n + 4 * j : ℤ) : ℝ) / 2 := by rw [hj, hn]; push_cast; ring
    obtain ⟨t0, t1⟩ := pi_tanW (x := x) e3
    refine ⟨fun hni => absurd ?_ (hni (n + 4 * j)), fun N hN => ?_, fun N hN => ?_⟩
    · rw [hxn]; ring
    · have : ((n + 4 * j : ℤ) : ℝ) = (2 * N : ℤ) := by push_cast at hxn ⊢; linarith only [hxn, hN]
      have : n + 4 * j = 2 * N := by exact_mod_cast this
      rw [t0 (N - 2 * j) (by omega)]
      congr 1
      omega
    · have : ((n + 4 * j : ℤ) : ℝ) = (2 * N + 1 : ℤ) := by
        push_cast at hxn ⊢; linarith only [hxn, hN]
      have : n + 4 * j = 2 * N + 1 := by exact_mod_cast this
      rw [t1 (N - 2 * j) (by omega)]
      congr 2
      omega
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, 2 * val y ≠ n := fun n hn => hex (ex.2 ⟨n, by linarith only [hn]⟩)
    have hxh : ∀ N : ℤ, 2 * val x = N → False := fun N hN =>
      hni (N - 4 * j) (by push_cast; linarith only [hj, hN])
    refine ⟨fun _ => ?_, fun N hN => (hxh (2 * N) (by rw [hN]; push_cast; ring)).elim,
      fun N hN => (hxh (2 * N + 1) (by rw [hN]; push_cast; ring)).elim⟩
    rw [es]
    exact val_ hni

/-- A program of `tanpi` within `2^p` ulp run outside round-to-nearest as one of the shell. -/
private theorem tau_alt64 {f g : Fn1D} {p : ℤ} (hf : TanPiSpec64 f.run (some p)) {F : Mode → Binary64 → Binary64}
    {m : Mode} (hm : m.InC) (hg : ∀ x, g.runM m x = F m x)
    (hF : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x →
      ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (F m x) (Real.tan (Real.pi * val x))) ∧
      (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (F m x) =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
      (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (F m x) =
        0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63)) :
    TanPiSpec64 (f.runAlt64 g wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have key := pnf_key (f := f) (g := g) (F := F) hm hg
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact (hF hd hx).1 hn
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (hF hd hx).2.1 n hn
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h3 x hx n hn
    · exact (hF hd hx).2.2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h4 x hx
    · exact absurd (anInf_cond hc) hx

/-- **A program of `tanpi` within `2^p` ulp**, `p ≥ 0`, run outside round-to-nearest as `tanpiTauFn`. -/
theorem tanpiTau_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) (name : String) (m : Mode) (hm : m.InC) :
    TanPiSpec64 (f.runAlt64 (tanpiTauFn T.ws name) wAnInf m) (some p) := by
  refine tau_alt64 hf hm (tanpiTauFn_runM T.ws name m) fun hd {x} hx => tauShell_spec hd hp (fun {y} hy h1 h2 => ?_) hx
  obtain ⟨a, -, b, c⟩ := tau_near hok hcr hw m hy h1 h2 rfl
  refine ⟨a, b, fun hn => ?_⟩
  obtain ⟨H, -, -, y1, y2⟩ := c hn
  exact pnf_acc hp (pi_fix hd H.fh H.fl (H.hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) H.hl y1 y2)

/-- **A program of `tanpi` within `2^p` ulp**, `p ≥ 19`, run outside round-to-nearest as `tanpiTauLowFn`. -/
theorem tanpiTauLow_alt64_spec {f : Fn1D} {p : ℤ} (hp : 19 ≤ p) (hf : TanPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) (name : String) (m : Mode) (hm : m.InC) :
    TanPiSpec64 (f.runAlt64 (tanpiTauLowFn T.ws name) wAnInf m) (some p) := by
  refine tau_alt64 hf hm (tanpiTauLowFn_runM T.ws name m) fun hd {x} hx =>
    tauShell_spec hd (by omega) (fun {y} hy h1 h2 => ?_) hx
  obtain ⟨a, -, b, c⟩ := tau_near hok hcr hw m hy h1 h2 rfl
  refine ⟨a, b, fun hn => ?_⟩
  obtain ⟨-, k5, k6, -, -⟩ := c hn
  refine ⟨k5, k6.trans ?_⟩
  have g := ulp_ge (Real.tan (Real.pi * val y))
  have p19 : (2 : ℝ) ^ (19 : ℤ) ≤ 2 ^ p := zpow_le_zpow_right₀ (by norm_num) hp
  have u0 : 0 ≤ ulp (Real.tan (Real.pi * val y)) := (mul_nonneg (by positivity) (abs_nonneg _)).trans g
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p19 u0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-! ## The rounded program -/

private theorem tau_maxR : (2 : ℝ) ^ 71 ≤ maxR := by
  rw [maxR, posMax_eq, show (2 : ℝ) ^ 71 = 2 ^ (71 : ℤ) by norm_cast]
  have h1 : (2 : ℝ) ^ (71 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 := two_zpow_pos (971 : ℤ)
  linarith only [h1, h2]

/-- **From a strict truncation to a rounding** in a directed mode: `z + z·2^-200` rounds as the value does. -/
private theorem trunc_nudge {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {z : Binary64} {v : ℝ}
    (h : TruncOK z v) (hlo : 1 / 2 ^ 70 ≤ |v|) (hhi : |v| ≤ 2 ^ 70) (zlo : 1 / 2 ^ 71 ≤ |val z|) :
    IsRound m v (ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wTauNudge) z m) := by
  obtain ⟨fz, hzv, hlt, hab, nf⟩ := h
  have c := of_decodes (w := wTauNudge) (q := 1 / 2 ^ 200) (by decide +kernel)
  push_cast at c
  have zhi : |val z| ≤ 2 ^ 70 := hlt.le.trans hhi
  have big : (2 : ℝ) ^ 71 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 71 = 2 ^ (71 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ew : val z * (1 / 2 ^ 200) + val z = val z * (1 + 1 / 2 ^ 200) := by ring
  have hwa : |val z * (1 + 1 / 2 ^ 200)| = |val z| * (1 + 1 / 2 ^ 200) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 200)]
  obtain ⟨f, e⟩ := fmaM_val m fz c.1 fz (by rw [c.2, ew, hwa]; linarith only [zhi, big])
  rw [c.2, ew] at e
  have z0 : val z ≠ 0 := by rintro h0; rw [h0, zero_mul] at hzv; exact lt_irrefl _ hzv
  refine isRound_mid f (e.trans ?_) (le_trans ?_ hlo) (hhi.trans ?_)
  · refine roundAtM_gap hm fun g gg h1 h2 => ?_
    -- a grid point beyond `z` is beyond `z·(1 + 2^-200)` and beyond `v`
    have step : |val z| < |g| → |val z| * (1 + 1 / 2 ^ 200) < |g| := by
      intro hg
      have p : (2 : ℝ) ^ (-71 : ℤ) = 1 / 2 ^ 71 := by norm_num
      obtain ⟨a, ha⟩ := exists_int_of_le (onGrid_val fz) (-71) (by rw [p]; exact zlo)
      obtain ⟨b, hb⟩ := exists_int_of_le gg (-71) (by rw [p]; exact zlo.trans hg.le)
      rw [show (2 : ℝ) ^ ((-71 : ℤ) - 52) = 1 / 2 ^ 123 by norm_num] at ha hb
      rw [ha, hb, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 123)] at hg
      have hi : |(a : ℝ)| < |(b : ℝ)| := lt_of_mul_lt_mul_right hg (by positivity)
      have hi' : |a| + 1 ≤ |b| := by have : |a| < |b| := by exact_mod_cast hi
                                     omega
      have hi2 : |(a : ℝ)| + 1 ≤ |(b : ℝ)| := by exact_mod_cast hi'
      have e1 : |val z| = |(a : ℝ)| * (1 / 2 ^ 123) := by
        rw [ha, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 123)]
      have e2 : |g| = |(b : ℝ)| * (1 / 2 ^ 123) := by
        rw [hb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 123)]
      rw [mul_add, mul_one]
      linarith only [e1, e2, hi2, zhi]
    obtain ⟨M, q, hM, hMb, hq⟩ := gg
    have fin : |val z| < |g| → |v| < |g| := by
      intro hg
      by_cases big2 : |g| ≤ 2 ^ 71
      · obtain ⟨w, fw, vw⟩ := exists_of_grid ⟨M, q, hM, hMb, hq⟩ (big2.trans tau_maxR)
        rw [← vw] at hg ⊢
        exact hab w fw hg
      · linarith only [big2, hhi]
    have hw1 : |val z| < |val z * (1 + 1 / 2 ^ 200)| := by
      rw [hwa, mul_add, mul_one]
      have := abs_pos.2 z0
      linarith only [this]
    rcases lt_or_gt_of_ne z0 with hn | hp
    · have vn : v < 0 := by
        by_contra hc
        exact absurd hzv (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hn.le (not_lt.1 hc)))
      have wn : val z * (1 + 1 / 2 ^ 200) < 0 := mul_neg_of_neg_of_pos hn (by positivity)
      rw [abs_of_neg hn] at hw1 hlt step fin
      rw [abs_of_neg wn] at hw1
      rw [abs_of_neg vn] at hlt fin
      have gz : g < val z := h2.trans_lt (max_lt (by linarith only [hw1]) (by linarith only [hlt]))
      have gn : g < 0 := gz.trans hn
      rw [abs_of_neg gn] at step fin
      have s1 := step (by linarith only [gz])
      have s2 := fin (by linarith only [gz])
      rcases min_le_iff.1 h1 with h | h
      · linarith only [h, s1]
      · linarith only [h, s2]
    · have vp : 0 < v := by
        by_contra hc
        exact absurd hzv (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 hc)))
      have wp : 0 < val z * (1 + 1 / 2 ^ 200) := by positivity
      rw [abs_of_pos hp] at hw1 hlt step fin
      rw [abs_of_pos wp] at hw1
      rw [abs_of_pos vp] at hlt fin
      have gz : val z < g := (lt_min hw1 hlt).trans_le h1
      have gp : 0 < g := hp.trans gz
      rw [abs_of_pos gp] at step fin
      have s1 := step gz
      have s2 := fin gz
      rcases le_max_iff.1 h2 with h | h
      · linarith only [h, s1]
      · linarith only [h, s2]
  · exact pnf_pow70
  · rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The rounding test and the accurate path** (axiom `Mathri.TMD.tanpi_in_tmd`). -/
private theorem tauOut_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x h l : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|)
    (H : NearDD (ExecFloat.Binary.ofNatBits wTauE) h l (Real.tan (Real.pi * val x)) (144 / 2 ^ 69) (107 / 2 ^ 69))
    (y1 : 1 / 2 ^ 70 ≤ |Real.tan (Real.pi * val x)|) (y2 : |Real.tan (Real.pi * val x)| ≤ 2 ^ 70) :
    IsRound m (Real.tan (Real.pi * val x)) (tauOut m x h l) := by
  unfold tauOut
  split_ifs with hc
  · obtain ⟨f, w, -⟩ := H.passed hc
    exact isRound_mid f w H.h1 H.h2
  obtain ⟨fu, hu⟩ := H.ub_near
  have t : TruncOK _ (Real.tan (Real.pi * val x)) := pnf_slow_eval .tan x _ hx hlo hhi hne fu hu
  refine trunc_nudge hm t y1 y2 ?_
  -- a truncation is at least half the value: `2^-71` is a binary64
  by_contra hc2
  rw [not_le] at hc2
  have g71 : OnGrid ((1 : ℝ) / 2 ^ 71) := by
    have := onGrid_of_int 1 (-71) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-71 : ℤ) = 1 / 2 ^ 71 by norm_num] at this
  obtain ⟨w, fw, vw⟩ := exists_of_grid g71 (by
    rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) tau_maxR)
  have aw : |val w| = 1 / 2 ^ 71 := by rw [vw, abs_of_pos (by positivity)]
  have := t.2.2.2.1 w fw (by rw [aw]; exact hc2)
  rw [aw] at this
  linarith only [this, y1]

/-- The two products around `F(πx)` on a tiny `x`. -/
private theorem tauEnd_spec {m : Mode} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 901 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 60) :
    tauEnd m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (Real.pi * val x)) (tauEnd m x) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have ax := abs_nonneg (val x)
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hlo)
  have ya : |Real.pi * val x| = Real.pi * |val x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have yhi : Real.pi * |val x| ≤ 4 * |val x| := mul_le_mul_of_nonneg_right hpi4 ax
  have ylo : 3 * |val x| ≤ Real.pi * |val x| := mul_le_mul_of_nonneg_right hpi3.le ax
  have Fy := pnf_tiny_fn Real.tan_neg pnf_tan_near (mul_ne_zero Real.pi_pos.ne' x0)
    (by rw [ya]; linarith only [yhi, hhi])
  rw [ya] at Fy
  have cH := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  have cL := of_decodes (w := wTauLo) (q := (4967757600021511 - 256) / 2 ^ 105) (by decide +kernel)
  have cU := of_decodes (w := wTauHi) (q := (4967757600021511 + 256) / 2 ^ 105) (by decide +kernel)
  push_cast at cH cL cU
  have split := abs_le.1 pi_split
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 120 * |val x| := by
    have : 2 * η ≤ 1 / 2 ^ 120 * (1 / 2 ^ 901) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  have uu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- one product
  have prod : ∀ {w : ℕ} {L : ℝ}, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
      val (ExecFloat.Binary.ofNatBits w : Binary64) = L → |L| ≤ 1 / 2 ^ 52 →
      ∃ t : ℝ, |t - val x * L| ≤ 1 / 2 ^ 103 * |val x| ∧ Fin64 (tauProd m w x) ∧
        val (tauProd m w x) = Model.roundAt fmt (val x * (884279719003555 / 2 ^ 48) + t) m := by
    intro w L fw vw hL
    have b1 : |val x * L| ≤ |val x| * (1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL ax
    obtain ⟨f1, v1⟩ := mulM_spec m hx fw (by rw [vw]; linarith only [b1, hhi, big])
    rw [vw] at v1
    have e1 := roundAtM_err m (val x * L)
    rw [← v1, uu] at e1
    have b2 : |val x * (884279719003555 / 2 ^ 48)| ≤ |val x| * 4 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by positivity)]; norm_num) ax
    have b3 := abs_le_of_sub e1
    obtain ⟨f2, v2⟩ := fmaM_val m hx cH.1 f1 (by
      rw [cH.2]
      refine (abs_add_le _ _).trans ?_
      linarith only [b1, b2, b3, hη, hhi, big, ax])
    rw [cH.2] at v2
    exact ⟨_, by linarith only [e1, b1, hη, ax], f2, v2⟩
  obtain ⟨t1, e1, f1, v1⟩ := prod cL.1 cL.2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨t2, e2, -, v2⟩ := prod cU.1 cU.2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  unfold tauEnd
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  have hv : val (tauProd m wTauLo x) = val (tauProd m wTauHi x) := by
    have e := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at e
    have e' : tauProd m wTauLo x = tauProd m wTauHi x := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (tauProd m wTauLo x), e, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e']
  set v := Real.tan (Real.pi * val x) with hvd
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have Fy' := abs_le.1 Fy
  have rv : val (tauProd m wTauLo x) = Model.roundAt fmt v m := by
    rcases lt_or_gt_of_ne x0 with hn | hp
    · rw [abs_of_neg hn] at e1' e2' Fy' yhi
      have q1 := mul_le_mul_of_nonneg_left split.1 (neg_nonneg.2 hn.le)
      have q2 := mul_le_mul_of_nonneg_left split.2 (neg_nonneg.2 hn.le)
      rw [v1]
      rw [v1, v2] at hv
      rw [hv]
      exact (roundAtM_squeeze m (by linarith only [e2'.1, e2'.2, Fy'.1, Fy'.2, yhi, q1, q2, hn])
        (by linarith only [e1'.1, e1'.2, Fy'.1, Fy'.2, yhi, q1, q2, hn]) hv.symm).symm
    · rw [abs_of_pos hp] at e1' e2' Fy' yhi
      have q1 := mul_le_mul_of_nonneg_left split.1 hp.le
      have q2 := mul_le_mul_of_nonneg_left split.2 hp.le
      rw [v1]
      rw [v1, v2] at hv
      exact (roundAtM_squeeze m (by linarith only [e1'.1, e1'.2, Fy'.1, Fy'.2, yhi, q1, q2, hp])
        (by linarith only [e2'.1, e2'.2, Fy'.1, Fy'.2, yhi, q1, q2, hp]) hv).symm
  have F1 := abs_sub_abs_le_abs_sub (Real.pi * val x) v
  rw [abs_sub_comm, ya] at F1
  have F2 := abs_le_of_sub Fy
  rw [ya] at F2
  refine isRound_mid f1 rv ?_ ?_
  · have : (2 : ℝ) ^ (-900 : ℤ) = 2 * (1 / 2 ^ 901) := by
      rw [zpow_neg, show (900 : ℤ) = ((900 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ]
      field_simp
    rw [this]
    linarith only [F1, Fy, hlo, ylo, yhi, ax]
  · exact le_trans (by linarith only [F2, yhi, hhi, ax] : |v| ≤ 1) (one_le_zpow₀ (by norm_num) (by norm_num))

private theorem tauEnd_zero (m : Mode) : tauEnd m (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    tauEnd m (ExecFloat.Binary.ofNatBits (2 ^ 63)) = ExecFloat.Binary.ofNatBits (2 ^ 63) := by
  cases m <;> constructor <;> decide +kernel

/-- **`tanpi` with FMA**, rounded in the mode, the signed zero at the integers, or NaN, from `2^-1022`. -/
theorem tanpiTauCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hl : ¬ alt64Cond wPiNfLo x) :
    tanpiTauCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (Real.pi * val x)) (tanpiTauCR T.ws m x) ∨
      tanpiSpecial x = some (tanpiTauCR T.ws m x) := by
  unfold tanpiTauCR
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_right (fun c => c.1 h)]
    have hs := (piTiny_cond hx).1 h
    refine Or.imp_right Or.inl ?_
    by_cases h2 : alt64Cond wTauScaled x
    · rw [ite_eq_left h2]
      exact tau_tinyR tau_wE.1 tau_wE.2 (by norm_num) (by norm_num) Real.tan_neg pnf_tan_near hx (pnf_lo hx hl) hs
    · rw [ite_eq_right h2]
      have e : tauEndArg x = x := by
        unfold tauEndArg
        rw [ite_eq_left h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
      rw [e]
      refine tauEnd_spec hx ?_ hs
      have := (pi_lt_word hx (b := wTauScaled) (T := 122) (by norm_num) (by norm_num) rfl).2 h2
      rwa [show ((122 : ℕ) : ℤ) - 1023 = -((901 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at this
  by_cases huge : ¬alt64Cond wPiNfAll x
  · have h2 : ¬alt64Cond wTauScaled x := fun c =>
      h (lt_trans c (show wTauScaled.toNat < wAnPiTiny.toNat by decide +kernel))
    rw [ite_eq_right (fun c => huge c.2), ite_eq_right h2]
    right; right
    obtain ⟨j, hj⟩ := pnf_even hx huge
    have vk : val x = ((2 * j : ℤ) : ℝ) := by rw [hj]; push_cast; ring
    rw [tanpiSpecial_int hx vk]
    have hwl := toNatBits_lt64 x
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
        ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
      have := pnf_zeroW x
      rw [this]; unfold zeroOf64; rfl
    unfold tauEndArg
    rw [ite_eq_right h, e1, Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl]
    obtain ⟨z0, z1⟩ := tauEnd_zero m
    rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with c | c
    · rw [c, show (0 + 2 * j.natAbs) % 2 = 0 by omega, Nat.zero_mul, z0]
    · rw [c, show (1 + 2 * j.natAbs) % 2 = 1 by omega, Nat.one_mul, z1]
  rw [not_not] at huge
  rw [ite_eq_left ⟨h, huge⟩]
  have hlo := pnf_not_tiny hx h
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx hlo
  set y := piArg m x with hyd
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + (2 * j : ℤ) * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi]
  obtain ⟨-, ex, hk, val_⟩ := tau_near hok hcr hw m fy hylo hy27 rfl
  by_cases hex : piExW (tauArg m y).2.1 (tauArg m y).1 31#32 0#32 = 0#64
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_tanW (x := x) (hk i hi)
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨e1, e3⟩ := w0 n hn
      have e2 : piNfTanCW x (tauArg m y).1 =
          if piTanW x (tauArg m y).1 &&& 0x7fffffffffffffff#64 = 0#64
          then piTanW x (tauArg m y).1 else wPiNfNaN := by
        unfold piNfTanCW
        exact ite_eq_left ((pnf_bit5 _).2 (by have := hk i hi; omega))
      rw [e2]
      split_ifs with h0
      swap
      · exact .inl rfl
      right; right
      have hxn : val y = (n : ℝ) / 2 := by rw [hi, hn]; push_cast; ring
      -- a zero word, so `n` is even: an integer
      rcases Int.even_or_odd' n with ⟨a, ha | ha⟩
      swap
      · exfalso
        have t := (pi_tanW (x := x) e3).2 a ha
        have z := congrArg BitVec.toNat h0
        rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, t] at z
        simp at z
      have vk : val x = ((a + 2 * j : ℤ) : ℝ) := by rw [hj, hxn, ha]; push_cast; ring
      -- The removed multiple of two leaves the sign of this zero unchanged.
      rw [tanpiSpecial_int hx vk, (pi_tanW (x := x) e3).1 a ha]
      have parity (w : ℕ) : (w + (a + 2 * j).natAbs) % 2 = (w + a.natAbs) % 2 := by omega
      rw [parity]
    · obtain ⟨a, b⟩ := w1 (by omega)
      have e : piNfTanCW x (tauArg m y).1 = piNfTanW x (tauArg m y).1 := by
        have h5 : (tauArg m y).1 &&& 32#32 ≠ 0#32 := fun h0 => by
          have := (pnf_bit5 _).1 h0; have := hk i hi; omega
        unfold piNfTanCW piNfTanW
        rw [ite_eq_right h5, ite_eq_right h5]
      right; left
      rw [e, es, hi, pnf_tan_quarter i (by omega)]
      exact pnf_oneR a b
  · rw [ite_eq_right hex]
    have hni4 : ∀ n : ℤ, 4 * val x ≠ n := fun n hn =>
      hex (ex.2 ⟨n - 8 * j, by push_cast; linarith only [hn, hj]⟩)
    obtain ⟨H, -, -, y1, y2⟩ := val_ fun n hn => hni4 (2 * n + 8 * j) (by push_cast; linarith only [hn, hj])
    rw [← es] at H y1 y2
    refine .inr (.inl (tauOut_spec hm hx hlo ?_ ?_ H y1 y2))
    · by_contra hc
      rw [not_lt] at hc
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 52
        (by rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; exact hc)
      exact hni4 (4 * n) (by rw [hn]; push_cast; norm_num)
    · rintro ⟨n, hn⟩
      rcases abs_choice (val x) with c | c <;> rw [c] at hn
      · exact hni4 n hn
      · exact hni4 (-n) (by push_cast; linarith only [hn])

end Mathri.Pi
