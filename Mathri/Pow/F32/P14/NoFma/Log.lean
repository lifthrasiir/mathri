/-
The `log2` kernel of the FMA-free binary32 powers within `2^14` ulp (`Mathri.Pow.F32.P14.NoFma`):
the fast path of `log2f_pN` (`Mathri.Log2.lp32Fast`) without FMA,

    x = 2^k·z,  f = z - 1 exact,  y = RN(RN(f·H) + k),  H = P(f) by `hornerM`,

with `k` exact (base 2: `C = 1`). With `Ph = RN(f·H)/f`, the result is `RN(f·Ph + k)`, the form of
`Mathri.Log2.lp32_zero_real` and `Mathri.Log2.lp32_k_real`: `Ph` is within `2^-21` of `P(f)` when
the rounding error of `hornerM` and that of `f·H` stay within `7u`, which an instance checks with
`interval` (`Mathri.Pow.F32.P14.NoFma.LogCert`). The result is then relatively within
`1.07·(φ + 2^-21) + 2^-20 ≤ 2^N·2^-24` of `log2 x`, the bound of the FMA kernel in `ulp` units,
here without the conversion (`lgM_rel`).
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Pow.F32.NoFma.Horner
public import Mathri.Log2.F32.PnKernel
import Mathri.Log2.F32.PnCore
import Mathri.Log2.F32.PnErr
import Mathri.Log2.F32.P1.Red
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The fast path of `log2f_pN` without FMA, on a positive normal `x`: `f·P(f) + k` with a product
and a sum per step of Horner's rule (`hornerM`), on the coefficient words `P.cs` (`P.wCH` is unused:
the base is `2`). -/
def lgM (P : Log2.LP32Words) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let kk := (ix + Log2.wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := cvtF (kk.setWidth 64) - Log2.d32 Log2.w128f
  let f := z - Log2.d32 Log2.wOne32
  f * hornerM f (Log2.d32 (P.cs.headD 0)) (P.cs.tail.map Log2.d32) + kf

/-- The kernel, on `x` on top of the context. -/
def lgMIR (P : Log2.LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- ix: [x]
  .note (.rem "log2(x) for a positive normal x, in binary32 without FMA: x = 2^k*z, f = z - 1,") <|
  .note (.rem "log2(x) = f*P(f) + k.") <|
  .let_ "ix" (.bits (v# 0))
  -- kk: [ix, x]
  (.let_ "kk" (.shr (.iadd (v# 0) (.word Log2.wAdd32)) 23)
  -- z: [kk, ix, x]
  (.let_ "z" (.ofBits (.iadd (.isub (v# 1) (.shl (v# 0) 23)) (.word 0x40000000#32)))
  -- kf: [z, kk, ix, x]
  (.note (.rem "kf = k as a float; f is exact.") <|
  .let_ "kf" (.sub (.cvt (.zext (v# 1))) (.f32 Log2.w128f))
  -- f: [kf, z, kk, ix, x]
  (.let_ "f" (.sub (v# 1) (.f32 Log2.wOne32))
  -- [f, kf, z, kk, ix, x]
  (.note (.rem "P by Horner's rule, a product and a sum per step.") <|
  .add (.mul (v# 0) (hornerMKIR P.cs.tail (.f32 (P.cs.headD 0)))) (v# 1))))))

theorem lgM_ok (P : Log2.LP32Words) : PzOK (fun {Δ} => lgMIR P (Γ := Δ)) (lgM P) := by
  intro Δ a ρ
  simp only [lgMIR, Exp.evalP, Env.get, hornerMKIR_eval]
  rfl

/-- `hornerR` is `hornR` on the whole list. -/
theorem hornerR_hornR (S : ℝ) : ∀ (c : ℝ) (ds : List ℝ), hornerR S c ds = Log2.hornR (c :: ds) S
  | c, [] => by simp [hornerR, Log2.hornR]
  | c, d :: ds => by
    rw [hornerR, hornerR_hornR S d ds]
    simp only [Log2.hornR]
    ring

/-- The words of `lp32Dec`: finite, of the values `qs`, each at most `3/2`. -/
private theorem dec_list : ∀ (ws : List Nat) (qs : List ℚ), Log2.lp32Dec ws qs = true →
    (∀ d ∈ ws.map Log2.d32, Fin32 d) ∧
      (ws.map Log2.d32).map val = qs.map (fun q : ℚ => (q : ℝ)) ∧ ∀ q ∈ qs, |(q : ℝ)| ≤ 3 / 2
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [Log2.lp32Dec] at h
  | _ :: _, [], h => by simp [Log2.lp32Dec] at h
  | w :: ws, q :: qs, h => by
    simp only [Log2.lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hq⟩, hr⟩ := h
    obtain ⟨f1, v1⟩ := F32.of_decodes hw
    obtain ⟨a, b, c⟩ := dec_list ws qs hr
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.forall_mem_cons]
      exact ⟨f1, a⟩
    · simp only [List.map_cons]
      rw [v1, b]
    · simp only [List.forall_mem_cons]
      refine ⟨?_, c⟩
      have : ((|q| : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      push_cast at this
      exact this

/-- `Ph = p/f` within `2^-21` of `P`, for `H` within `E` of `P` and `p = RN(f·H)`. -/
private theorem ph_real {f H P E p U : ℝ} (hf : 1 / 2 ^ 24 ≤ |f|) (hE : |H - P| ≤ E)
    (hp : |p - f * H| ≤ U * |f * H| + 1 / 2 ^ 150) (hU : U = 1 / 2 ^ 24)
    (hc : E * (1 + U) + U * |P| ≤ 7 / 2 ^ 24) :
    |p / f - P| ≤ 1 / 2 ^ 21 := by
  subst hU
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) hf
  have hfne : f ≠ 0 := abs_pos.1 hf0
  have e1 : p / f - P = (p - f * H) / f + (H - P) := by field_simp; ring
  rw [e1]
  have h1 := abs_add_le ((p - f * H) / f) (H - P)
  have h2 : |(p - f * H) / f| ≤ 1 / 2 ^ 24 * |H| + 1 / 2 ^ 126 := by
    rw [abs_div, div_le_iff₀ hf0]
    rw [abs_mul] at hp
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 126 * |f| := by
      have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 126)
      linarith only [this]
    linarith only [hp, this]
  have hH : |H| ≤ |P| + E := by
    have := abs_sub_abs_le_abs_sub H P; linarith only [this, hE]
  have h3 : 1 / 2 ^ 24 * |H| ≤ 1 / 2 ^ 24 * (|P| + E) :=
    mul_le_mul_of_nonneg_left hH (by norm_num)
  linarith only [h1, h2, h3, hE, hc]

set_option maxHeartbeats 1000000 in
/-- **The kernel** is relatively within `2^N·2^-24` of `log2 x`, for an instance of `log2f_pN` whose
steps without FMA stay within `7u` (`hH`). -/
theorem lgM_rel {P : Log2.LP32Words} {c0 : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : Log2.LP32Inst true P 1 (c0 :: cs) φ N)
    (hH : ∀ w ∈ Set.Icc (-(153 / 512) : ℝ) (103 / 256),
      hornerME w c0 (cs.map (fun q : ℚ => (q : ℝ))) * (1 + u) +
        u * |hornerR w c0 (cs.map (fun q : ℚ => (q : ℝ)))| ≤ 7 / 2 ^ 24) :
    PzLog (lgM P) (2 ^ N / 2 ^ 24) := by
  intro x h1 h2 hx1
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨w0, ws, hPcs⟩ : ∃ w0 ws, P.cs = w0 :: ws := by
    cases h : P.cs with
    | nil => exact absurd h hI.ne
    | cons w0 ws => exact ⟨w0, ws, rfl⟩
  have hd2 := hdec.2
  rw [hPcs] at hd2
  obtain ⟨hcf, hcv, hcb⟩ := dec_list _ _ hd2
  simp only [List.map_cons, List.forall_mem_cons] at hcf hcv hcb
  obtain ⟨f0, fws⟩ := hcf
  obtain ⟨v0, vws⟩ := List.cons.inj hcv
  -- the base
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL0 : 0 < Real.log 2 := by linarith only [hl2]
  -- the reduction
  obtain ⟨-, hxv⟩ := Log2.f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, -, hzw, hzx⟩ :=
    Log2.lq32_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  unfold lgM
  simp only [hPcs, List.headD_cons, List.tail_cons]
  rw [hzw]
  have hoff : Log2.wOff32 = 1060339712 := rfl
  obtain ⟨fZ, vZ⟩ := Log2.f32_word (a := zw) (by omega) (by omega)
  obtain ⟨hzlo, hzhi⟩ := Log2.lp32_zrange (zw := zw) (by omega) (by omega)
  set z := Log2.wordAbs32 zw with hzd
  rw [← vZ] at hzlo hzhi
  -- `k`
  obtain ⟨hkf, hkv0⟩ := Log2.lp32_kf hkk hq3
  set k : ℤ := (q : ℤ) - 128 with hkd
  set kf := cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + Log2.wAdd32) >>> 23).setWidth
    64) - Log2.d32 Log2.w128f
  have hkv : val kf = k := by rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  -- `f`
  obtain ⟨fF, vF, hF24⟩ := Log2.lp32_f fZ (by linarith only [hzlo]) (by linarith only [hzhi])
  set f := ExecFloat.Binary.ofNatBits zw - Log2.d32 Log2.wOne32
  have hfr : -(153 / 512) ≤ val f ∧ val f ≤ 103 / 256 :=
    ⟨by rw [vF]; linarith only [hzlo], by rw [vF]; linarith only [hzhi]⟩
  have hfb : |val f| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩
  -- `H = P(f)` by Horner's rule
  have hc2 : |(c0 : ℝ)| ≤ 2 := by linarith only [hcb.1]
  have hcs2 : ∀ d ∈ cs.map (fun q : ℚ => (q : ℝ)), |d| ≤ 2 := by
    intro d hd
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hd
    linarith only [hcb.2 q' hq']
  obtain ⟨hR4, hE1, hsafe⟩ := hornerM_le2 hfb (c0 : ℝ) _ hc2 hcs2
  obtain ⟨fH, eH⟩ := hornerM_spec f fF (Log2.d32 w0) (ws.map Log2.d32) f0 fws
    (by rw [v0, vws]; exact hsafe)
  rw [v0, vws] at eH
  set H := hornerM f (Log2.d32 w0) (ws.map Log2.d32)
  set Pv := hornerR (val f) (c0 : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) with hPvd
  set E := hornerME (val f) (c0 : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) with hEd
  have hHc := hH (val f) hfr
  rw [← hPvd, ← hEd] at hHc
  have hE0 : 0 ≤ E := hornerME_nonneg _ _ _
  have hHb : |val H| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val H) Pv; linarith only [this, eH, hR4, hE1]
  -- the approximation
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.phi0
  have hφb : (φ : ℝ) + 1 / 2 ^ 21 ≤ 1 / 10 ∧ (107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20 : ℝ) ≤
      2 ^ N / 2 ^ 24 := by
    have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20 : ℚ) : ℝ) ≤ ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hI.bound
    push_cast at hb
    have h20 : (2 : ℝ) ^ N ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hI.hN
    refine ⟨?_, hb⟩
    nlinarith only [hb, h20, hφ0]
  obtain ⟨hL1', hL2'⟩ := Log2.baseL_bounds true
  have happ := Log2.lp32Approx hL1' hL2' hφ0 (by linarith only [hφb.1])
    (cs := (c0 :: cs).map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  rw [List.map_cons, ← hornerR_hornR, ← hPvd, Log2.baseL_true] at happ
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set g := Real.log (1 + val f) / Real.log 2 with hgd
  -- `log2 x`
  have hz0 : (0 : ℝ) < z := by rw [← vZ]; linarith only [hzlo]
  have hY : Real.log (val x) / Real.log 2 = k + g := by
    rw [← hzx, hgd, vF, vZ, add_sub_cancel, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)),
      Real.log_zpow]
    field_simp
    ring
  set Y := Real.log (val x) / Real.log 2
  -- `p = RN(f·H)`
  have hfH : |val f * val H| ≤ 5 / 2 := by
    rw [abs_mul]; have := mul_le_mul hfb hHb (abs_nonneg _) (by norm_num); linarith only [this]
  have fp := mul_fin fF fH (hfH.trans (by norm_num))
  have ep := mul_err fp
  set p := f * H
  have hpb : |val p| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val p) (val f * val H)
    have hu1 : u ≤ 1 / 4 := by rw [u_eq]; norm_num
    have hu : u * |val f * val H| ≤ 1 / 4 * (5 / 2) :=
      mul_le_mul hu1 hfH (abs_nonneg _) (by norm_num)
    have hη : η ≤ 1 / 4 := by rw [η_eq]; norm_num
    have ep' := ep
    generalize u = U at ep' hu
    generalize η = Hη at ep' hη
    linarith only [this, ep', hu, hη, hfH]
  -- `y = RN(p + k)`
  have hX : |val p + val kf| ≤ 2 ^ (127 : ℤ) := by
    rw [hkv]
    have := abs_add_le (val p) (k : ℝ)
    have h5 : (132 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hpb, hkb, h5]
  have fy := add_fin fp hkf hX
  have ey : |val (p + kf) - (val p + val kf)| ≤ u * |val p + val kf| + η := by
    rw [add_val fy]; exact round_err _
  refine ⟨fy, ?_⟩
  rw [u_eq, η_eq] at ep ey
  norm_num at ep ey
  rw [hkv] at ey
  -- `Ph`, with `f·Ph = p`
  have hp0 : val f = 0 → val p = 0 := by
    intro h0; rw [mul_val fp, h0, zero_mul]; simp
  obtain ⟨Ph, hfPh, hPh⟩ : ∃ Ph : ℝ, val f * Ph = val p ∧ |Ph - Pv| ≤ 1 / 2 ^ 21 := by
    by_cases h0 : val f = 0
    · exact ⟨Pv, by rw [h0, zero_mul, hp0 h0], by simp⟩
    · refine ⟨val p / val f, by field_simp, ?_⟩
      have hz1 : val (ExecFloat.Binary.ofNatBits zw : Binary32) ≠ 1 := by
        intro h; apply h0; rw [vF, h, sub_self]
      have hf24 := hF24 hz1
      rw [← vF] at hf24
      have hHc' : E * (1 + 1 / 2 ^ 24) + 1 / 2 ^ 24 * |Pv| ≤ 7 / 2 ^ 24 := by
        rw [u_eq] at hHc; norm_num at hHc ⊢; exact hHc
      exact ph_real hf24 eH (by norm_num; exact ep) rfl hHc'
  rw [← hfPh] at ey
  have hρ0 : 0 ≤ ρ := by positivity
  have hfin : |val (p + kf) - Y| ≤ (107 / 100 * ρ + 1 / 2 ^ 20) * |Y| := by
    by_cases hk0 : k = 0
    · have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hYg : Y = g := by rw [hY, hk0', zero_add]
      rw [hk0', add_zero] at ey
      rw [hYg]
      have hz1 : val (ExecFloat.Binary.ofNatBits zw : Binary32) ≠ 1 := by
        intro h; apply hx1
        rw [← hzx, ← vZ, h]
        simp [hk0]
      have hf24 := hF24 hz1
      rw [← vF] at hf24
      have hlg := Log2.lp32_log_ge hfr.1 hfr.2
      have hg : 7 / 10 * |val f| ≤ |g| := by
        rw [hgd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left (by linarith only [hl2'] : Real.log 2 ≤ 1)
          (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
        linarith only [hlg, this]
      exact Log2.lp32_zero_real hf24 hg hPh happ hρ0 (by linarith only [hφb.1])
        (by have h := ey; norm_num [abs_mul] at h ⊢; exact h)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hlz := Log2.lp32_abs_log_le hzlo hzhi
      have hgl : |g| ≤ 5131 / 10000 * 1 := by
        rw [hgd, vF, add_sub_cancel, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
        linarith only [hlz, hl2]
      exact Log2.lp32_k_real (K := |(k : ℝ)|) (kl := k) (kc := k) hk1 (by norm_num) hgl hY rfl
        (abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩) hPh happ hρ0
        (by linarith only [hφb.1]) (by rw [sub_self, abs_zero]; positivity) (by norm_num; exact ey)
  have h3 : (107 / 100 * ρ + 1 / 2 ^ 20) * |Y| ≤ 2 ^ N / 2 ^ 24 * |Y| :=
    mul_le_mul_of_nonneg_right hφb.2 (abs_nonneg Y)
  exact hfin.trans h3

end Mathri.Pow
