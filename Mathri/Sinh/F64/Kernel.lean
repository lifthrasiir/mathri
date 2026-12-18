/-
The paths of the binary64 `cosh` (`Mathri.Sinh.chMidF`, `Mathri.Sinh.chBigF`) against
`c = 2^X/2 + 2^-X/2`, which is `cosh a` for `X = a/log 2`, from the promise of `exp`'s kernel
(`Mathri.Exp2.E64KerOK`): `th + fl` within `44·2^-69` of `2^(Y - ie)`.

* The middle path (`chMid_spec`, `0 ≤ X ≤ 38`): `q = 2^(ie - 1)` from the word, `P = th·q` exact
  (`chSide`); Fast2Sum on `P + N`, the larger first, is exact (`chErr_spec`); the rest rounds to
  within `c·2^-59` of `c` before the last addition (`chMid_real`), which is then faithful.
* The big path (`chBig_spec`, `37 ≤ X ≤ 1025 - 2^-44`): on `h = a/2` the kernel gives `th + fl`
  near `T = 2^(X/2 - ie)`; `hi + t` is within `2^-58` of `T²` (`chSq_real`), and `T² = 2^(X - 2·ie)`
  is `T' = c/2^(2·ie - 1)` up to `2^-74` relatively; `RN(hi + t)` is then within an ulp of `T'`, and
  the word adds `2·ie - 1` to the exponent exactly (`scale_word`), below `2^1024` (`chFinal`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.Fn
public import Mathri.Exp.F64.Kernel
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Scaling by `2^(ie - 1)` -/

set_option maxRecDepth 10000 in
theorem half64_spec : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
  have := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem zpow_sub_one_eq (k : ℤ) : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by
  rw [zpow_sub_one₀ (by norm_num)]; ring

set_option maxRecDepth 10000 in
/-- `q = 2^(ie - 1)` from the word `sb`. -/
theorem chScaleQ {sb : BitVec 64} {ie : ℤ} (hsb : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52))
    (h1 : -1000 ≤ ie) (h2 : ie ≤ 1000) :
    Fin64 (scaleF (d64 wHalf64) sb) ∧ val (scaleF (d64 wHalf64) sb) = 2 ^ (ie - 1) := by
  obtain ⟨fh, vh⟩ := half64_spec
  have e : val (d64 wHalf64) * 2 ^ ie = 2 ^ (ie - 1) := by rw [vh, zpow_sub_one_eq]; ring
  unfold scaleF
  rw [hsb]
  obtain ⟨f, v⟩ := scale_word fh ie
    (by rw [vh, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    (by rw [e]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  exact ⟨f, by rw [v, e]⟩

/-- `t·2^k` is exact for `t` in `[1/4, 4]` and `|k| ≤ 1000`. -/
theorem chMulExact {t q : Binary64} {k : ℤ} (ft : Fin64 t) (fq : Fin64 q) (hq : val q = 2 ^ k)
    (ht1 : 1 / 4 ≤ val t) (ht2 : val t ≤ 4) (hk1 : -1000 ≤ k) (hk2 : k ≤ 1000) :
    Fin64 (t * q) ∧ val (t * q) = val t * 2 ^ k := by
  have hK := two_zpow_pos k
  have hq4 : (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) := by norm_num
  have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t| := by
    rw [abs_of_pos (by linarith only [ht1])]
    exact le_trans (by rw [hq4]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ht1
  have hb2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t * 2 ^ k| := by
    rw [abs_of_pos (mul_pos (by linarith only [ht1]) hK)]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-2 + k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4 * 2 ^ k := by rw [zpow_add₀ (by norm_num), ← hq4]
      _ ≤ val t * 2 ^ k := mul_le_mul_of_nonneg_right ht1 hK.le
  have hf : Fin64 (t * q) := mul_fin ft fq (by
    rw [hq, abs_of_pos (mul_pos (by linarith only [ht1]) hK)]
    calc val t * 2 ^ k ≤ 2 ^ (2 : ℤ) * 2 ^ k :=
          mul_le_mul_of_nonneg_right (by norm_num; exact ht2) hK.le
      _ = 2 ^ (2 + k) := by rw [zpow_add₀ (by norm_num)]
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega))
  refine ⟨hf, ?_⟩
  rw [mul_val hf, hq, roundAt_mul_two_zpow k hb1 hb2, roundAt_of_onGrid (onGrid_val ft)]

/-- One side of the middle path: for a kernel result on `2^Y`, `P = th·q` and `F = fl·q` with
`q = 2^(ie - 1)`, against `A = 2^Y/2`. -/
theorem chSide {Y : ℝ} {r : Binary64 × Binary64 × BitVec 64} (hK : E64KerOK Y r)
    (hY1 : -40 ≤ Y) (hY2 : Y ≤ 40) :
    ∃ f : ℝ, Fin64 (r.1 * scaleF (d64 wHalf64) r.2.2) ∧
      Fin64 (r.2.1 * scaleF (d64 wHalf64) r.2.2) ∧
      |val (r.1 * scaleF (d64 wHalf64) r.2.2) + f - (2 : ℝ) ^ Y / 2| ≤
        44 / 2 ^ 69 * ((2 : ℝ) ^ Y / 2) ∧
      |f| ≤ (2 : ℝ) ^ Y / 2 / 2 ^ 12 ∧
      |val (r.2.1 * scaleF (d64 wHalf64) r.2.2) - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200 := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : -42 ≤ ie := by
    have : (-42 : ℝ) < ie := by linarith only [h1, hY1]
    have : (-42 : ℤ) < ie := by exact_mod_cast this
    omega
  have hie2 : ie ≤ 41 := by
    have : (ie : ℝ) < 42 := by linarith only [h2, hY2]
    have : ie < 42 := by exact_mod_cast this
    omega
  obtain ⟨fq, vq⟩ := chScaleQ hsb (by omega) (by omega)
  set T := (2 : ℝ) ^ (Y - ie)
  set q := scaleF (d64 wHalf64) r.2.2
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  obtain ⟨fP, vP⟩ := chMulExact fth fq vq (by linarith only [hth.1, hfl'.2, hT1])
    (by linarith only [hth.2, hfl'.1, hT2]) (by omega) (by omega)
  have hQ := two_zpow_pos (ie - 1)
  have hQ40 : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ 40 := by
    have : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ (40 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  obtain ⟨fF, eF, -⟩ := rn_mul ffl fq (A := 1) (B := 2 ^ 40)
    (by linarith only [hfl, hT2]) (by rw [vq, abs_of_pos hQ]; exact hQ40) (by norm_num)
  have hTA : T * 2 ^ (ie - 1) = (2 : ℝ) ^ Y / 2 := by rw [hX, zpow_sub_one_eq]; ring
  refine ⟨val r.2.1 * 2 ^ (ie - 1), fP, fF, ?_, ?_, ?_⟩
  · rw [vP, show val r.1 * 2 ^ (ie - 1) + val r.2.1 * 2 ^ (ie - 1) - (2 : ℝ) ^ Y / 2 =
      (val r.1 + val r.2.1 - T) * 2 ^ (ie - 1) by rw [← hTA]; ring, abs_mul, abs_of_pos hQ, ← hTA,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right herr hQ.le
  · rw [abs_mul, abs_of_pos hQ, ← hTA]
    calc |val r.2.1| * 2 ^ (ie - 1) ≤ T / 2 ^ 12 * 2 ^ (ie - 1) :=
          mul_le_mul_of_nonneg_right hfl hQ.le
      _ = T * 2 ^ (ie - 1) / 2 ^ 12 := by ring
  · rw [vq] at eF; exact weaken_η eF

/-! ## Fast2Sum, the larger first -/

/-- `chErr` is the error of `s = RN(P + N)`, exactly. -/
theorem chErr_spec {P N s : Binary64} (fP : Fin64 P) (fN : Fin64 N) (fs : Fin64 s)
    (hs : val s = Model.roundAt fmt (val P + val N)) (hP0 : 0 ≤ val P) (hN0 : 0 ≤ val N)
    (hPb : val P ≤ 2 ^ (1000 : ℤ)) (hNb : val N ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (chErr P N s) ∧ val (chErr P N s) = val P + val N - val s := by
  unfold chErr
  split_ifs with h
  · rw [lt_iff fP fN] at h
    obtain ⟨f, v⟩ := f2s fN fP fs (by rw [hs, add_comm]) hP0 (Or.inl h.le) hNb hPb
    exact ⟨f, by rw [v]; ring⟩
  · rw [lt_iff fP fN] at h
    exact f2s fP fN fs hs hN0 (Or.inl (not_lt.1 h)) hPb hNb

/-! ## The middle path -/

/-- The rounding errors of the middle path, on real numbers: `s + l` within `2^-59` of `A + B`. -/
theorem chMid_real {A B P N f g F G s e h l : ℝ} (h1 : 1 / 2 ≤ A + B)
    (hP : |P + f - A| ≤ 44 / 2 ^ 69 * A) (hf : |f| ≤ A / 2 ^ 12)
    (hF : |F - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200)
    (hN : |N + g - B| ≤ 44 / 2 ^ 69 * B) (hg : |g| ≤ B / 2 ^ 12)
    (hG : |G - g| ≤ 1 / 9007199254740992 * |g| + 1 / 2 ^ 200)
    (hs : |s - (P + N)| ≤ 1 / 9007199254740992 * |P + N| + 1 / 2 ^ 200) (he : e = P + N - s)
    (hh : |h - (F + G)| ≤ 1 / 9007199254740992 * |F + G| + 1 / 2 ^ 200)
    (hl : |l - (e + h)| ≤ 1 / 9007199254740992 * |e + h| + 1 / 2 ^ 200) :
    |s + l - (A + B)| ≤ (A + B) / 2 ^ 59 := by
  have bP : |P + N| ≤ 2 * (A + B) := by
    have := abs_le.1 hP; have := abs_le.1 hN; have := abs_le.1 hf; have := abs_le.1 hg
    rw [abs_le]; constructor <;> linarith
  have bE : |e| ≤ 1 / 2 ^ 52 * (A + B) + 1 / 2 ^ 200 := by
    rw [he, show P + N - s = -(s - (P + N)) by ring, abs_neg]; linarith only [hs, bP]
  have bF : |F| ≤ A / 2 ^ 11 + 1 / 2 ^ 199 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf]
  have bG : |G| ≤ B / 2 ^ 11 + 1 / 2 ^ 199 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg]
  have bFG : |F + G| ≤ (A + B) / 2 ^ 11 + 1 / 2 ^ 198 :=
    (abs_add_le _ _).trans (by linarith only [bF, bG])
  have bH : |h| ≤ (A + B) / 2 ^ 10 := by
    have c1 := abs_le_of_sub hh; have c2 := abs_nonneg (F + G); linarith only [c1, c2, bFG, h1]
  have bEH : |e + h| ≤ (A + B) / 2 ^ 9 :=
    (abs_add_le _ _).trans (by linarith only [bE, bH, h1])
  have k1 := abs_le.1 hl
  have k2 := abs_le.1 hh
  have k3 := abs_le.1 hF
  have k4 := abs_le.1 hG
  have k5 := abs_le.1 hP
  have k6 := abs_le.1 hN
  have k7 := abs_nonneg (e + h)
  have k8 := abs_nonneg (F + G)
  rw [abs_le]
  constructor <;> linarith only [k1, k2, k3, k4, k5, k6, he, bEH, bFG, hf, hg, h1,
    abs_nonneg f, abs_nonneg g, k7, k8]

theorem two_rpow_ge_one {X : ℝ} (h : 0 ≤ X) : 1 ≤ (2 : ℝ) ^ X := Real.one_le_rpow (by norm_num) h

/-- **The middle path**, around any kernel, is within an ulp of `2^X/2 + 2^-X/2`, for `0 ≤ X ≤ 38`. -/
theorem chMidK_spec {ker : Ker64} {a : Binary64} {X : ℝ} (hp : E64KerOK X (ker a))
    (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38) :
    Fin64 (chMidK ker a) ∧
      |val (chMidK ker a) - ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  simp only [chMidK]
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set A := (2 : ℝ) ^ X / 2 with hAd
  set B := (2 : ℝ) ^ (-X) / 2 with hBd
  have hA1 : 1 / 2 ≤ A := by have := two_rpow_ge_one hX0; rw [hAd]; linarith only [this]
  have hA2 : A ≤ 2 ^ 37 := by
    have c1 : (2 : ℝ) ^ X ≤ 2 ^ (38 : ℤ) := two_rpow_zpow (by push_cast; exact hX1)
    have c2 : (2 : ℝ) ^ (38 : ℤ) = 2 ^ 38 := by norm_num
    rw [hAd]; linarith only [c1, c2]
  have hB0 : 0 < B := by rw [hBd]; have := Mathri.Real.two_rpow_pos (-X); linarith only [this]
  have hB1 : B ≤ 1 / 2 := by
    have c1 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c1
    rw [hBd]; linarith only [c1]
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 0 < val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hPb : val P ≤ 2 ^ 39 := by linarith only [hP'.2, hf'.1, hA2]
  have hNb : val N ≤ 1 := by linarith only [hN'.2, hg'.1, hB1]
  have h1000 : (2 : ℝ) ^ 39 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 39 = 2 ^ (39 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_add fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos hP0]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb) (by norm_num)
  obtain ⟨fe, ve⟩ := chErr_spec fP fN fs (add_val fs) hP0.le hN0.le (hPb.trans h1000)
    (hNb.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := rn_add fF fG bF bG (by norm_num)
  have bE : |val (chErr P N (P + N))| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P + val N - val (P + N) = -(val (P + N) - (val P + val N)) by ring, abs_neg]
    have : |val P + val N| ≤ 2 ^ 40 := by
      rw [abs_of_pos (by linarith only [hP0, hN0])]; linarith only [hPb, hNb]
    linarith
  obtain ⟨fl, el, al⟩ := rn_add fe fh bE ah (by norm_num)
  have bS : |val (P + N)| ≤ 2 ^ 41 := by
    have := abs_le_of_sub (weaken_η es)
    have : |val P + val N| ≤ 2 ^ 40 := by
      rw [abs_of_pos (by linarith only [hP0, hN0])]; linarith only [hPb, hNb]
    linarith
  obtain ⟨fz, -, -⟩ := rn_add fs fl bS al (by norm_num)
  refine ⟨fz, ?_⟩
  rw [add_val fz]
  have key := chMid_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  apply faithful
  have hu := ulp_ge (A + B)
  rw [abs_of_pos (by linarith only [hA1, hB0]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    at hu
  linarith only [key, hu, hA1, hB0]

/-- **The middle path** is within an ulp of `2^X/2 + 2^-X/2`, for `0 ≤ X ≤ 38`. -/
theorem chMid_spec {E : E64eWords} {a : Binary64} {X : ℝ} (hp : E64KerOK X (efKer64F E a))
    (hn : E64KerOK (-X) (efKer64F E (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38) :
    Fin64 (chMidF E a) ∧
      |val (chMidF E a) - ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) :=
  chMidK_spec (ker := efKer64F E) hp hn hX0 hX1

/-! ## The big path -/

set_option maxRecDepth 10000 in
/-- The word of the big path adds `(2·ie - 1)·2^52`. -/
theorem chWord (w : BitVec 64) (ie : ℤ) :
    w + BitVec.ofInt 64 (ie * 2 ^ 52) + BitVec.ofInt 64 (ie * 2 ^ 52) + 0xfff0000000000000#64 =
      w + BitVec.ofInt 64 ((2 * ie - 1) * 2 ^ 52) := by
  rw [show (0xfff0000000000000#64) = BitVec.ofInt 64 (-1 * 2 ^ 52) by decide, BitVec.add_assoc,
    BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2; ring

/-- `2^X ≤ 2^1025·(1 - 2^-47)` for `X ≤ 1025 - 2^-44`. -/
theorem two_rpow_hi1025 {X : ℝ} (h : X ≤ 1025 - 1 / 2 ^ 44) :
    (2 : ℝ) ^ X ≤ 2 * 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
  have h1 : (2 : ℝ) ^ (-(1 / 2 ^ 44 : ℝ)) ≤ 1 - 1 / 2 ^ 47 := two_rpow_neg_le 44
  calc (2 : ℝ) ^ X ≤ 2 ^ ((1025 : ℝ) + -(1 / 2 ^ 44)) := Mathri.Real.two_rpow_le (by linarith only [h])
    _ = 2 ^ (1025 : ℝ) * 2 ^ (-(1 / 2 ^ 44 : ℝ)) := Mathri.Real.two_rpow_add _ _
    _ ≤ 2 ^ (1025 : ℝ) * (1 - 1 / 2 ^ 47) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by
        rw [show (1025 : ℝ) = ((1025 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
          show (1025 : ℤ) = 1 + 1024 by norm_num, zpow_add₀ (by norm_num)]
        norm_num

/-- `2^-X·2^74 ≤ 2^X` for `X ≥ 37`. -/
theorem two_rpow_tail {X : ℝ} (hX0 : 37 ≤ X) : (2 : ℝ) ^ (-X) * 2 ^ 74 ≤ 2 ^ X := by
  have hE := Mathri.Real.two_rpow_pos X
  have h37 : (2 : ℝ) ^ (37 : ℤ) ≤ 2 ^ X := zpow_two_rpow (by push_cast; exact hX0)
  have hD : (2 : ℝ) ^ (-X) = 1 / 2 ^ X := by rw [Real.rpow_neg (by norm_num), one_div]
  rw [hD, div_mul_eq_mul_div, one_mul, div_le_iff₀ hE]
  have e : (2 : ℝ) ^ 74 = 2 ^ (37 : ℤ) * 2 ^ (37 : ℤ) := by norm_num
  rw [e]; exact mul_le_mul h37 h37 (by positivity) hE.le

set_option maxRecDepth 10000 in
/-- The end of the big path: `RN(z)` within `2^-58` of `T`, with `T' = c/2^k` within `2^-74` above
`T`, scaled by `2^k` through the word, is within an ulp of `c`, below the overflow threshold. -/
private theorem chFinal {y : Binary64} {z T T' c : ℝ} {k : ℤ} (fy : Fin64 y)
    (vy : val y = Model.roundAt fmt z) (hT1 : 1 / 8 ≤ T) (hz : |z - T| ≤ T / 2 ^ 58)
    (hTT1 : T ≤ T') (hTT2 : T' ≤ T * (1 + 1 / 2 ^ 74)) (hk : 0 ≤ k) (hc : c = T' * 2 ^ k)
    (hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) - c| ≤ ulp c := by
  have hQ := two_zpow_pos k
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have hv : |z - T'| ≤ ulp T' / 2 := by
    have hu := ulp_ge T'
    rw [abs_of_pos (by linarith only [hT1, hTT1]),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith only [this, hu, hTT1, hTT2, hT1]
  have hf := faithful hv
  rw [← vy] at hf
  have hη := η_le
  have e1 := roundAt_err z
  have hz' := abs_le.1 hz
  rw [u_val, abs_of_pos (show 0 < z by linarith only [hz'.1, hT1])] at e1
  have e1' := abs_le.1 e1
  have hy0 : 1 / 16 ≤ val y := by rw [vy]; linarith only [e1'.1, hz'.2, hz'.1, hT1, hη]
  have hrv : val y ≤ T' * (1 + 1 / 2 ^ 51) := by
    rw [vy]; linarith only [e1'.2, hz'.2, hTT1, hT1, hη]
  have hK : (2 : ℝ) ^ 60 ≤ 2 ^ (1024 : ℤ) :=
    le_of_eq_of_le (by norm_num : (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have m16 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 16 := le_trans m1022_le (by norm_num)
  obtain ⟨fr, vr⟩ := scale_word fy k (m16.trans hy0)
    (m16.trans (hy0.trans (le_mul_of_one_le_right (by linarith only [hy0]) hQ1)))
    (by
      calc val y * 2 ^ k ≤ T' * (1 + 1 / 2 ^ 51) * 2 ^ k := mul_le_mul_of_nonneg_right hrv hQ.le
        _ = c * (1 + 1 / 2 ^ 51) := by rw [hc]; ring
        _ < 2 ^ (1024 : ℤ) := by
            generalize (2 : ℝ) ^ (1024 : ℤ) = K at hc1 hK ⊢
            linarith only [hc1, hK])
  refine ⟨fr, ?_⟩
  have hT'0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T'| := by
    rw [abs_of_pos (by linarith only [hT1, hTT1])]
    exact m16.trans (by linarith only [hT1, hTT1])
  have hc0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T' * 2 ^ k| := by
    rw [abs_mul, abs_of_pos hQ]
    exact hT'0.trans (le_mul_of_one_le_right (abs_nonneg _) hQ1)
  rw [vr, hc, ← sub_mul, abs_mul, abs_of_pos hQ, ulp_mul_two_zpow k hT'0 hc0]
  exact mul_le_mul_of_nonneg_right hf hQ.le

/-- The rounding errors of the square `(th + fl)²`, on real numbers: `hi + t` within `2^-58` of
`T²`. -/
theorem chSq_real {T th fl hi lo d w m t : ℝ} (hT1 : 1 / 2 ≤ T) (hT2 : T ≤ 2)
    (hv : |th + fl - T| ≤ 44 / 2 ^ 69 * T) (hfl : |fl| ≤ T / 2 ^ 12) (hlo : lo = th * th - hi)
    (hhi : |hi - th * th| ≤ 1 / 9007199254740992 * |th * th| + 1 / 2 ^ 200)
    (hd : |d - (th + th)| ≤ 1 / 9007199254740992 * |th + th| + 1 / 2 ^ 200)
    (hw : |w - (d + fl)| ≤ 1 / 9007199254740992 * |d + fl| + 1 / 2 ^ 200)
    (hm : |m - fl * w| ≤ 1 / 9007199254740992 * |fl * w| + 1 / 2 ^ 200)
    (ht : |t - (lo + m)| ≤ 1 / 9007199254740992 * |lo + m| + 1 / 2 ^ 200) :
    |hi + t - T ^ 2| ≤ T ^ 2 / 2 ^ 58 := by
  have hv' := abs_le.1 hv
  have hfl' := abs_le.1 hfl
  have th0 : 0 ≤ th := by linarith only [hv'.1, hfl'.2, hT1]
  have th3 : th ≤ 3 := by linarith only [hv'.2, hfl'.1, hT2]
  have a1 : |th * th| ≤ 9 := by
    rw [abs_of_nonneg (mul_nonneg th0 th0)]; nlinarith only [th0, th3]
  have a2 : |th + th| ≤ 6 := by rw [abs_of_nonneg (by linarith only [th0])]; linarith only [th3]
  have bl : |lo| ≤ 9 / 9007199254740992 + 1 / 2 ^ 200 := by
    rw [hlo, show th * th - hi = -(hi - th * th) by ring, abs_neg]; linarith only [hhi, a1]
  have bd := abs_le.1 hd
  have bfl : |fl| ≤ 1 / 2 ^ 11 := by linarith only [hfl, hT2]
  have a3 : |d + fl| ≤ 8 := by
    rw [abs_le]; have c1 := abs_le.1 a2; have c2 := abs_le.1 bfl
    constructor <;> linarith only [bd.1, bd.2, a2, c1.1, c1.2, c2.1, c2.2]
  have bw := abs_le.1 hw
  have dw : |w - (2 * th + fl)| ≤ 14 / 9007199254740992 + 2 / 2 ^ 200 := by
    rw [abs_le]; constructor <;> linarith only [bw.1, bw.2, bd.1, bd.2, a2, a3]
  have bw8 : |w| ≤ 9 := by
    have := abs_le.1 dw
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, th0, th3, bfl, abs_le.1 bfl]
  have a4 : |fl * w| ≤ |fl| * 9 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bw8 (abs_nonneg _)
  have a5 : |fl * (w - (2 * th + fl))| ≤ |fl| * (14 / 9007199254740992 + 2 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left dw (abs_nonneg _)
  have bm := abs_le.1 hm
  have a6 : |lo + m| ≤ 1 / 2 ^ 48 + 10 * |fl| := by
    have c1 := abs_le.1 a4; have c2 := abs_le.1 bl
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, bm.1, bm.2, a4, abs_nonneg fl]
  have bt := abs_le.1 ht
  -- `(th + fl)² - T²`
  have a7 : |(th + fl - T) * (th + fl + T)| ≤ 44 / 2 ^ 69 * T * (3 * T) := by
    refine pm hv ?_
    rw [abs_le]; constructor <;> linarith only [hv'.1, hv'.2, hT1, hT2]
  have e : hi + t - T ^ 2 = (t - (lo + m)) + (m - fl * w) + fl * (w - (2 * th + fl)) +
      (th + fl - T) * (th + fl + T) := by rw [hlo]; ring
  have hTT : T ≤ 2 * T ^ 2 := by nlinarith only [hT1]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have c7 := abs_le.1 a7
  have c5 := abs_le.1 a5
  rw [e, abs_le]
  constructor <;> nlinarith only [bt.1, bt.2, bm.1, bm.2, c5.1, c5.2, c7.1, c7.2, a6, a4, hfl,
    hTT, hT4, abs_nonneg fl, abs_nonneg (lo + m), abs_nonneg (fl * w), hT1]

/-- What the big path needs of `sq`: `t² - RN(t²)`, exactly, on `1/4 ≤ t ≤ 4`. -/
def SqGood (sq : Binary64 → Binary64) : Prop :=
  ∀ t : Binary64, Fin64 t → 1 / 4 ≤ val t → val t ≤ 4 →
    Fin64 (sq t) ∧ val (sq t) = val t * val t - val (t * t)

/-- The FMA keeps it. -/
theorem fmaSq_good : SqGood fmaSq := by
  intro t fth th1 th4
  have ath : |val t| ≤ 4 := by rw [abs_of_pos (by linarith only [th1])]; exact th4
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val t * val t| ≤ 16 := (pm ath ath).trans (by norm_num)
  have flo : Fin64 (ExecFloat.Binary.fma t t (-(t * t))) := fma_fin fth fth (neg_fin fhi)
    (by
      rw [val_neg fhi]
      refine le_2_1023 ?_
      rw [abs_le]; have c := abs_le.1 a16; constructor <;> linarith only [bhi.1, bhi.2, a16, c.1, c.2])
  have glo : OnGrid (val t * val t + val (-(t * t))) := by
    rw [val_neg fhi, mul_val fhi]
    have hb : (2 : ℝ) ^ (-2 : ℤ) ≤ |val t| := by
      rw [abs_of_pos (by linarith only [th1])]; norm_num; linarith only [th1]
    have := onGrid_neg (mul_err_onGrid (onGrid_val fth) (onGrid_val fth) hb hb (by norm_num))
    rw [neg_sub] at this
    rw [← sub_eq_add_neg]; exact this
  have vlo : val (ExecFloat.Binary.fma t t (-(t * t))) = val t * val t - val (t * t) := by
    rw [fma_exact flo glo, val_neg fhi]; ring
  exact ⟨flo, vlo⟩

set_option maxRecDepth 10000 in
/-- **The big path** is within an ulp of `2^X/2 + 2^-X/2`, for `37 ≤ X ≤ 1025 - 2^-44`, from the
kernel on `a/2` (`2^(X/2)`), around any kernel and any exact square error `sq`. -/
theorem chBigK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hsq : SqGood sq) {a : Binary64}
    {X : ℝ} (hp : E64KerOK (X / 2) (ker (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    Fin64 (chBigK ker sq a) ∧
      |val (chBigK ker sq a) - ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) := by
  simp only [chBigK]
  generalize ker (a * d64 wHalf64) = r at hp ⊢
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hp
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : 18 ≤ ie := by
    have : (17 : ℝ) < ie := by linarith only [h1, hX0]
    have : (17 : ℤ) < ie := by exact_mod_cast this
    omega
  set T := (2 : ℝ) ^ (X / 2 - ie) with hTd
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  have th1 : 1 / 4 ≤ val r.1 := by linarith only [hth.1, hfl'.2, hT1]
  have th4 : val r.1 ≤ 4 := by linarith only [hth.2, hfl'.1, hT2]
  have ath : |val r.1| ≤ 4 := by rw [abs_of_pos (by linarith only [th1])]; exact th4
  have afl : |val r.2.1| ≤ 1 := by linarith only [hfl, hT2]
  -- `hi`, and `lo` exactly
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val r.1 * val r.1| ≤ 16 := (pm ath ath).trans (by norm_num)
  obtain ⟨flo, vlo⟩ := hsq r.1 fth th1 th4
  have alo : |val (sq r.1)| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  -- `m = fl·((th + th) + fl)`, `t = lo + m`, `z = hi + t`
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add flo fm alo am (by norm_num)
  have ahi : |val (r.1 * r.1)| ≤ 17 := by
    rw [abs_le]; have c := abs_le.1 a16; constructor <;> linarith only [bhi.1, bhi.2, a16, c.1, c.2]
  obtain ⟨fz, -, -⟩ := rn_add fhi ft ahi at' (by norm_num)
  have hz := chSq_real hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed) (weaken_η ew)
    (weaken_η em) (weaken_η et)
  rw [hsb, chWord]
  -- `c = T'·2^(2·ie - 1)` with `T'` just above `T²`
  have hQ := two_zpow_pos (2 * ie)
  have hD0 := Mathri.Real.two_rpow_pos (-X)
  have hX2 : (2 : ℝ) ^ X = T ^ 2 * 2 ^ (2 * ie) := by
    rw [show X = X / 2 + X / 2 by ring, Mathri.Real.two_rpow_add, hX, two_mul,
      zpow_add₀ (by norm_num)]
    ring
  set c := (2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2 with hcd
  have hT' : c / 2 ^ (2 * ie - 1) = T ^ 2 + (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := by
    rw [hcd, hX2, zpow_sub_one_eq]; field_simp
  have hQ1 := two_zpow_pos (2 * ie - 1)
  have hcT : c = c / 2 ^ (2 * ie - 1) * 2 ^ (2 * ie - 1) := by rw [div_mul_cancel₀ _ hQ1.ne']
  have htail : (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) ≤ T ^ 2 / 2 ^ 74 := by
    rw [div_le_div_iff₀ hQ (by norm_num), ← hX2]; exact two_rpow_tail hX0
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
    have c1 := two_rpow_hi1025 hX1
    have c2 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c2
    rw [hcd]; linarith only [c1, c2]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  exact chFinal fz (add_val fz) (by linarith only [hT4]) hz
    (by rw [hT']; have := div_pos hD0 hQ; linarith only [this])
    (by rw [hT']; linarith only [htail]) (by omega) hcT hc1

set_option maxRecDepth 10000 in
/-- **The big path** is within an ulp of `2^X/2 + 2^-X/2`, for `37 ≤ X ≤ 1025 - 2^-44`, from the
kernel on `a/2` (`2^(X/2)`). -/
theorem chBig_spec {E : E64eWords} {a : Binary64} {X : ℝ}
    (hp : E64KerOK (X / 2) (efKer64F E (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    Fin64 (chBigF E a) ∧
      |val (chBigF E a) - ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) :=
  chBigK_spec (ker := efKer64F E) fmaSq_good hp hX0 hX1

end Mathri.Sinh
