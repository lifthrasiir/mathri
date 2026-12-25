/-
`e^t` as a double-double (`dd_spec`): within `2^-92` relative, for a binary32 `t` with
`-151 ≤ t < 0`.

The products of `t` (24 bits) by `L1` and `L2` (29 and 27 bits) are exact, so `ddX t` is
`t·(L1 + L2 + L3)` within `2^-105·|t|` and `t/log 2` within `2^-104·|t|` (`ddX_spec`). The rest is
`Mathri.Exp2.ddExp2N_spec`.
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Fn
import Mathri.Exp2.F64.Dd.NoFma.Spec
public import Mathri.Exp2.F64.Kernel
import Mathri.Exp.F64.CR.AccRed
import Mathri.F64.Dd.F2s
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `p = (h, l)` is `v` within `2^-92` relative, with `l` small. -/
structure IsDd (p : Binary64 × Binary64) (v : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  pos : 0 < val p.1
  low : |val p.2| ≤ val p.1 / 2 ^ 49
  err : |val p.1 + val p.2 - v| ≤ v / 2 ^ 92

/-- A binary32 value times an integer of at most 29 bits is exact. -/
private theorem mul_f32_exact {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c)
    (ga : F32.OnGrid (val a)) (ha : |val a| ≤ 151) {N k : ℤ} (hc : val c = N * 2 ^ k)
    (hN : |N| ≤ 2 ^ 29) (hk : -100 ≤ k) (hc4 : |val c| ≤ 4) :
    Fin64 (a * c) ∧ val (a * c) = val a * val c := by
  have hb : |val a * val c| ≤ 2 ^ 64 := by
    rw [abs_mul]
    calc |val a| * |val c| ≤ 151 * 4 := mul_le_mul ha hc4 (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 64 := by norm_num
  have f := mul_fin fa fc (big64 hb)
  refine ⟨f, mul_exact f ?_⟩
  obtain ⟨n, e, hn, hn', he⟩ := ga
  rw [hn, hc, show (n : ℝ) * 2 ^ e * (N * 2 ^ k) = ((n * N : ℤ) : ℝ) * 2 ^ (e + k) by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  calc |n| * |N| ≤ |n| * 2 ^ 29 := mul_le_mul_of_nonneg_left hN (abs_nonneg _)
    _ < 2 ^ 24 * 2 ^ 29 := mul_lt_mul_of_pos_right hn' (by norm_num)
    _ = 2 ^ 53 := by norm_num

/-- `1/log 2` by its three parts. -/
private theorem inv_ln2 : |(387270501 / 268435456 + 91250627 / 144115188075855872 +
    -4791534314478475 / 10384593717069655257060992658440192 : ℝ) - 1 / Real.log 2| ≤ 1 / 2 ^ 115 := by
  obtain ⟨h1, h2⟩ := Mathri.Exp.ln2_mem192
  have l0 : (0 : ℝ) < Mathri.Exp.ln2Lo192 := by unfold Mathri.Exp.ln2Lo192; norm_num
  have p := Mathri.Real.log2_pos
  have a : 1 / Real.log 2 ≤ 1 / (Mathri.Exp.ln2Lo192 : ℝ) := one_div_le_one_div_of_le l0 h1
  have b : 1 / (Mathri.Exp.ln2Hi192 : ℝ) ≤ 1 / Real.log 2 := one_div_le_one_div_of_le p h2
  unfold Mathri.Exp.ln2Lo192 at a
  unfold Mathri.Exp.ln2Hi192 at b
  push_cast at a b
  rw [abs_le]
  constructor
  · linarith only [a]
  · linarith only [b]

/-- `t/log 2` as a double-double. -/
private theorem ddX_spec {t : Binary64} (ft : Fin64 t) (g : F32.OnGrid (val t))
    (hlo : -151 ≤ val t) (hhi : val t ≤ -(1 / 2 ^ 149)) :
    Fin64 (ddX t).1 ∧ Fin64 (ddX t).2 ∧ |val (ddX t).2| ≤ |val (ddX t).1| / 2 ^ 52 ∧
      |val (ddX t).1 - val t * (387270501 / 268435456 + 91250627 / 144115188075855872)| ≤
        -val t / 2 ^ 50 ∧
      |val (ddX t).1 + val (ddX t).2 - val t / Real.log 2| ≤ -val t / 2 ^ 104 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wL1) (q := 387270501 / 268435456) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wL2) (q := 91250627 / 144115188075855872) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wL3)
    (q := -4791534314478475 / 10384593717069655257060992658440192) (by decide +kernel)
  push_cast at v1 v2 v3
  obtain ⟨T, hT⟩ : ∃ T, T = -val t := ⟨_, rfl⟩
  have ht : val t = -T := by rw [hT, neg_neg]
  have w0 : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have hT0 : 0 < T := by linarith only [hhi, hT, w0]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ T / 2 ^ 120 := by
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 / 2 ^ 120 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine e.trans ?_
    have : 1 / 2 ^ 149 ≤ T := by linarith only [hhi, hT]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hta : |val t| = T := by rw [ht, abs_neg, abs_of_pos hT0]
  have hT151 : T ≤ 151 := by linarith only [hlo, hT]
  obtain ⟨fa, va⟩ := mul_f32_exact ft f1 g (by rw [hta]; exact hT151) (N := 387270501) (k := -28)
    (by rw [show val (ExecFloat.Binary.ofNatBits wL1 : Binary64) = _ from v1]; norm_num)
    (by norm_num) (by norm_num) (by
      rw [show val (ExecFloat.Binary.ofNatBits wL1 : Binary64) = _ from v1]; norm_num [abs_le])
  obtain ⟨fb, vb⟩ := mul_f32_exact ft f2 g (by rw [hta]; exact hT151) (N := 91250627) (k := -57)
    (by rw [show val (ExecFloat.Binary.ofNatBits wL2 : Binary64) = _ from v2]; norm_num)
    (by norm_num) (by norm_num) (by
      rw [show val (ExecFloat.Binary.ofNatBits wL2 : Binary64) = _ from v2]; norm_num [abs_le])
  rw [show val (ExecFloat.Binary.ofNatBits wL1 : Binary64) = _ from v1, ht] at va
  rw [show val (ExecFloat.Binary.ofNatBits wL2 : Binary64) = _ from v2, ht] at vb
  have ha1 : |val (t * ExecFloat.Binary.ofNatBits wL1)| = T * (387270501 / 268435456) := by
    rw [va, neg_mul, abs_neg, abs_of_pos (by positivity)]
  have hb1 : |val (t * ExecFloat.Binary.ofNatBits wL2)| = T * (91250627 / 144115188075855872) := by
    rw [vb, neg_mul, abs_neg, abs_of_pos (by positivity)]
  obtain ⟨fs, fl, vs, hsum, -⟩ := ddl_f2s fa fb (by rw [ha1]; linarith only [hT151, hT0])
    (.inl (by rw [ha1, hb1]; linarith only [hT0]))
  have ce : |val t * val (ExecFloat.Binary.ofNatBits wL3 : Binary64)| =
      T * (4791534314478475 / 10384593717069655257060992658440192) := by
    rw [show val (ExecFloat.Binary.ofNatBits wL3 : Binary64) = _ from v3, abs_mul, hta]
    congr 1; norm_num [abs_le]
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 64 → |z| ≤ 2 ^ 1000 := fun z h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fc, -, hc⟩ := op_mul ft f3 (big _ (by rw [ce]; linarith only [hT151, hT0]))
  rw [ce] at hc
  rw [show val (ExecFloat.Binary.ofNatBits wL3 : Binary64) = _ from v3, ht] at hc
  have es := rerr (val (t * ExecFloat.Binary.ofNatBits wL1) + val (t * ExecFloat.Binary.ofNatBits wL2))
  rw [← vs, va, vb, show -T * (387270501 / 268435456) + -T * (91250627 / 144115188075855872) =
    -(T * (387270501 / 268435456 + 91250627 / 144115188075855872)) by ring, abs_neg,
    abs_of_pos (show 0 < T * (387270501 / 268435456 + 91250627 / 144115188075855872) by positivity)]
    at es
  rw [va, vb] at hsum
  have hX : ddX t = (t * ExecFloat.Binary.ofNatBits wL1 + t * ExecFloat.Binary.ofNatBits wL2,
      (t * ExecFloat.Binary.ofNatBits wL2 - (t * ExecFloat.Binary.ofNatBits wL1 +
        t * ExecFloat.Binary.ofNatBits wL2 - t * ExecFloat.Binary.ofNatBits wL1)) +
        t * ExecFloat.Binary.ofNatBits wL3) := rfl
  rw [hX]
  set s := t * ExecFloat.Binary.ofNatBits wL1 + t * ExecFloat.Binary.ofNatBits wL2
  set lo := t * ExecFloat.Binary.ofNatBits wL2 - (s - t * ExecFloat.Binary.ofNatBits wL1)
  set c := t * ExecFloat.Binary.ofNatBits wL3
  clear_value s lo c
  dsimp only
  generalize (1 : ℝ) / 2 ^ 1000 = η' at *
  obtain ⟨e1, e2⟩ := abs_le.1 es
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hlo1 : |val lo + val c| ≤ T * (147 / 100) / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [e1, e2, c1, c2, hsum, tiny, hT0]
  obtain ⟨fl', -, hl'⟩ := op_add fl fc (big _ (hlo1.trans (by linarith only [hT151, hT0])))
  generalize hη : (1 : ℝ) / 2 ^ 1000 = η'' at hl'
  have tiny' : η'' ≤ T / 2 ^ 120 := by
    rw [← hη]
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 / 2 ^ 120 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine e.trans ?_
    have : 1 / 2 ^ 149 ≤ T := by linarith only [hhi, hT]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hl2 : |val (lo + c) - (val lo + val c)| ≤ T / 2 ^ 105 := by linarith only [hl', hlo1, tiny', hT0]
  obtain ⟨g1, g2⟩ := abs_le.1 hl2
  obtain ⟨k1, k2⟩ := abs_le.1 hlo1
  have hsa : T * (144 / 100) ≤ |val s| := by
    have := neg_abs_le (val s); linarith only [this, e1, e2, tiny, hT0]
  refine ⟨fs, fl', ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [g1, g2, k1, k2, hsa, hT0]
  · rw [ht, abs_le]; constructor <;> linarith only [e1, e2, tiny, hT0]
  · have hi := mul_le_mul_of_nonneg_left inv_ln2 hT0.le
    rw [← abs_of_pos hT0, ← abs_mul, abs_of_pos hT0] at hi
    obtain ⟨i1, i2⟩ := abs_le.1 hi
    rw [ht, neg_neg, div_eq_mul_one_div (-T) (Real.log 2)]
    rw [abs_le]; constructor <;> linarith only [g1, g2, c1, c2, hsum, tiny, hT0, i1, i2]

/-- `2^(z + ε)` against `2^z`. -/
private theorem rpow_near {z ε : ℝ} (h : |ε| ≤ 1 / 2 ^ 96) :
    |(2 : ℝ) ^ (z + ε) - 2 ^ z| ≤ (2 : ℝ) ^ z / 2 ^ 95 := by
  have p : (0 : ℝ) < 2 ^ z := Real.rpow_pos_of_pos (by norm_num) z
  have L0 := Mathri.Real.log2_pos
  have L1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have h1 : |ε * Real.log 2| ≤ 1 / 2 ^ 96 := by
    rw [abs_mul, abs_of_pos L0]
    calc |ε| * Real.log 2 ≤ 1 / 2 ^ 96 * 1 := mul_le_mul h L1 L0.le (by positivity)
      _ = 1 / 2 ^ 96 := mul_one _
  have h2 := Real.abs_exp_sub_one_le (h1.trans (by norm_num))
  rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ z * 2 ^ ε - 2 ^ z = 2 ^ z * (2 ^ ε - 1) by ring,
    abs_mul, abs_of_pos p, Mathri.Real.two_rpow_eq ε]
  have h3 : |Real.exp (ε * Real.log 2) - 1| ≤ 1 / 2 ^ 95 := by
    refine h2.trans ?_
    rw [show (1 : ℝ) / 2 ^ 95 = 2 * (1 / 2 ^ 96) by norm_num]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have := mul_le_mul_of_nonneg_left h3 p.le
  rwa [mul_one_div] at this

/-- **`e^t` as a double-double.** -/
theorem dd_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {t : Binary64} (ft : Fin64 t) (g : F32.OnGrid (val t))
    (hlo : -151 ≤ val t) (hhi : val t ≤ -(1 / 2 ^ 149)) :
    IsDd (dd E Q t) (Real.exp (val t)) := by
  obtain ⟨fX, fx, hx, hX, hXx⟩ := ddX_spec ft g hlo hhi
  have w0 : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have hneg : val t < 0 := by linarith only [hhi, w0]
  obtain ⟨b1, b2⟩ := abs_le.1 hX
  obtain ⟨K, hK, fR, fr, hR1, hR2, hr, he⟩ := ddExp2N_spec hE hQ fX fx
    (by linarith only [b1, hlo, hneg]) (by linarith only [b2, hneg]) hx
  have hη : |val (ddX t).1 + val (ddX t).2 - val t / Real.log 2| ≤ 1 / 2 ^ 96 :=
    hXx.trans (by linarith only [hlo])
  have hn := rpow_near (z := val t / Real.log 2) hη
  rw [add_sub_cancel, ← Mathri.Real.exp_eq_two_rpow] at hn
  have hd : dd E Q t = (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ddExp2N E Q (ddX t).1 (ddX t).2).1) + ((ddExp2N E Q (ddX t).1 (ddX t).2).2.2 >>> 12) <<< 52).toNat,
      (ddExp2N E Q (ddX t).1 (ddX t).2).2.1 * ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) +
          ((ddExp2N E Q (ddX t).1 (ddX t).2).2.2 >>> 12) <<< 52).toNat) := rfl
  rw [hd, hK]
  generalize ddExp2N E Q (ddX t).1 (ddX t).2 = r at *
  generalize (2 : ℝ) ^ (val (ddX t).1 + val (ddX t).2) = W at he hn
  have p := Real.exp_pos (val t)
  have hle1 : Real.exp (val t) ≤ 1 := Real.exp_le_one_iff.2 hneg.le
  have hge : (1 : ℝ) / 2 ^ 302 ≤ Real.exp (val t) := by
    have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    have h : ∀ n : ℕ, 1 / 2 ^ (2 * n) ≤ Real.exp (-(n : ℝ)) := fun n => by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h4 n
      rw [← Real.exp_nat_mul, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul] at this
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) this
    exact (h 151).trans (Real.exp_le_exp.2 hlo)
  set v := Real.exp (val t)
  have hKp : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hW : 0 < W := by linarith only [n1, p]
  obtain ⟨q1, q2⟩ := abs_le.1 he
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  -- the size of `2^K`
  have hs1 : (val r.1 + val r.2.1) * 2 ^ K ≤ 2 := by linarith only [q2, n2, hle1, p]
  have hs2 : v / 2 ≤ (val r.1 + val r.2.1) * 2 ^ K := by linarith only [q1, n1, p]
  have hK1 : (2 : ℝ) ^ K ≤ 8 := by
    have : 1 / 4 * (2 : ℝ) ^ K ≤ (val r.1 + val r.2.1) * 2 ^ K :=
      mul_le_mul_of_nonneg_right (by linarith only [r1, hR1]) hKp.le
    linarith only [this, hs1]
  have hK2 : v / 8 ≤ 2 ^ K := by
    have : (val r.1 + val r.2.1) * 2 ^ K ≤ 4 * (2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right (by linarith only [r2, hR2]) hKp.le
    linarith only [this, hs2]
  have hmin : (2 : ℝ) ^ (-1022 : ℤ) ≤ v / 16 := by
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; rfl
    rw [e]
    have : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 302 / 16 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, hge]
  have hmax : (16 : ℝ) < 2 ^ (1024 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hRK1 : 1 / 2 * (2 : ℝ) ^ K ≤ val r.1 * 2 ^ K := mul_le_mul_of_nonneg_right hR1 hKp.le
  have hRK2 : val r.1 * 2 ^ K ≤ 2 * 2 ^ K := mul_le_mul_of_nonneg_right hR2 hKp.le
  obtain ⟨fh, vh⟩ := scale_word fR K (hmin.trans (by linarith only [hle1, hR1]))
    (hmin.trans (by linarith only [hRK1, hK2, p]))
    ((by linarith only [hRK2, hK1] : val r.1 * 2 ^ K ≤ 16).trans_lt hmax)
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨fk, vk⟩ := scale_word fo K (by rw [vo]; exact hmin.trans (by linarith only [hle1]))
    (by rw [vo, one_mul]; exact hmin.trans (by linarith only [hK2, p]))
    (by rw [vo, one_mul]; exact (by linarith only [hK1] : (2 : ℝ) ^ K ≤ 16).trans_lt hmax)
  rw [vo, one_mul] at vk
  generalize (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r.1) +
    BitVec.ofInt 64 (K * 2 ^ 52)).toNat : Binary64) = h at fh vh ⊢
  generalize (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) +
    BitVec.ofInt 64 (K * 2 ^ 52)).toNat : Binary64) = k at fk vk ⊢
  have hlk : |val r.2.1 * val k| ≤ val h / 2 ^ 50 := by
    rw [vk, vh, abs_mul, abs_of_pos hKp]
    have := mul_le_mul_of_nonneg_right hr hKp.le
    linarith only [this]
  have hh4 : val h ≤ 16 := by rw [vh]; linarith only [hRK2, hK1]
  have hh0 : v / 16 ≤ val h := by rw [vh]; linarith only [hRK1, hK2]
  obtain ⟨fl, -, hl⟩ := op_mul fr fk (hlk.trans (by
    have : (16 : ℝ) ≤ 2 ^ 1000 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hh4]))
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ v / 2 ^ 110 := by
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 302 / 2 ^ 110 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact e.trans (div_le_div_of_nonneg_right hge (by positivity))
  generalize (1 : ℝ) / 2 ^ 1000 = η' at hl tiny
  have hv2 : val h ≤ 2 * v := by
    rw [vh]
    have : 3 / 4 * (val r.1 * 2 ^ K) ≤ (val r.1 + val r.2.1) * 2 ^ K := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [r1, hR1]) hKp.le
    linarith only [this, q2, n2, p]
  dsimp only
  have hl3 : |val (r.2.1 * k) - val r.2.1 * val k| ≤ v / 2 ^ 101 := by linarith only [hl, hlk, tiny, hv2, p]
  refine ⟨fh, fl, by linarith only [hh0, p], ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (r.2.1 * k)) (val r.2.1 * val k)
    linarith only [this, hl3, hlk, hh0, p]
  · have e : val h + val r.2.1 * val k = (val r.1 + val r.2.1) * 2 ^ K := by rw [vh, vk]; ring
    obtain ⟨g1, g2⟩ := abs_le.1 hl3
    rw [abs_le]; constructor <;> linarith only [g1, g2, e, q1, q2, n1, n2, p]

end Mathri.Special.Logaddexp.F32
