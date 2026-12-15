/-
The kernel of the CellPoly `tanf` (docs/cellpoly.md, docs/tanf.md) against `tan x`, for a finite
`x` with `|x| ≥ 2^-12` in any mode (`tcpKer_spec`): `y` lies within `(2^-47 - 2^-60)·|tan x| + 2η`
of `tan x`.

`2a/π = N + W` (`tcpRed_out`, from `tcpRedM_spec` or `tcpPHM_spec`) gives, with `b = πW/2`,
`tan x = sign(x)·sin b/cos b` (N even) or `-sign(x)·cos b/sin b` (N odd) (`tcp_tan_eq`); the
program flips the sign of its quotient (`tcpTail_err`) by the same rule. The distance of binary32
values from the multiples of `π/2` (`Mathri.NoFma.hdist32`, `hdistCos32`) keeps `π|W|/2 ≥ 2^-30`
(`tcpW_lo`).
-/
module

public import Mathri.Tan.F32.CR.CellPoly.Fn
public import Mathri.Tan.F32.CR.CellPoly.Core
public import Mathri.Sin.F32.CR.CellPoly.Main
import Mathri.Sin.F32.NoFma
import Mathri.Cos.F32.NoFma
import Mathri.F32.Sign
import Mathri.F64.Exact
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin FloatLib.Floats
open Mathri.IR (Mode)

/-- **`π|W|/2 ≥ 2^-30`**: binary32 values lie at least `2^-30` from the nonzero multiples of `π/2`. -/
theorem tcpW_lo {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) (K : ℤ) :
    1 / 2 ^ 30 ≤ Real.pi / 2 * |2 * |F32.val x| / Real.pi - K| := by
  have hp := Real.pi_pos
  set A := |F32.val x| with hA
  have e : Real.pi / 2 * |2 * A / Real.pi - K| = |A - K * (Real.pi / 2)| := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), ← abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    congr 1; field_simp
  rw [e]
  have hsgn : ∀ k : ℝ, |A - k| = |F32.val x - (if F32.val x < 0 then -k else k)| := by
    intro k
    split_ifs with h
    · rw [hA, abs_of_neg h, show F32.val x - -k = -(-F32.val x - k) by ring, abs_neg]
    · rw [hA, abs_of_nonneg (not_lt.1 h)]
  rcases Int.emod_two_eq_zero_or_one K with hK | hK
  · obtain ⟨j, rfl⟩ : ∃ j, K = 2 * j := ⟨K / 2, by omega⟩
    have e2 : ((2 * j : ℤ) : ℝ) * (Real.pi / 2) = j * Real.pi := by push_cast; ring
    rw [e2]
    by_cases hj : j = 0
    · rw [hj]; simp only [Int.cast_zero, zero_mul, sub_zero]
      rw [abs_of_nonneg (abs_nonneg _)]; linarith only [hlo]
    · rw [hsgn]
      split_ifs
      · have := Mathri.NoFma.hdist32 x hx (-j) (by omega)
        push_cast at this; rw [neg_mul] at this; linarith only [this]
      · have := Mathri.NoFma.hdist32 x hx j hj; linarith only [this]
  · rw [hsgn]
    split_ifs
    · have := Mathri.NoFma.hdistCos32 x hx (-K) (by omega)
      rw [show (((-K : ℤ)) : ℝ) * (Real.pi / 2) = -((K : ℝ) * (Real.pi / 2)) by push_cast; ring]
        at this
      exact this
    · exact Mathri.NoFma.hdistCos32 x hx K hK

/-- **`tan x` from the reduction.** -/
theorem tcp_tan_eq (x : ℝ) (K : ℤ) :
    Real.tan x = (if x < 0 then -1 else 1) *
      (if K % 2 = 1 then -(Real.cos (Real.pi / 2 * (2 * |x| / Real.pi - K)) /
          Real.sin (Real.pi / 2 * (2 * |x| / Real.pi - K)))
        else Real.sin (Real.pi / 2 * (2 * |x| / Real.pi - K)) /
          Real.cos (Real.pi / 2 * (2 * |x| / Real.pi - K))) := by
  have hp := Real.pi_pos
  set b := Real.pi / 2 * (2 * |x| / Real.pi - K) with hb
  have hab : |x| = b + K * (Real.pi / 2) := by rw [hb]; field_simp; ring
  have ht : Real.tan |x| = if K % 2 = 1 then -(Real.cos b / Real.sin b)
      else Real.sin b / Real.cos b := by
    rw [hab]
    split_ifs with hK
    · obtain ⟨j, rfl⟩ : ∃ j, K = 2 * j + 1 := ⟨K / 2, by omega⟩
      have e : b + ((2 * j + 1 : ℤ) : ℝ) * (Real.pi / 2) = (b + Real.pi / 2) + j * Real.pi := by
        push_cast; ring
      rw [e, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two,
        Real.cos_add_pi_div_two, div_neg]
    · obtain ⟨j, rfl⟩ : ∃ j, K = 2 * j := ⟨K / 2, by omega⟩
      have e : b + ((2 * j : ℤ) : ℝ) * (Real.pi / 2) = b + j * Real.pi := by push_cast; ring
      rw [e, Real.tan_add_int_mul_pi, Real.tan_eq_sin_div_cos]
  have hx' : Real.tan x = (if x < 0 then -1 else 1) * Real.tan |x| := by
    split_ifs with h
    · rw [abs_of_neg h, Real.tan_neg]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  rw [hx', ht]

/-! ## The reduction, either path -/

/-- **The reduction**: the kernel is the tail on some `u` and `n` (and the sign word of `x`), with
`u` near `W = 2|x|/π - K`, and the bit 0 of `n` the parity of `K`. -/
theorem tcpRed_out (m : Mode) (W : TcpWords) (hl0 : W.T0.length = 256)
    (hl1 : W.T1.length = 256) (hl2 : W.T2.length = 256) (hl3 : W.T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 →
      crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    ∃ (K : ℤ) (u : Binary64) (n : BitVec 32),
      tcpKerM m W x = tcpTailM m W.cs u n (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) ∧
      Fin64 u ∧ |(2 * |F32.val x| / Real.pi - K)| ≤ 65 / 128 + 1 / 2 ^ 56 ∧
      |val u - (2 * |F32.val x| / Real.pi - K)| ≤
        (3 / 2 ^ 52 + 1 / 2 ^ 68) * |(2 * |F32.val x| / Real.pi - K)| + 1 / 2 ^ 88 ∧
      (n &&& 1#32 = 1#32 ↔ K % 2 = 1) := by
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  have hw := F32.bits32_lt x
  have hab : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hbig : (BitVec.ofNat 32 wcpBig).toNat = 0x49800000 := rfl
  have hc := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
  have hwa : F32.wordAbs32 0x49800000 = 2 ^ 20 := by unfold F32.wordAbs32; norm_num
  rw [hwa] at hc
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000
  · -- the fast path
    have hlt := hc.1 hb
    obtain ⟨K, hpar, hfu, hUb, herr⟩ := tcpRedM_spec m hx hlo hlt
    refine ⟨K, (tcpRedM m x).1, (tcpRedM m x).2.setWidth 32, ?_, hfu,
      hUb.trans (by norm_num), herr.trans (by unfold u; norm_num), ?_⟩
    · unfold tcpKerM
      have hcond : (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat := by
        rw [hab, hbig]; exact hb
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hcond h
    · rw [and_one, BitVec.toNat_setWidth]
      omega
  · -- the Payne–Hanek path
    have hge : 2 ^ 20 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x49800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨N, hpar, hfu, hUb, herr⟩ := tcpPHM_spec m Mathri.Real.piLo270_lt
      Mathri.Real.lt_piHi270 hl0 hl1 hl2 hl3 hrows hx hge
    rw [← hux] at hpar
    refine ⟨N, (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).1,
      (tcpPHU m (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).2, ?_, hfu, hUb, herr.trans ?_, ?_⟩
    · unfold tcpKerM
      have hcond : ¬ (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat := by
        rw [hab, hbig]; exact hb
      dsimp only
      split_ifs with h
      · exact absurd h hcond
      · rfl
    · have := abs_nonneg (2 * |F32.val x| / Real.pi - N)
      have e : 6 * u = 3 / 2 ^ 52 := by unfold u; norm_num
      rw [e]; nlinarith
    · rw [and_one]; omega

/-- The checks of the kernel's words, beside the instance's: the tables of the Payne–Hanek
reduction, the coefficients `cq` of `Ps`, those `pc` of `Pc` and the pieces `b :: rest`
(`tcpTail_err`). -/
structure TcpKerOK (W : TcpWords) (cq pc : List ℚ) (a : TcpAcc) (b : ℚ) (rest : List ℚ) : Prop where
  l0 : W.T0.length = 256
  l1 : W.T1.length = 256
  l2 : W.T2.length = 256
  l3 : W.T3.length = 256
  rows : ∀ b, 147 ≤ b → b ≤ 254 →
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true
  dec : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ))
    (W.cs.map fun w => ExecFloat.Binary.ofNatBits w) cq
  decc : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ))
    (tcpPC.map fun w => ExecFloat.Binary.ofNatBits w) pc
  pi : |Real.pi / 2 - a.p| ≤ a.ep
  poly : ∀ S : ℝ, 0 ≤ S → S ≤ (tcpB : ℝ) ^ 2 →
    |scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor a.p a.N S| ≤ a.d0 + a.d1 * S
  polyc : ∀ S : ℝ, 0 ≤ S → S ≤ (tcpB : ℝ) ^ 2 →
    |scpHornR S (pc.map (fun c : ℚ => (c : ℝ))) - tcpTaylorC a.p a.Nc S| ≤ a.dc
  restNe : rest ≠ []
  pieces : tcpPiecesOK cq pc a (b :: rest) = true
  b0 : b = 0
  last : tcpB ^ 2 ≤ (b :: rest).getLast (by simp)

/-- **The kernel against `tan x`**, for a finite `x` with `|x| ≥ 2^-12`, in any mode. -/
theorem tcpKer_spec {W : TcpWords} {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpKerOK W cq pc a b rest) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (tcpKerM m W x) ∧
      |val (tcpKerM m W x) - Real.tan (F32.val x)| ≤
        (1 / 2 ^ 47 - 1 / 2 ^ 60) * |Real.tan (F32.val x)| + 2 * η ∧
      1 / 2 ^ 32 ≤ |Real.tan (F32.val x)| ∧ |Real.tan (F32.val x)| ≤ 2 ^ 31 := by
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨K, u, n, heq, hfu, hUb, herr, hn⟩ :=
    tcpRed_out m W h.l0 h.l1 h.l2 h.l3 h.rows hx hlo
  set Wr := 2 * |F32.val x| / Real.pi - K with hWr
  have hub : |val u| ≤ tcpB := by
    have := abs_sub_abs_le_abs_sub (val u) Wr
    have h2 : (3 / 2 ^ 52 + 1 / 2 ^ 68 : ℝ) * |Wr| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * (65 / 128 + 1 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left hUb (by norm_num)
    unfold tcpB; push_cast
    linarith only [this, h2, herr, hUb]
  have hWlo := tcpW_lo hx hlo K
  obtain ⟨hqf, hqe⟩ := tcpTail_err m _ _ h.dec _ _ h.decc a h.pi h.poly h.polyc b rest h.restNe
    h.pieces h.b0 h.last hfu hub hUb hWlo herr (K % 2 = 1)
  simp only [decide_eq_true_eq] at hqf hqe
  have ht := tcp_tan_eq (F32.val x) K
  rw [← hWr] at ht
  set Sb := Real.sin (Real.pi / 2 * Wr)
  set Cb := Real.cos (Real.pi / 2 * Wr)
  set Q := if K % 2 = 1 then Cb / Sb else Sb / Cb with hQ
  have hsign : Real.tan (F32.val x) = (if F32.val x < 0 then -1 else 1) *
      (if K % 2 = 1 then -1 else 1) * Q := by
    rw [ht, hQ]; split_ifs <;> ring
  -- 2^-32 ≤ |Q| ≤ 2^31
  have hsb := tcp_sin_lo hUb
  have hcb := tcp_cos_lo hUb
  have hs1 := Real.abs_sin_le_one (Real.pi / 2 * Wr)
  have hc1 := Real.cos_le_one (Real.pi / 2 * Wr)
  have hsb' : 1 / 2 ^ 31 ≤ |Sb| := by
    have : 893 / 1000 * (1 / 2 ^ 30) ≤ 893 / 1000 * (Real.pi / 2 * |Wr|) :=
      mul_le_mul_of_nonneg_left hWlo (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 31 ≤ 893 / 1000 * (1 / 2 ^ 30) := by norm_num
    linarith only [this, h2, hsb]
  have hCb0 : 0 < Cb := by linarith only [hcb]
  have hSb0 : 0 < |Sb| := by linarith only [hsb']
  have hQhi : |Q| ≤ 2 ^ 31 := by
    rw [hQ]
    split_ifs
    · rw [abs_div, abs_of_pos hCb0, div_le_iff₀ hSb0]
      have : (2 : ℝ) ^ 31 * (1 / 2 ^ 31) ≤ 2 ^ 31 * |Sb| :=
        mul_le_mul_of_nonneg_left hsb' (by norm_num)
      linarith only [this, hc1]
    · rw [abs_div, abs_of_pos hCb0, div_le_iff₀ hCb0]
      have : (2 : ℝ) ^ 31 * (68 / 100) ≤ 2 ^ 31 * Cb := mul_le_mul_of_nonneg_left hcb (by norm_num)
      linarith only [this, hs1]
  have hQlo : 1 / 2 ^ 32 ≤ |Q| := by
    rw [hQ]
    split_ifs
    · rw [abs_div, abs_of_pos hCb0, le_div_iff₀ hSb0]
      have : (1 : ℝ) / 2 ^ 32 * |Sb| ≤ 1 / 2 ^ 32 * 1 := mul_le_mul_of_nonneg_left hs1 (by norm_num)
      linarith only [this, hcb]
    · rw [abs_div, abs_of_pos hCb0, le_div_iff₀ hCb0]
      have : (1 : ℝ) / 2 ^ 32 * Cb ≤ 1 / 2 ^ 32 * 1 := mul_le_mul_of_nonneg_left hc1 (by norm_num)
      linarith only [this, hsb']
  have hsabs : ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → |s * t * Q| = |Q| := by
    intro s t hs ht'
    rcases hs with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp
  have hs1 : ((if F32.val x < 0 then -1 else 1 : ℝ) = 1 ∨ (if F32.val x < 0 then -1 else 1 : ℝ) = -1) := by
    split_ifs <;> simp
  have hs2 : ((if K % 2 = 1 then -1 else 1 : ℝ) = 1 ∨ (if K % 2 = 1 then -1 else 1 : ℝ) = -1) := by
    split_ifs <;> simp
  have habsT : |Real.tan (F32.val x)| = |Q| := by rw [hsign]; exact hsabs _ _ hs1 hs2
  refine (fun (H : Fin64 (tcpKerM m W x) ∧ |val (tcpKerM m W x) - Real.tan (F32.val x)| ≤
      (1 / 2 ^ 47 - 1 / 2 ^ 60) * |Real.tan (F32.val x)| + 2 * η) =>
      ⟨H.1, H.2, habsT ▸ hQlo, habsT ▸ hQhi⟩) ?_
  rw [heq, habsT, hsign]
  -- the sign word
  obtain ⟨hs01, hs0⟩ := scpSgn_spec false hx h0
  simp only [scpSgn, Bool.false_eq_true, ite_false, false_or] at hs01 hs0
  unfold tcpTailM
  dsimp only
  have hodd : (n &&& 1#32 = 1#32) = (K % 2 = 1) := propext hn
  simp only [hodd]
  set y := ExecFloat.Binary.div (if K % 2 = 1 then
      scpEstM m (ExecFloat.Binary.mul u u m) (tcpPC.map fun w => ExecFloat.Binary.ofNatBits w)
      else ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m)
        (W.cs.map fun w => ExecFloat.Binary.ofNatBits w)) m)
    (if K % 2 = 1 then ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m)
        (W.cs.map fun w => ExecFloat.Binary.ofNatBits w)) m
      else scpEstM m (ExecFloat.Binary.mul u u m)
        (tcpPC.map fun w => ExecFloat.Binary.ofNatBits w)) m with hy
  set σ : ℝ := (if F32.val x < 0 then -1 else 1 : ℝ) * (if K % 2 = 1 then -1 else 1) with hσ
  have hneg : ((n ^^^ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31)) &&& 1#32 = 1#32) ↔
      σ = -1 := by
    rw [xor_bit _ _ hs01, hodd, hσ]
    by_cases hxn : F32.val x < 0
    · have : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 0#32) :=
        fun h' => absurd (hs0.1 h') (not_lt.2 hxn.le)
      by_cases hK : K % 2 = 1 <;> simp only [hK, hxn, this, ↓reduceIte] <;> norm_num
    · have : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 0#32 :=
        hs0.2 (lt_of_le_of_ne (not_lt.1 hxn) (Ne.symm h0))
      by_cases hK : K % 2 = 1 <;> simp only [hK, hxn, this, ↓reduceIte] <;> norm_num
  have hqe' : |val y - Q| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |Q| + 2 * η := by
    rw [hy, hQ]
    exact hqe
  have hprod : σ = 1 ∨ σ = -1 := by
    rw [hσ]; rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  by_cases hb : (n ^^^ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31)) &&& 1#32 = 1#32
  · simp only [hb, ↓reduceIte]
    rw [hneg.1 hb]
    refine ⟨neg_fin hqf, ?_⟩
    rw [val_neg hqf, show ∀ p q : ℝ, -p - -1 * q = -(p - q) from fun p q => by ring, abs_neg]
    exact hqe'
  · simp only [hb, ↓reduceIte]
    rw [hprod.resolve_right (fun h' => hb (hneg.2 h')), one_mul]
    exact ⟨hqf, hqe'⟩

end Mathri.Tan
