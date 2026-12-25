/-
The logarithm of a binary64 (`Mathri.Lgamma.lnW`) as a word program (`gLn`): `pow`'s accurate
logarithm (`Mathri.Log2.gRed`, `Mathri.Pow.gPLog`: `S1` and `S2` in 11 limbs), their difference
by sign and magnitude, cut to `2^-192` and times `⌊log 2·2^256⌋`. It is called as the C function
`lg_log` (`gLnC`), on the word `W` that the binary64 `log2` passes (`l64AccW`).
-/
module

public import Mathri.Lgamma.F64.CR.LinHor
import Mathri.Lgamma.F64.CR.AccConsts

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow
open Mathri.Log2 (l64AccRed l64AccRed_bounds l64W gRed gRed_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What `gLn` needs of the data and of the word `W`. -/
def LnPre (D : PAccData) (W : ℕ) : Prop :=
  W < 2 ^ 64 ∧ (l64W ((l64AccRed W).2.2 * D.Rn.getD (l64AccRed W).2.1 0)).1 ≤ 2 ^ 120

/-- `lnW D W` from the word `w` of `W`. -/
def gLn (c : ℕ × ℕ × ℕ) (D : PAccData) (w : ℕ) : Gen (List ℕ) := do
  let r ⇐ Gen.noted "log v * 2^192 for the binary64 v > 0 in the word w, signed, 8 limbs." <|
    Gen.noted "Table reduction of v, as in pow's accurate logarithm." <|
    gRed w
  let k ⇐ Gen.noted "two 352-bit sums S1, S2; their difference is log2 v in fixed point" <|
    gPLogG (fun _ _ neg a => gHorNC neg a D.C) D r.1 r.2.1 r.2.2
  let d1 ⇐ Gen.noted "\n|S1 - S2|: subtract both ways and select; ge = 1 if S2 <= S1" <|
    subLimbs c.1 c.2.1 k.1 k.2.1
  let d2 ⇐ subLimbs c.1 c.2.1 k.2.1 k.1
  let ge := d1.getD 11 0
  let m ⇐ selLimbs ge (d1.take 11) (d2.take 11)
  let neg ⇐ Gen.emit (.xor ge c.2.1)
  let L ⇐ Gen.noted "\ntimes ln 2: drop 128 bits, multiply by floor(ln 2" <|
    Gen.noted "* 2^256), keep the top, then sign" <|
    constLimbs ln2W.toNat 8
  let Q ⇐ mulLimbs c.1 (m.drop 4) L
  gCneg c neg ((Q.drop 8).take 7 ++ [c.2.2])

private theorem ln2W_bounds : 0 ≤ ln2W ∧ ln2W < 2 ^ 256 := by
  unfold ln2W
  constructor <;> decide +kernel

/-- `lnW` from the sign and magnitude of `S1 - S2`. -/
private theorem lnW_eq (D : PAccData) (W : ℕ) (S1 S2 : ℕ) (h : paLog D W = (S1, S2)) :
    lnW D W = if S2 ≤ S1 then (((S1 - S2) / 2 ^ 128 * ln2W.toNat / 2 ^ 256 : ℕ) : ℤ)
      else -(((S2 - S1) / 2 ^ 128 * ln2W.toNat / 2 ^ 256 : ℕ) : ℤ) := by
  have hl := ln2W_bounds.1
  have key : ∀ n : ℕ, (((n : ℤ).tdiv (2 ^ 128)) * ln2W).tdiv (2 ^ 256) =
      ((n / 2 ^ 128 * ln2W.toNat / 2 ^ 256 : ℕ) : ℤ) := by
    intro n
    have e1 : (n : ℤ).tdiv (2 ^ 128) = ((n / 2 ^ 128 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by positivity), Int.natCast_ediv]; rfl
    have e2 : ln2W = (ln2W.toNat : ℤ) := (Int.toNat_of_nonneg hl).symm
    rw [e1]
    conv_lhs => rw [e2]
    rw [← Int.natCast_mul, Int.tdiv_eq_ediv_of_nonneg (by positivity),
      Int.natCast_ediv (n / 2 ^ 128 * ln2W.toNat)]
    rfl
  unfold lnW
  rw [h]
  dsimp only
  split_ifs with hs
  · rw [← Int.ofNat_sub hs, key]
  · have e : (S1 : ℤ) - S2 = -(((S2 - S1 : ℕ)) : ℤ) := by omega
    rw [e, Int.neg_tdiv, neg_mul, Int.neg_tdiv, key]

private theorem cut_lt {S L : ℕ} (h : S < 2 ^ 352) (hL : L < 2 ^ 256) :
    S / 2 ^ 128 * L / 2 ^ 256 < 2 ^ 224 := by
  have h1 : S / 2 ^ 128 < 2 ^ 224 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128), ← Nat.pow_add]; exact h
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)]
  exact Nat.mul_lt_mul_of_lt_of_lt h1 hL

private theorem ln2W_nat : ln2W.toNat < 2 ^ 256 := by
  have := ln2W_bounds; omega

theorem lnW_lt (D : PAccData) (W : ℕ) (h1 : (paLog D W).1 < 2 ^ 352)
    (h2 : (paLog D W).2 < 2 ^ 352) : (lnW D W).natAbs < 2 ^ 224 := by
  have e := lnW_eq D W (paLog D W).1 (paLog D W).2 rfl
  have hL := ln2W_nat
  generalize (paLog D W).1 = S1 at h1 e
  generalize (paLog D W).2 = S2 at h2 e
  generalize ln2W.toNat = L at e hL
  have a := cut_lt (S := S1 - S2) (lt_of_le_of_lt (Nat.sub_le _ _) h1) hL
  have b := cut_lt (S := S2 - S1) (lt_of_le_of_lt (Nat.sub_le _ _) h2) hL
  rw [e]
  split_ifs
  · rw [Int.natAbs_natCast]; exact a
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact b

theorem gLn_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {D : PAccData} (hL : paLinOK D = true) {w W : ℕ}
    (hW : LnPre D W) :
    Spec ρ₀ (gLn c D w) (fun vs => Cst vs c ∧ Has vs w (ow W))
      (fun o vs => SV vs o (lnW D W)) := by
  obtain ⟨hW64, ha⟩ := hW
  have hL' := hL
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hL'
  have hT := hL'.1.1.1.1
  have hH := hL'.1.1.1.2
  have hHL := hL'.1.1.2
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds W
  unfold gLn
  refine Spec.start fun vs0 ⟨hc, hw⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW64) (fun vs hv => hw.mono hv) fun r vs1 e1 ⟨r1, r2, r3⟩ => ?_
  refine Spec.gen_step (gPLogG_spec ρ₀ (hor := fun _ _ neg a => gHorNC neg a D.C)
      (fun _ _ _ _ a h4 => gHorNC_spec ρ₀ a h4 D.C hH hHL)
      (fun i hi => (hT i hi).1) (fun i hi => (hT i hi).2) hK hJ hZ ha)
    (fun vs hv => ⟨r1.mono hv, r2.mono hv, r3.mono hv⟩)
    fun k vs2 e2 ⟨k1, k2, k3, k4, k5, k6, _, _⟩ => ?_
  have hS1 : LV vs2 k.1 11 (paLog D W).1 := ⟨k1, k2, by rw [k3, paLog_S]⟩
  have hS2 : LV vs2 k.2.1 11 (paLog D W).2 := ⟨k4, k5, by rw [k6, paLog_S]⟩
  set S1 := (paLog D W).1 with hS1d
  set S2 := (paLog D W).2 with hS2d
  have b1 : S1 < 2 ^ 352 := hS1.lt
  have b2 : S2 < 2 ^ 352 := hS2.lt
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (x := k.1) (y := k.2.1) (n := 11))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS1.mono hv, hS2.mono hv⟩) fun d1 vs3 e3 hd1 => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (x := k.2.1) (y := k.1) (n := 11))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS2.mono (by ext_tac), hS1.mono (by ext_tac)⟩)
    fun d2 vs4 e4 hd2 => ?_
  have hge : Has vs4 (d1.getD 11 0) (ow (if S2 ≤ S1 then 1 else 0)) := by
    have h := (hd1.limb (k := 11) (by norm_num)).mono e4
    refine ⟨h.1, h.2.trans (congrArg ow ?_)⟩
    rw [show 32 * 11 = 352 by norm_num]
    split_ifs <;> omega
  set mag := if S2 ≤ S1 then S1 - S2 else S2 - S1 with hmag
  have hmag352 : mag < 2 ^ 352 := by rw [hmag]; split_ifs <;> omega
  have m1 := LV.takeMod hd1 11 (by omega)
  have m2 := LV.takeMod hd2 11 (by omega)
  refine Spec.gen_step (gSel_spec ρ₀ (s := d1.getD 11 0) (w := ow (if S2 ≤ S1 then 1 else 0))
      (x := d1.take 11) (y := d2.take 11) (n := 11))
    (fun vs hv => ⟨hge.mono hv, m1.mono (by ext_tac), m2.mono hv⟩) fun m vs5 e5 hm => ?_
  have hm' : LV vs5 m 11 mag := by
    refine hm.eq ?_
    rw [hmag, show 32 * 11 = 352 by norm_num]
    by_cases h : S2 ≤ S1
    · have e : (ow (if S2 ≤ S1 then 1 else 0)).toNat = 1 := by rw [ite_eq_left h]; rfl
      rw [e, ite_eq_left Nat.one_pos, ite_eq_left h]
      omega
    · have e : (ow (if S2 ≤ S1 then 1 else 0)).toNat = 0 := by rw [ite_eq_right h]; rfl
      rw [e, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right h]
      omega
  have h1w : Has vs0 c.2.1 (ow 1) := hc.2.1
  refine Spec.emit_step (w := ow (if decide (¬ S2 ≤ S1) then 1 else 0))
    (fun vs hv => by
      rw [sem_xor (hge.mono (by ext_tac)) (h1w.mono (by ext_tac))]
      by_cases h : S2 ≤ S1 <;> simp [h]) fun neg vs6 e6 hneg => ?_
  have hl2 : ln2W.toNat < 2 ^ (32 * 8) := ln2W_nat
  refine Spec.gen_step (gConst_spec ρ₀ (c := ln2W.toNat) (n := 8) hl2) (fun _ _ => trivial)
    fun L vs7 e7 hLv => ?_
  have hmd := LV.dropDiv hm' 4
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := m.drop 4) (b := L) (na := 11 - 4) (nb := 8)
      (va := mag / 2 ^ (32 * 4)) (vb := ln2W.toNat) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hmd.mono (by ext_tac), hLv.mono hv⟩) fun Q vs8 e8 hQ => ?_
  set R := mag / 2 ^ 128 * ln2W.toNat / 2 ^ 256 with hR
  have hRlt : R < 2 ^ 224 := cut_lt hmag352 ln2W_nat
  have hD := LV.takeMod (LV.dropDiv hQ 8) 7 (by norm_num)
  have hD' : LV vs8 ((Q.drop 8).take 7) 7 R := by
    refine hD.eq ?_
    rw [show 32 * 4 = 128 by norm_num, show 32 * 8 = 256 by norm_num, ← hR]
    exact Nat.mod_eq_of_lt (by rwa [show 32 * 7 = 224 by norm_num])
  have hz : Has vs8 c.2.2 0 := hc.2.2.mono (by ext_tac)
  have hP : LV vs8 ((Q.drop 8).take 7 ++ [c.2.2]) 8 R := (hD'.pad hz 1).eq rfl
  refine Spec.last (gCneg_mag_spec ρ₀ (c := c) (s := neg) (b := decide (¬ S2 ≤ S1)) (n := R)
      (lt_trans hRlt (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hneg.mono (by ext_tac), hP.mono hv⟩) fun o vs _ h => h.eq
        ?_
  rw [lnW_eq D W S1 S2 rfl]
  by_cases h : S2 ≤ S1
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hR, hmag]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte, hR, hmag]

/-- The logarithm as the C function `lg_log`. -/
def gLnC (D : PAccData) (w : ℕ) : Gen (List ℕ) :=
  Gen.call "lg_log" .dontCare 1
    (do
      let c ⇐ gCst
      gLn c D 0) [w] (params := ["w"])

theorem gLnC_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true) {w W : ℕ}
    (hW : LnPre D W) (hb : |lnW D W| < 2 ^ 255) :
    Spec ρ₀ (gLnC D w) (fun vs => Has vs w (ow W)) (fun o vs => SV vs o (lnW D W)) := by
  unfold gLnC
  have hbody : Spec (Γ₀ := []) .nil (do
      let c ← gCst
      gLn c D 0) (fun vs => Has vs 0 (ow W)) (fun r vs => SV vs r (lnW D W)) := by
    refine Spec.start fun vs0 h0 => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    exact Spec.last (gLn_spec (Γ₀ := []) .nil (c := c) hL hW)
      (fun vs hx => ⟨hc.mono hx, h0.mono (by ext_tac)⟩) fun _ _ _ h => h
  refine Spec.intro fun vs0 h0 => ?_
  refine Spec.conseq ((Spec.call (ρ₀ := ρ₀) (name := "lg_log") (hint := .dontCare) (args := [w])
      (n := 1) hbody rfl).frame (ext_stable vs0)) (fun vs h => ?_) (fun r vs h => ?_)
  · subst h
    refine ⟨⟨fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact h0.1, ?_⟩,
      [], by simp⟩
    refine ⟨by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
    exact h0.2
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨⟨hq1, hq2, hq3⟩, _⟩, hrl, hrk⟩, -⟩ := h
    exact ⟨⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2],
      by rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3]⟩, hb⟩

end Mathri.Lgamma
