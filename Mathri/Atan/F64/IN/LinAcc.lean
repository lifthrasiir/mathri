/-
The accurate path of the binary64 `acos_in` as a straight-line word program (`gAcosIn`): `cr`'s
program (`Mathri.Atan.gAcos`) with the truncating output `gArcOutZ` (`Mathri.Atan.gArcOut` on
`Mathri.Log2.gOutZ`), printed as the cold C function `acos_accurate_in`. On every word `acos_in`
passes it, it gives the word `acosAccIn D w` (`acosAccInF_spec`).
-/
module

import Mathri.Atan.F64.CR.LinAsin
public import Mathri.Atan.F64.CR.LinOut
public import Mathri.Atan.F64.CR.AccCall
public import Mathri.Atan.F64.CR.LinPreSin
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.Atan.F64.IN.AccOut

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The truncating output -/

theorem arcOutZ_lt {V : ℕ} (hlo : 2 ^ 134 ≤ V) (hhi : V < 2 ^ 192) (s : Bool) : arcOutZ V s < 2 ^ 64 := by
  unfold arcOutZ
  split_ifs with h
  · have := (Mathri.Log2.c64BitsZ_spec (N := V * 2 ^ 33) (by norm_num at hlo ⊢; omega)
      (by norm_num at hhi ⊢; omega) s (k := 1) (by norm_num)).1
    simpa only [one_mul] using this
  · have := (Mathri.Log2.c64BitsZ_spec (N := V * 2 ^ 34) (by norm_num at hlo ⊢; omega)
      (by norm_num [aF] at h ⊢; omega) s (k := 0) (by norm_num)).1
    simpa only [zero_mul, add_zero] using this

/-- The truncating output word, from the 6 limbs of `V` and the word `sg` of the sign. -/
def gArcOutZ (c : ℕ × ℕ × ℕ) (V : List ℕ) (sg : ℕ) : Gen ℕ := do
  let big ⇐ Gen.noted "Truncated output: c = V/2^190 rounded toward zero to binary64, with" <|
            Gen.noted "the sign sg; V is a fixed-point number in six 32-bit limbs, 2^134 <=" <|
            Gen.noted "V < 2^192. big: bit 191 of V, the value is 2 or more."
    (Gen.emit (.shr (V.getD 5 0) 31))
  let c31 ⇐ Gen.noted "Shift V into the fixed window of the rounding: N = V*2^33 if big," <|
            Gen.noted "else V*2^34." (Gen.emit (.const (ow 31)))
  let c30 ⇐ Gen.emit (.const (ow 30))
  let r ⇐ Gen.emit (.sel big c31 c30)
  let N ⇐ shrWin c.1 r ([c.2.2, c.2.2] ++ V ++ [c.2.2])
  let bits ⇐ Gen.noted "Truncate N to the word of a binary64; if big, its exponent is one higher."
    (Mathri.Log2.gOutZ N sg)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let inc ⇐ Gen.emit (.sel big c52 c.2.2)
  Gen.emit (.add bits inc)

/-- **The truncating output as a word program.** -/
theorem gArcOutZ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {V : List ℕ} {sg Vv : ℕ} (s : Bool)
    (hlo : 2 ^ 134 ≤ Vv) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (gArcOutZ c V sg) (fun vs => Cst vs c ∧ LV vs V 6 Vv ∧ Has vs sg (if s then 1 else 0))
      (fun o vs => Has vs o (ow (arcOutZ Vv s))) := by
  unfold gArcOutZ
  refine Spec.start fun vs0 ⟨hc, hV, hsg⟩ => ?_
  set b := decide (2 * aF ≤ Vv) with hb
  refine Spec.emit_step (w := ow (if b then 1 else 0))
    (fun vs hv => by
      rw [sem_shr ((hV.limb (by norm_num)).mono hv), ow_shr (by omega), out_big hhi, hb]
      by_cases h : 2 * aF ≤ Vv <;> simp [h]) fun big vs1 e1 hbig => ?_
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs2 e2 hc31 => ?_
  refine Spec.emit_step (w := ow 30) (fun _ _ => rfl) fun c30 vs3 e3 hc30 => ?_
  refine Spec.emit_step (w := ow (if b then 31 else 30))
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc31.mono (by ext_tac)) (hc30.mono hv), sel01]
      cases b <;> rfl) fun r vs4 e4 hr => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs4 by ext_tac)
  have hsrc : LV vs4 ([c.2.2, c.2.2] ++ V ++ [c.2.2]) (2 + 6 + 1) (Vv * 2 ^ 64) := by
    have h1 : LV vs4 [c.2.2, c.2.2] 2 0 := LV.zeros hz 2
    refine ((h1.append (hV.mono (by ext_tac))).pad hz 1).eq ?_
    ring
  have hK : (ow (if b then 31 else 30)).toNat = if b then 31 else 30 := by cases b <;> rfl
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := c.1) (k := r) hK (by split <;> omega) _)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hr.mono hv, Limbs.mono hsrc.1 hv⟩) fun N vs5 e5 hN => ?_
  obtain ⟨hN1, hN2, hN3⟩ := hN
  rw [hsrc.2.1, lval_mono hsrc.1 e5, hsrc.2.2] at hN3
  rw [hsrc.2.1] at hN2
  set Nv := if b then Vv * 2 ^ 33 else Vv * 2 ^ 34 with hNv
  have hNe : Vv * 2 ^ 64 / 2 ^ (if b then 31 else 30) % 2 ^ (32 * (2 + 6 + 1 - 1)) = Nv := by
    rw [hNv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 34 * 2 ^ 30 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
    · simp only [↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 33 * 2 ^ 31 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
  rw [hNe] at hN3
  have hNlo : 2 ^ 162 ≤ Nv := by rw [hNv]; split_ifs <;> norm_num at hlo ⊢ <;> omega
  have hNhi : Nv < 2 ^ 225 := by
    rw [hNv, hb]
    by_cases h : 2 * aF ≤ Vv
    · simp only [h, decide_true, ↓reduceIte]; norm_num at hhi ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; norm_num [aF] at h ⊢; omega
  refine Spec.gen_step (Mathri.Log2.gOutZ_spec ρ₀ (by simpa using hN2) hNlo hNhi (sb := s))
    (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN3], hsg.mono (by ext_tac)⟩)
    fun bits vs6 e6 hbits => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs7 e7 hc52 => ?_
  refine Spec.emit_step (w := if b then ow (2 ^ 52) else 0)
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc52.mono hv) (hc.2.2.mono (by ext_tac)), sel01])
    fun inc vs8 e8 hinc => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (hbits.mono (by ext_tac)) (hinc.mono hv), trivial⟩) fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  unfold arcOutZ
  rw [hNv, hb]
  by_cases h : 2 * aF ≤ Vv
  · simp only [h, decide_true, ↓reduceIte]; exact ow_add _ _
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact BitVec.add_zero _

/-! ## `acos` -/

/-- The accurate path of `acos_in`, from the word `xb` of `w`: `gAcos` with `gArcOutZ`. -/
def gAcosIn (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of acos_in: acos x as V/2^190, truncated to binary64. r" <|
          Gen.noted "holds constants, whether |x| < 1/sqrt(2), the sign of x, and theta =" <|
          Gen.noted "asin|x| in that case, acos|x| otherwise." (gSinTh D xb)
  let c := r.1
  let P ⇐ Gen.noted "\nQuadrant: acos x is pi/2 + theta or pi - theta (x < 0), pi/2 - theta or" <|
          Gen.noted "theta (x >= 0), for |x| below or above 1/sqrt(2). Compute all" <|
          Gen.noted "candidates (P: pi/2, P2: pi) and select." (constLimbs D.PI2 7)
  let P2 ⇐ constLimbs (2 * D.PI2) 7
  let a ⇐ gAdd c P r.2.2.2
  let b ⇐ gSubSat c P2 r.2.2.2
  let d ⇐ gSubSat c P r.2.2.2
  let ng ⇐ selLimbs r.2.1 a (b ++ [c.2.2])
  let ps ⇐ selLimbs r.2.1 (d ++ [c.2.2]) (r.2.2.2 ++ [c.2.2])
  let V ⇐ selLimbs r.2.2.1 ng ps
  gArcOutZ c (V.take 6) c.2.2

private theorem gAcosIn_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : ArcPreAcos D w) :
    Spec ρ₀ (gAcosIn D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (acosAccIn D w))) := by
  unfold gAcosIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gSinTh_spec ρ₀ hD hw hP.1) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hc, hlt, hsg, hth⟩ => ?_
  have hpi := ArcLinOK.pi hD
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7) (lt_of_lt_of_le hpi (by norm_num)))
    (fun _ _ => trivial) fun P vs2 e2 hPI => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * D.PI2) (n := 7) (by norm_num at hpi ⊢; omega))
    (fun _ _ => trivial) fun P2 vs3 e3 hP2 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun a vs4 e4 ha => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP2.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun b vs5 e5 hb => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun d vs6 e6 hd => ?_
  have hz := hc.2.2.mono (show Ext vs1 vs6 by ext_tac)
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), ha.mono (by ext_tac), ((hb.mono (by ext_tac)).pad hz 1).mono hv⟩)
    fun ng vs7 e7 hng => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), (hd.pad hz 1).mono (by ext_tac),
      ((hth.mono (by ext_tac)).pad hz 1).mono (by ext_tac)⟩) fun ps vs8 e8 hps => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.2.1))
    (fun vs hv => ⟨hsg.mono (by ext_tac), hng.mono (by ext_tac), hps.mono hv⟩) fun V vs9 e9 hV => ?_
  rw [sel01, sel01, sel01'] at hV
  rw [show (if arcS w then (if decide (w % 2 ^ 63 < wISq2N) then D.PI2 + arcSinTheta D w
      else 2 * D.PI2 - arcSinTheta D w) else (if decide (w % 2 ^ 63 < wISq2N) then
      D.PI2 - arcSinTheta D w else arcSinTheta D w)) = acosV D w by
    unfold acosV; by_cases h : w % 2 ^ 63 < wISq2N <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.2 (by norm_num))
  exact Spec.last (gArcOutZ_spec ρ₀ (c := r.1) false hP.2.1 hP.2.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hc.2.2.mono (by ext_tac)⟩) fun o vs _ h => h

/-- The accurate path of `acos_in` on the input word `inp 0`. -/
def gAcosInX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcosIn D x

/-- The accurate path of `acos_in` as MathriIR, on the word on top of the context. -/
def acosAccInIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAcosInX D 0).1 (gAcosInX D 0).2

private theorem acosAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAcos D w.toNat) :
    (acosAccInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (acosAccIn D w.toNat) :=
  prog_eval pool ρ hw (arcOutZ_lt hP.2.1 hP.2.2 _) fun _ => gAcosIn_spec ρ hD w.isLt hP

/-- What the body of `acos_accurate_in` computes, as a function of the word. -/
def acosAccInF (D : ArcAccData) (w : BitVec 64) : Binary64 :=
  (acosAccInIR D [.u64]).evalP a64Pool (.cons w .nil)

/-- **The accurate path of `acos_in` as a program encloses `acos x`** (axiom
`Mathri.TMD.acos_in_tmd`), for `2^-55 ≤ |x| < 1`. -/
theorem acosAccInF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (acosAccInF D (bits64 x)) ∧
      Encl (endsSF (acosAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acosAccInF D (bits64 x))))).1
        (endsSF (acosAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acosAccInF D (bits64 x))))).2
        (Real.arccos (val x)) := by
  have h := acosAccInIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x))
    (by rw [sp64_bits]; exact arcPreAcos_of hI hx hlo hhi)
  obtain ⟨hlt, hf, he⟩ := acosAccIn_encl hI hx hlo hhi
  rw [acosAccInF, h, sp64_bits,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)]
  exact ⟨hf, he⟩

end Mathri.Atan
