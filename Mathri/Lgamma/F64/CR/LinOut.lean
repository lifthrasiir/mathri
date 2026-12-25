/-
The output word of the accurate `lgamma` and its program in MathriIR.

`gLgOut` is `Mathri.Lgamma.lgOut` on words, with the sign of `V`. `lgAccIR` is the engine
(`Mathri.Lgamma.lgEngineC`) followed by it: on the words `lt`, `lx`, `wt`, `r`, `w` on top of the
context it returns the pair of the sign of `log |Γ(x)|`'s approximation and the cell of its
magnitude (`lgAccIR_eval`).
-/
module

public import Mathri.Lgamma.F64.CR.LinEngine
public import Mathri.IR.LinInline
public import Mathri.IR.LinNoFail
import all Mathri.IR.LinInline
import all Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The word -/

/-- The sign word of `V` and `lgOut V E`, from the registers of `V` and the word of `E`. -/
def gLgOut (c : ℕ × ℕ × ℕ) (V : List ℕ) (E : ℕ) : Gen (ℕ × ℕ) := do
  let sa ⇐ Gen.noted "Round L = V*2^(E - 192): sign of V, and the cell" <|
    Gen.noted "of |L| among 54-bit significands." <|
    gAbs c V
  let p ⇐ gLg256 c.2.2 sa.2
  let k124 ⇐ Gen.noted "\nmargin mg = 2^(p - 124), p the leading bit of" <|
    Gen.noted "|V|, bounds the error of |V|" <|
    Gen.emit (.const (ow 124))
  let s1 ⇐ gSubW c p k124
  let mg ⇐ gPow2 c s1 8
  let ap ⇐ gAdd c sa.2 mg
  let am ⇐ subLimbs c.1 c.2.1 sa.2 mg
  let k53 ⇐ Gen.noted "hi, lo = (|V| + mg) and (|V| - mg), shifted down to 54 bits" <|
    Gen.emit (.const (ow 53))
  let k ⇐ gSubW c p k53
  let hi ⇐ gShrVar c ap k 8
  let lo ⇐ gShrVar c (am.take 8) k 8
  let k32 ⇐ Gen.emit (.shl (hi.getD 1 0) 32)
  let hiw ⇐ Gen.emit (.or (hi.getD 0 0) k32)
  let l32 ⇐ Gen.emit (.shl (lo.getD 1 0) 32)
  let low ⇐ Gen.emit (.or (lo.getD 0 0) l32)
  let d ⇐ Gen.noted "ne: the interval meets a grid point, so the rounding cannot be decided" <|
    Gen.emit (.xor hiw low)
  let ne ⇐ Gen.emit (.ltu c.2.2 d)
  let pE ⇐ Gen.noted "\nbinary exponent p + E - 192: from 1024 on the result overflows" <|
    Gen.emit (.add p E)
  let k1215 ⇐ Gen.emit (.const (ow 1215))
  let ovf ⇐ Gen.emit (.ltu k1215 pE)
  let k830 ⇐ Gen.emit (.const (ow 830))
  let se ⇐ Gen.emit (.add pE k830)
  let sh ⇐ Gen.emit (.shl se 53)
  let cell ⇐ Gen.emit (.add sh low)
  let kund ⇐ Gen.noted "The all-ones word means undecided; also when p < 124 (|V| too small)" <|
    Gen.emit (.const (ow und))
  let r1 ⇐ Gen.emit (.sel ne kund cell)
  let kovf ⇐ Gen.emit (.const (ow (2047 * 2 ^ 53)))
  let r2 ⇐ Gen.emit (.sel ovf kovf r1)
  let lt ⇐ Gen.emit (.ltu p k124)
  let res ⇐ Gen.emit (.sel lt kund r2)
  return (sa.1, res)

private theorem limbs2 {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v)
    (hn : 2 ≤ n) (hv : v < 2 ^ 64) :
    Has vs (l.getD 0 0) (ow (v % 2 ^ 32)) ∧ Has vs (l.getD 1 0) (ow (v / 2 ^ 32)) := by
  have h2 := (LV.takeMod h 2 hn).eq (Nat.mod_eq_of_lt (show v < 2 ^ (32 * 2) by simpa using hv))
  obtain ⟨hl, hlen, hval⟩ := h2
  match l, hlen, h.2.1 with
  | a :: b :: rest, _, _ =>
    simp only [List.take_succ_cons, List.take_zero] at hl hval
    obtain ⟨a1, a2⟩ := hl a (by simp)
    obtain ⟨b1, b2⟩ := hl b (by simp)
    simp only [lval] at hval
    refine ⟨⟨a1, ?_⟩, ⟨b1, ?_⟩⟩
    · simp only [List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [ow_toNat (by omega)]; omega
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [ow_toNat (by omega)]; omega
  | [], h0, _ => simp at h0
  | [_], _, h1 => simp at h1; omega

theorem gLgOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Vl : List ℕ} {er : ℕ} {V : ℤ} {E : ℕ}
    (hV : |V| < 2 ^ 255) (hE : E < 2 ^ 12) :
    Spec ρ₀ (gLgOut c Vl er) (fun vs => Cst vs c ∧ SV vs Vl V ∧ Has vs er (ow E))
      (fun o vs => Has vs o.1 (ow (if decide (V < 0) then 1 else 0)) ∧
        Has vs o.2 (ow (lgOut V E))) := by
  set A := V.natAbs with hAd
  have hA : A < 2 ^ 255 := by rw [Int.abs_eq_natAbs] at hV; exact_mod_cast hV
  set p := Nat.log2 A with hpd
  have hp : p < 255 := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [hpd, h]; simp
    · exact (Nat.log2_lt (by omega)).2 hA
  have hAp : A < 2 ^ (p + 1) := Nat.lt_log2_self
  set S := p - 124 with hSd
  set K := p - 53 with hKd
  have hS : S ≤ 131 := by omega
  have hmg : 2 ^ S < 2 ^ 255 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hAK : A / 2 ^ K < 2 ^ 54 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact lt_of_lt_of_le hAp (Nat.pow_le_pow_right (by norm_num) (by omega))
  set HI := (A + 2 ^ S) / 2 ^ K with hHI
  set LO := ((A + 2 ^ 256 - 2 ^ S) % 2 ^ 256) / 2 ^ K with hLO
  have hbig : 124 ≤ p → HI < 2 ^ 64 ∧ LO < 2 ^ 64 ∧ LO = (A - 2 ^ S) / 2 ^ K := by
    intro h
    have hA0 : A ≠ 0 := by
      intro h0; rw [hpd, h0] at h; simp at h
    have hSA : 2 ^ S ≤ A :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le hA0)
    have e : (A + 2 ^ 256 - 2 ^ S) % 2 ^ 256 = A - 2 ^ S := by
      have : A < 2 ^ 256 := lt_trans hA (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
      rw [Nat.sub_add_comm hSA, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt
        (Nat.sub_le _ _) this)]
    have hSK : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨?_, ?_, by rw [hLO, e]⟩
    · have h1 : HI ≤ A / 2 ^ K + 1 := by
        rw [hHI]
        refine le_trans (Nat.div_le_div_right (Nat.add_le_add_left hSK A)) ?_
        rw [Nat.add_div_right _ (by positivity)]
      omega
    · rw [hLO, e]
      have := Nat.div_le_div_right (c := 2 ^ K) (Nat.sub_le A (2 ^ S))
      omega
  -- the words `hi` and `low`, whatever `p`
  set hw := (HI % 2 ^ 64) with hhw
  set lw := (LO % 2 ^ 64) with hlw
  unfold gLgOut
  refine Spec.start fun vs0 ⟨hc, hVs, hEs⟩ => ?_
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := Vl) (a := V))
    (fun vs hv => ⟨hc.mono hv, hVs.mono hv⟩) fun sa vs1 e1 ⟨hs, ha⟩ => ?_
  rw [← hAd] at ha
  refine Spec.gen_step (gLg256_spec ρ₀ (zr := c.2.2) (a := sa.2) (A := A))
    (fun vs hv => ⟨(hc.mono (by ext_tac)).2.2, ha.mono hv⟩) fun pr vs2 e2 hpr => ?_
  rw [← hpd] at hpr
  refine Spec.emit_step (w := ow 124) (fun _ _ => rfl) fun k124 vs3 e3 h124 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := pr) (b := k124) (A := p) (B := 124)
      (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hpr.mono (by ext_tac), h124.mono hv⟩)
    fun s1 vs4 e4 hs1 => ?_
  rw [← hSd] at hs1
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s1) (S := S) (by omega) 8 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs1.mono hv⟩) fun mg vs5 e5 hmgv => ?_
  have hmg' : LV vs5 mg 8 (2 ^ S) :=
    hmgv.eq (Nat.mod_eq_of_lt (lt_trans hmg (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := sa.2) (y := mg) (n := 8) (vx := A)
      (vy := 2 ^ S))
    (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono (by ext_tac), hmg'.mono hv⟩)
    fun ap vs6 e6 hap => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (x := sa.2) (y := mg) (n := 8) (vx := A)
      (vy := 2 ^ S))
    (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono (by ext_tac), hmg'.mono (by ext_tac)⟩)
    fun am vs7 e7 ham => ?_
  have ham8 : LV vs7 (am.take 8) 8 ((A + 2 ^ 256 - 2 ^ S) % 2 ^ 256) := by
    simpa using LV.takeMod ham 8 (by norm_num)
  refine Spec.emit_step (w := ow 53) (fun _ _ => rfl) fun k53 vs8 e8 h53 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := pr) (b := k53) (A := p) (B := 53)
      (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hpr.mono (by ext_tac), h53.mono hv⟩)
    fun kr vs9 e9 hkr => ?_
  rw [← hKd] at hkr
  have hApS : A + 2 ^ S < 2 ^ 256 := by
    have : (2 : ℕ) ^ 256 = 2 ^ 255 + 2 ^ 255 := by rw [pow_succ]; ring
    omega
  have hHIb : HI < 2 ^ (32 * 8) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by simpa using hApS)
  have hLOb : LO < 2 ^ (32 * 8) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by positivity))
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := ap) (s := kr) (S := K) (nx := 8 + 1)
      (V := A + 2 ^ S) (n := 8) (by omega) (by norm_num) (by norm_num) hHIb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hap.mono (by ext_tac), hkr.mono hv⟩)
    fun hi vs10 e10 hhi => ?_
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := am.take 8) (s := kr) (S := K) (nx := 8)
      (V := (A + 2 ^ 256 - 2 ^ S) % 2 ^ 256) (n := 8) (by omega) (by norm_num) (by norm_num) hLOb)
    (fun vs hv => ⟨hc.mono (by ext_tac), ham8.mono (by ext_tac), hkr.mono (by ext_tac)⟩)
    fun lo vs11 e11 hlo => ?_
  rw [← hHI] at hhi
  rw [← hLO] at hlo
  have two : ∀ {vs : List (BitVec 64)} {l : List ℕ} {X : ℕ}, LV vs l 8 X →
      Has vs (l.getD 0 0) (ow (X % 2 ^ 64 % 2 ^ 32)) ∧
        Has vs (l.getD 1 0) (ow (X % 2 ^ 64 / 2 ^ 32)) := by
    intro vs l X h
    have h2 := (LV.takeMod h 2 (by norm_num)).eq (show X % 2 ^ (32 * 2) = X % 2 ^ 64 by norm_num)
    have := limbs2 h2 le_rfl (Nat.mod_lt _ (by positivity))
    have hl := h.2.1
    match l, hl with
    | a :: b :: rest, _ => simpa using this
  obtain ⟨hi0, hi1⟩ := two hhi
  obtain ⟨lo0, lo1⟩ := two hlo
  rw [← hhw] at hi0 hi1
  rw [← hlw] at lo0 lo1
  have hhwb : hw < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hlwb : lw < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have join : ∀ x : ℕ, x < 2 ^ 64 →
      ow (x % 2 ^ 32) ||| ow (x / 2 ^ 32) <<< 32 = ow x := by
    intro x hx
    apply BitVec.eq_of_toNat_eq
    have h1 : x / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by positivity)
    have h3 : x % 2 ^ 32 < 2 ^ 64 := lt_trans h2 (by norm_num)
    have h4 : x / 2 ^ 32 < 2 ^ 64 := lt_trans h1 (by norm_num)
    have h5 : x / 2 ^ 32 * 2 ^ 32 < 2 ^ 64 := by
      have := Nat.div_mul_le_self x (2 ^ 32); omega
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ow_toNat h3, ow_toNat h4, ow_toNat hx,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt h5, Nat.lor_comm, mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt h2]
    exact Nat.div_add_mod _ _
  have hxor : 0 < (ow hw ^^^ ow lw).toNat ↔ hw ≠ lw := by
    rw [Nat.pos_iff_ne_zero, Ne, Ne, ← BitVec.toNat_zero (w := 64), BitVec.toNat_inj,
      BitVec.xor_eq_zero_iff]
    refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [ow_toNat hhwb, ow_toNat hlwb] at this
  refine Spec.emit_step (w := ow (hw / 2 ^ 32) <<< 32)
    (fun vs hv => by rw [sem_shl (hi1.mono (by ext_tac))]) fun k32 vs12 e12 h32 => ?_
  refine Spec.emit_step (w := ow hw)
    (fun vs hv => by rw [sem_or (hi0.mono (by ext_tac)) (h32.mono hv), join _ hhwb])
    fun hiw vs13 e13 hhiw => ?_
  refine Spec.emit_step (w := ow (lw / 2 ^ 32) <<< 32)
    (fun vs hv => by rw [sem_shl (lo1.mono (by ext_tac))]) fun l32 vs14 e14 h32' => ?_
  refine Spec.emit_step (w := ow lw)
    (fun vs hv => by rw [sem_or (lo0.mono (by ext_tac)) (h32'.mono hv), join _ hlwb])
    fun low vs15 e15 hlow => ?_
  refine Spec.emit_step (w := ow hw ^^^ ow lw)
    (fun vs hv => by rw [sem_xor (hhiw.mono (by ext_tac)) (hlow.mono hv)])
    fun d vs16 e16 hd => ?_
  refine Spec.emit_step (w := ow (if hw ≠ lw then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu ((hc.mono (by ext_tac)).2.2) (hd.mono hv), show (0 : BitVec 64).toNat = 0 from
          rfl]
      by_cases h : hw ≠ lw
      · rw [ite_eq_left (hxor.2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right (fun x => h (hxor.1 x)), ite_eq_right h]; rfl)
    fun ne vs17 e17 hne => ?_
  refine Spec.emit_step (w := ow (p + E))
    (fun vs hv => by rw [sem_add (hpr.mono (by ext_tac)) (hEs.mono (by ext_tac)), ow_add])
    fun pE vs18 e18 hpE => ?_
  refine Spec.emit_step (w := ow 1215) (fun _ _ => rfl) fun k1215 vs19 e19 h1215 => ?_
  refine Spec.emit_step (w := ow (if 1215 < p + E then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h1215.mono hv) (hpE.mono (by ext_tac)), ow_ltu (by norm_num) (by omega)])
    fun ovf vs20 e20 hovf => ?_
  refine Spec.emit_step (w := ow 830) (fun _ _ => rfl) fun k830 vs21 e21 h830 => ?_
  refine Spec.emit_step (w := ow (p + E + 830))
    (fun vs hv => by rw [sem_add (hpE.mono (by ext_tac)) (h830.mono hv), ow_add])
    fun se vs22 e22 hse => ?_
  refine Spec.emit_step (w := ow (p + E + 830) <<< 53)
    (fun vs hv => by rw [sem_shl (hse.mono hv)]) fun sh vs23 e23 hsh => ?_
  set cv : BitVec 64 := ow (p + E + 830) <<< 53 + ow lw with hcv
  refine Spec.emit_step (w := cv)
    (fun vs hv => by rw [sem_add (hsh.mono hv) (hlow.mono (by ext_tac))])
    fun cell vs24 e24 hcell => ?_
  refine Spec.emit_step (w := ow und) (fun _ _ => rfl) fun kund vs25 e25 hund => ?_
  set r1v : BitVec 64 := if hw ≠ lw then ow und else cv with hr1v
  refine Spec.emit_step (w := r1v)
    (fun vs hv => by
      rw [sem_sel (hne.mono (by ext_tac)) (hund.mono hv) (hcell.mono (by ext_tac)), hr1v]
      by_cases h : hw ≠ lw
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by decide)]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by decide)])
    fun r1 vs26 e26 hr1 => ?_
  refine Spec.emit_step (w := ow (2047 * 2 ^ 53)) (fun _ _ => rfl) fun kovf vs27 e27 hkovf => ?_
  set r2v : BitVec 64 := if 1215 < p + E then ow (2047 * 2 ^ 53) else r1v with hr2v
  refine Spec.emit_step (w := r2v)
    (fun vs hv => by
      rw [sem_sel (hovf.mono (by ext_tac)) (hkovf.mono hv) (hr1.mono (by ext_tac)), hr2v]
      by_cases h : 1215 < p + E
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by decide)]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by decide)])
    fun r2 vs28 e28 hr2 => ?_
  refine Spec.emit_step (w := ow (if p < 124 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hpr.mono (by ext_tac)) (h124.mono (by ext_tac)),
        ow_ltu (by omega) (by norm_num)])
    fun lt vs29 e29 hlt => ?_
  have hfin : (if p < 124 then ow und else r2v) = ow (lgOut V E) := by
    unfold lgOut
    dsimp only
    rw [← hAd, ← hpd]
    by_cases h1 : p < 124
    · rw [ite_eq_left h1, ite_eq_left h1]
    have h124' : 124 ≤ p := by omega
    obtain ⟨b1, b2, b3⟩ := hbig h124'
    have ehw : hw = HI := Nat.mod_eq_of_lt b1
    have elw : lw = LO := Nat.mod_eq_of_lt b2
    rw [ite_eq_right h1, ite_eq_right h1, hr2v]
    by_cases h2 : 1215 < p + E
    · rw [ite_eq_left h2, ite_eq_left (show (1024 : ℤ) ≤ (p : ℤ) + E - 192 by omega)]
    rw [ite_eq_right h2, ite_eq_right (show ¬ (1024 : ℤ) ≤ (p : ℤ) + E - 192 by omega), hr1v]
    have eHI : (A + 2 ^ (p - 124)) / 2 ^ (p - 53) = hw := by rw [ehw, hHI]
    have eLO : (A - 2 ^ (p - 124)) / 2 ^ (p - 53) = lw := by rw [elw, b3]
    rw [eHI, eLO]
    by_cases h3 : hw ≠ lw
    · rw [ite_eq_left h3, ite_eq_left h3]
    rw [ite_eq_right h3, ite_eq_right h3, hcv]
    have eB : ((p : ℤ) + E - 192 + 1022).toNat = p + E + 830 := by omega
    have hlw54 : lw < 2 ^ 55 := by
      rw [elw, b3]
      have := Nat.div_le_div_right (c := 2 ^ K) (Nat.sub_le A (2 ^ S))
      omega
    rw [eB]
    have es : ow (p + E + 830) <<< 53 = ow ((p + E + 830) * 2 ^ 53) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, ow_toNat (by omega), ow_toNat (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]
    rw [es, ow_add]
  refine Spec.emit_step (w := ow (lgOut V E))
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hund.mono (by ext_tac)) (hr2.mono (by ext_tac)), ← hfin]
      by_cases h : p < 124
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by decide)]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by decide)])
    fun res vs30 e30 hres => ?_
  exact Spec.ret fun vs hv => ⟨hs.mono (by ext_tac), hres.mono hv⟩

/-! ## The program -/

/-- The type of the output: the sign word and the cell. -/
abbrev LgOutTy : Ty := .tup [.u64, .u64]

/-- A path program followed by the output word, as MathriIR. -/
def lgFin (Γ : List Ty) (P : Gen (List ℕ × ℕ)) : Exp Γ LgOutTy :=
  let G : Gen (ℕ × ℕ) := do
    let v ⇐ P
    let c ⇐ gCst
    gLgOut c v.1 v.2
  compileT stdPol (fun Γ' m σ =>
      .tcons ((σ (G 0).2.1).exp Γ' m) (.tcons ((σ (G 0).2.2).exp Γ' m) .tnil)) Γ (G 0).1

/-- **The accurate path of `lgamma`** in MathriIR, on the words `lt`, `lx`, `wt`, `r`, `w` on top
of the context: the sign word and the cell. -/
def lgAccIR (D : PAccData) (Γ : List Ty) : Exp Γ LgOutTy :=
  lgEngineC D (lgFin _ gEngIn)

theorem lgAccIR_hasFail (D : PAccData) (Γ : List Ty) : (lgAccIR D Γ).hasFail = false := by
  refine lgEngineC_hasFail D _ ?_
  unfold lgFin
  rw [compileT_eq]
  refine compileI_nf _ _ _ _ (fun Γ' m σ => ?_) _ _ _ _
  simp only [Exp.hasFail, WE.exp_nf, Bool.or_self]

theorem lgAccIR_fails (pool : ℕ → Binary32) (D : PAccData) {Γ : List Ty} (ρ : Env Γ) :
    (lgAccIR D Γ).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (lgAccIR_hasFail D Γ) ρ

/-- `(V, E)` of the engine is in the range of `gLgOut`. -/
private theorem lgV_E (D : PAccData) {w r wt : ℕ} : (lgV D w r wt).2 < 2 ^ 12 := by
  have key : ∀ (M : ℕ) (a ρ₀ : ℕ) (ly : ℤ) (pl : Bool),
      (stirV M ((wE a : ℤ) - 1075) ρ₀ ly pl).2 < 2 ^ 12 ∨ 2048 ≤ wE a := by
    intro M a ρ₀ ly pl
    by_cases h : 2048 ≤ wE a
    · exact Or.inr h
    refine Or.inl ?_
    unfold stirV
    dsimp only
    split_ifs
    · norm_num
    all_goals (dsimp only; omega)
  have hE : ∀ a : ℕ, wE (a % 2 ^ 63) < 2048 := fun a => by unfold wE; omega
  unfold lgV lgL
  dsimp only
  split
  · norm_num
  split_ifs
  · rw [wME_eq w]
    dsimp only
    rcases key (wM (w % 2 ^ 63)) (w % 2 ^ 63) _ _ false with h | h
    · exact h
    · exact absurd h (not_le.2 (hE w))
  all_goals norm_num

/-- **The accurate path of `lgamma`**: the sign of `V` and `lgOut V E`, `(V, E)` the model's
value (`Mathri.Lgamma.lgV`, which is `lgL`'s). -/
theorem lgAccIR_eval (pool : ℕ → Binary32) {D : PAccData} (hD : LgData D) {Γ : List Ty}
    (ρ : Env Γ) {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt) :
    (lgAccIR D Γ).evalP pool ρ =
      (ow (if decide ((lgV D w r wt).1 < 0) then 1 else 0),
        (ow (lgOut (lgV D w r wt).1 (lgV D w r wt).2), ())) := by
  refine lgEngineC_eval pool hD _ ρ hρ hin _ fun ρ hP => ?_
  generalize gEngIn = P at hP ⊢
  clear hρ
  generalize wordsCtx 9 Γ = Γ at ρ hP ⊢
  set V := (lgV D w r wt).1 with hVd
  set E := (lgV D w r wt).2 with hEd
  have hE : E < 2 ^ 12 := lgV_E D
  set G : Gen (ℕ × ℕ) := do
    let v ⇐ P
    let c ⇐ gCst
    gLgOut c v.1 v.2 with hGd
  -- the model's `V` is in range on every run of `P`
  have hV : |V| < 2 ^ 255 := by
    obtain ⟨ws, _, h⟩ := hP [] rfl
    exact h.1.2
  have hS : Spec ρ G (fun vs => vs = [])
      (fun o vs => Has vs o.1 (ow (if decide (V < 0) then 1 else 0)) ∧
        Has vs o.2 (ow (lgOut V E))) := by
    rw [hGd]
    refine Spec.bind (Spec.named hP) fun v => ?_
    refine Spec.start fun vs1 ⟨hv1, hv2⟩ => ?_
    refine Spec.gen_step (gCst_spec ρ) (fun _ _ => trivial) fun c vs2 e2 hc => ?_
    exact Spec.last (gLgOut_spec ρ (c := c) (Vl := v.1) (er := v.2) (V := V) (E := E) hV hE)
      (fun vs hv => ⟨hc.mono hv, hv1.mono (by ext_tac), hv2.mono (by ext_tac)⟩) fun _ _ _ h => h
  change (compileT stdPol (fun Γ' m σ =>
      .tcons ((σ (G 0).2.1).exp Γ' m) (.tcons ((σ (G 0).2.2).exp Γ' m) .tnil)) Γ (G 0).1).evalP
      pool ρ = _
  have hS0 := hS [] rfl
  rw [List.length_nil] at hS0
  generalize G 0 = G0 at hS0 ⊢
  obtain ⟨ws, hrun, h1, h2⟩ := hS0
  rw [List.nil_append] at hrun h1 h2
  refine compileT_spec pool _ ρ (fun v : LgOutTy.denote => v =
      (ow (if decide (V < 0) then 1 else 0), (ow (lgOut V E), ()))) _ _
    fun Γ' _ _ _ ρ' _ hr hi => ?_
  change (_, (_, ())) = _
  rw [σ_eval pool hr hi, σ_eval pool hr hi, hrun, h1.2, h2.2]

end Mathri.Lgamma
