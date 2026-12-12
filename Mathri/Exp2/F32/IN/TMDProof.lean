/-
The statement of the axiom `Mathri.TMD.exp2f_in_tmd`, proved in the kernel (`exp2f_in_tmd_proved`):
every finite binary32 `x` with `-150 < x < 128` and `|x| ≥ 2^-24` is listed in
`Mathri.TMD.exp2fInHard`, either an integer `n`, listed with the word of `2^n` (`exact_ok`), or a
hard case, whose lane lies strictly between the two listed ends (`hard_word`), or lies in a region
of `Mathri.Exp2.F32.IN.Cert`, whose lane has no binary32 within the margin `b(x)` (`far_word`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Exp2.F32.IN.Cert
import Mathri.F32.ExpEncReal
import Mathri.F32.ScaleIn
import Mathri.F32.EndsX
import Mathri.F32.Cmp
import Mathri.Sin.F32.CWFn

namespace Mathri.Exp2.F32.IN

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The claim of `Mathri.TMD.Exp2fInTMD` for an input `v` outside the hard cases. -/
def Far (v : ℝ) : Prop :=
  ∀ y : Binary32, Fin32 y → exp2fB v < |val y - (2 : ℝ) ^ v|

/-! ## The lanes -/

/-- The constants of a region enclose `A = 2^(±M0·2^(k-48))·2^kn/2^kp` and `ρ = 2^(2^(k-48))`. -/
theorem constEnc {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.Exp2OK R neg k M0 kp kn) :
    ConstEnc 96 R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi
      (Real.exp (Real.log 2 * expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp)
      (Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48))) := by
  obtain ⟨hl, hc⟩ := exp2ListOK_sound _ _ _ h.cs
  have hr := exp2OK_sound h.r
  have ha := exp2OK_sound h.a
  have hk : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; ring
  have er : Real.exp (Real.log 2 * expArg false (2 ^ (k + 16))) =
      Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ 2 ^ 16 := by
    rw [← Real.exp_nat_mul]
    have e : Real.log 2 * expArg false (2 ^ (k + 16)) =
        ((2 ^ 16 : ℕ) : ℝ) * (Real.log 2 * (2 ^ k / 2 ^ 48)) := by
      unfold expArg; push_cast; ring
    rw [e]
  simp only [pow_zero, mul_one, div_one, er] at hr
  refine ⟨(Real.exp_pos _).le, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; have := (hc i hi (hl ▸ hi)).1; rwa [hk] at this
  · intro i hi; have := (hc i (hl ▸ hi) hi).2; rwa [hk] at this
  · calc _ ≤ _ := ha.1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := ha.2
  · rw [h.len]; exact hr.1
  · rw [h.len]; exact hr.2

/-- The lane `J` of a region holds `2^v`. -/
theorem region_val {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.Exp2OK R neg k M0 kp kn)
    {J : ℕ} {v : ℝ} (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) :
    (2 : ℝ) ^ v = Real.exp (Real.log 2 * expArg neg (M0 * 2 ^ k)) * 2 ^ kn / 2 ^ kp *
      Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J * 2 ^ ((R.E0 : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.E0 : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this, zpow_zero]
  have hx : (2 : ℝ) ^ v = Real.exp (Real.log 2 * expArg neg (M0 * 2 ^ k)) *
      Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J := by
    rw [← exp_log2_mul, ← Real.exp_nat_mul, ← Real.exp_add, hv]; unfold expArg; congr 1
    push_cast; ring
  rw [hx]
  calc _ = Real.exp (Real.log 2 * expArg neg (M0 * 2 ^ k)) *
        Real.exp (Real.log 2 * (2 ^ k / 2 ^ 48)) ^ J *
        (2 ^ kn * 2 ^ ((R.E0 : ℤ) - 150) / 2 ^ kp) := by rw [hE, mul_one]
    _ = _ := by ring

/-- **A lane of a region keeps every binary32 away** from `2^v`. -/
theorem far_region {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.Exp2OK R neg k M0 kp kn)
    {J : ℕ} (hJ : J < R.nb * 2 ^ 16) (hexc : (J / 2 ^ 16, J % 2 ^ 16) ∉ R.exc) {v : ℝ}
    (hv : v = ((J : ℝ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48) : Far v := by
  have hc := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  have hval := region_val h hv
  have hb : exp2fB v = 3 / 2 ^ 53 * (2 : ℝ) ^ v := rfl
  have hp : (0 : ℝ) < 2 ^ v := Real.rpow_pos_of_pos (by norm_num) v
  intro y hy
  by_contra hx
  exact (RegionS.farVal h.ok (by rw [h.C]) hc (by rwa [h.len]) (by rwa [h.len]) hval
    (by rw [hb, h.C]; norm_num) (by rw [hb]; linarith only [hp]) hy (not_lt.1 hx)).elim

/-- **A hard case**, from its lane checked with no margin: `2^x` lies strictly between the binary32
of the word `l`, `N·2^U`, and the next one, `(N+1)·2^U`, and so is no binary32. -/
theorem hard_case {R : RegionS} {neg : Bool} {k M0 kp kn : ℕ} (h : Cert.Exp2OK R neg k M0 kp kn)
    {J s N E : ℕ} (hh : R.betweenOK J s N E = true) {w l : ℕ}
    (hw : Mathri.Sin.decodes w ((((J : ℚ) + (if neg then -1 else 1) * M0) * 2 ^ k / 2 ^ 48)) = true)
    (hl : l + 1 < 0x7f800000) (hN : 0 < N)
    (hlo : Mathri.Sin.decodes l ((N : ℚ) * 2 ^ ((s : ℤ) + E - 150 - 96)) = true)
    (hhi : Mathri.Sin.decodes (l + 1) (((N : ℚ) + 1) * 2 ^ ((s : ℤ) + E - 150 - 96)) = true) :
    Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits (l + 1))
      ((2 : ℝ) ^ (val (ExecFloat.Binary.ofNatBits w : Binary32))) ∧
      (l ≠ l + 1 → ∀ z : Binary32, Fin32 z →
        val z ≠ (2 : ℝ) ^ (val (ExecFloat.Binary.ofNatBits w : Binary32))) := by
  have hc := constEnc h
  rw [show (96 : ℕ) = R.C.P by rw [h.C]] at hc
  obtain ⟨-, vx⟩ := Mathri.Sin.of_decodes hw
  have hval := region_val h (neg := neg) (J := J)
    (v := val (ExecFloat.Binary.ofNatBits w : Binary32)) (by rw [vx]; split_ifs <;> push_cast <;> ring)
  obtain ⟨b1, b2⟩ := RegionS.between h.ok h.parts hc hh hval
  rw [h.C] at b1 b2
  obtain ⟨fl, vl⟩ := Mathri.Sin.of_decodes hlo
  obtain ⟨fh, vh⟩ := Mathri.Sin.of_decodes hhi
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits l : Binary32) = l :=
    bits_lt32 l (by omega)
  have hpos : (0 : ℝ) < val (ExecFloat.Binary.ofNatBits l : Binary32) := by
    rw [vl]; push_cast
    exact mul_pos (by exact_mod_cast hN) (zpow_pos (by norm_num) _)
  have s1 : val (ExecFloat.Binary.ofNatBits l : Binary32) <
      (2 : ℝ) ^ (val (ExecFloat.Binary.ofNatBits w : Binary32)) := by
    rw [vl]; push_cast; simpa using b1
  have s2 : (2 : ℝ) ^ (val (ExecFloat.Binary.ofNatBits w : Binary32)) <
      val (ExecFloat.Binary.ofNatBits (l + 1) : Binary32) := by
    rw [vh]; push_cast; simpa using b2
  have := encl_next fl hpos (f := (2 : ℝ) ^ (val (ExecFloat.Binary.ofNatBits w : Binary32)))
    s1.le (by rw [hb]; exact s2.le)
  rw [hb] at this
  exact ⟨this, fun _ => encl_ne this (.inr ⟨fl, s1⟩) (.inr ⟨fh, s2⟩)⟩

/-! ## Every input -/

/-- The words `x = (2^23 + F)·2^(k-48)`, `1 ≤ k ≤ 31`. -/
theorem far_pos {k F : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 31) (hF : F < 2 ^ 23)
    (hl : exp2fInHard.lookup ((k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48) : Far v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.pos_spec k hk1 hk
  have e : (k + 102) * 2 ^ 23 + (F / 2 ^ 16 * 2 ^ 16 + F % 2 ^ 16) = (k + 102) * 2 ^ 23 + F := by
    rw [Nat.div_add_mod']
  by_cases hm : (F / 2 ^ 16, F % 2 ^ 16) ∈ (Cert.pos k).exc
  · have h := hexc _ hm
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  apply far_region hok (J := F) (by rw [hnb]; interval_cases k <;> simp <;> omega) hm
  rw [hv, show Cert.posM0 k = 2 ^ 23 by interval_cases k <;> rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring

/-- The words `x = -(2^23 + F)·2^(k-48)`, `1 ≤ k ≤ 32`. -/
theorem far_neg {k F : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 32) (hF : F < 2 ^ 23)
    (hdom : k = 32 → 2 ^ 23 + F ≤ 9830399)
    (hl : exp2fInHard.lookup (2147483648 + (k + 102) * 2 ^ 23 + F) = none) {v : ℝ}
    (hv : v = -(((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ k / 2 ^ 48)) : Far v := by
  obtain ⟨hok, hnb, hexc⟩ := Cert.neg_spec k hk1 hk
  have hM : 2 ^ 23 + F ≤ Cert.negM0 k ∧ (Cert.negM0 k - 2 ^ 23 - F < (Cert.neg k).nb * 2 ^ 16) := by
    rcases Nat.lt_or_ge k 32 with h | h
    · rw [hnb]; interval_cases k <;> simp [Cert.negM0] <;> omega
    · obtain rfl : k = 32 := by omega
      rw [hnb]; have := hdom rfl; simp [Cert.negM0]; omega
  set J := Cert.negM0 k - 2 ^ 23 - F
  have e : 2147483648 + (k + 102) * 2 ^ 23 + (Cert.negM0 k - 2 ^ 23 -
      (J / 2 ^ 16 * 2 ^ 16 + J % 2 ^ 16)) = 2147483648 + (k + 102) * 2 ^ 23 + F := by
    rw [Nat.div_add_mod']; omega
  by_cases hm : (J / 2 ^ 16, J % 2 ^ 16) ∈ (Cert.neg k).exc
  · have h := hexc _ hm
    simp only [e, hl, Option.isSome_none, Bool.false_eq_true] at h
  apply far_region hok (J := J) hM.2 hm
  rw [hv]; simp only [↓reduceIte]
  have : ((Cert.negM0 k - 2 ^ 23 - F : ℕ) : ℝ) = (Cert.negM0 k : ℝ) - 2 ^ 23 - F := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; push_cast; ring

set_option maxRecDepth 4000 in
/-- Every input outside the hard cases. -/
theorem far_word (x : Binary32) (hx : Fin32 x) (h1 : -150 < val x) (h2 : val x < 128)
    (h3 : 2 ^ (-24 : ℤ) ≤ |val x|)
    (hl : exp2fInHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Far (val x) := by
  have hw := bits32_lt' x
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exfalso
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    have : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-24 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h, h3, this]
  have hv := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv hl
  generalize hE : w / 2 ^ 23 % 256 = E at hE0 hv
  generalize hF : w % 2 ^ 23 = F at hv
  generalize hS : w / 2 ^ 31 = S at hv
  generalize val x = v at hv h1 h2 h3 ⊢
  have hF' : F < 2 ^ 23 := by omega
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := zpow_pos (by norm_num) _
  have hn23 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + F : ℕ) : ℝ) := by
    have : 2 ^ 23 ≤ 2 ^ 23 + F := by omega
    exact_mod_cast this
  rcases (show E ≤ 102 ∨ (103 ≤ E ∧ E ≤ 134) ∨ 135 ≤ E by omega) with hE1 | hE1 | hE1
  · -- `|x| < 2^-24`, outside the domain
    exfalso
    have habs : |v| = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
      rw [hv, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hp]
      have hs : |(if S = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [hs, one_mul]
    have hq : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (-48 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : ((2 ^ 23 + F : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + F < 2 ^ 24)
    have : |v| < 2 ^ (-24 : ℤ) := by
      rw [habs]
      calc _ < (2 : ℝ) ^ 24 * 2 ^ (-48 : ℤ) := mul_lt_mul hn hq hp (by norm_num)
        _ = _ := by norm_num
    linarith only [this, h3]
  · set k := E - 102
    have hz : (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ k / 2 ^ 48 := by
      rw [show (E : ℤ) - 150 = (k : ℤ) - 48 by omega, zpow_sub₀ (by norm_num)]; norm_num
    rw [hz] at hv
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      have hk : k ≤ 31 := by
        by_contra hk
        have : (2 : ℝ) ^ 32 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hv] at h2
        have : (2 : ℝ) ^ 23 * (2 ^ 32 / 2 ^ 48) ≤ ((2 ^ 23 + F : ℕ) : ℝ) * (2 ^ k / 2 ^ 48) := by
          gcongr
        have : (128 : ℝ) ≤ ((2 ^ 23 + F : ℕ) : ℝ) * (2 ^ k / 2 ^ 48) := le_trans (by norm_num) this
        linarith only [this, h2]
      apply far_pos (k := k) (F := F) (by omega) hk hF' _ (by rw [hv]; ring)
      have e : (k + 102) * 2 ^ 23 + F = w := by omega
      rwa [e]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      apply far_neg (k := k) (F := F) (by omega) (by omega) hF' _ _ (by rw [hv]; ring)
      · intro hk
        have hk' : (2 : ℝ) ^ k = 2 ^ 32 := by rw [hk]
        rw [hv, hk'] at h1
        have : ((2 ^ 23 + F : ℕ) : ℝ) < 9830400 := by norm_num at h1 ⊢; linarith only [h1]
        have : 2 ^ 23 + F < 9830400 := by exact_mod_cast this
        omega
      · have e : 2147483648 + (k + 102) * 2 ^ 23 + F = w := by omega
        rwa [e]
  · -- `|x| ≥ 256`, outside the domain
    exfalso
    have hq : (2 : ℝ) ^ (-15 : ℤ) ≤ 2 ^ ((E : ℤ) - 150) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hbig : (256 : ℝ) ≤ ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
      calc (256 : ℝ) = 2 ^ 23 * 2 ^ (-15 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hn23 hq (by norm_num) (by positivity)
    rcases (show S = 0 ∨ S = 1 by omega) with hS0 | hS1
    · simp only [hS0, zero_ne_one, ↓reduceIte, one_mul] at hv
      rw [hv] at h2; linarith only [h2, hbig]
    · simp only [hS1, ↓reduceIte, neg_mul, one_mul] at hv
      rw [hv] at h1; linarith only [h1, hbig]

theorem lookup_mem {hard : List (ℕ × ℕ × ℕ)} {w : ℕ} {y : ℕ × ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The value of the word `w` of an integer: its significand shifted right by `150 - E`. -/
def intOf (w : ℕ) : ℤ :=
  if w / 2 ^ 31 = 1 then -(((2 ^ 23 + w % 2 ^ 23) / 2 ^ (150 - w / 2 ^ 23 % 256) : ℕ) : ℤ)
  else (((2 ^ 23 + w % 2 ^ 23) / 2 ^ (150 - w / 2 ^ 23 % 256) : ℕ) : ℤ)

/-- **The exact entries**: `x` is the integer `n = intOf x`, and both ends are the word of `2^n`. -/
theorem exact_ok : exp2fInHard.all (fun p => p.2.1 != p.2.2 ||
    (Mathri.Sin.decodes p.1 (intOf p.1 : ℚ) && Mathri.Sin.decodes p.2.1 ((2 : ℚ) ^ intOf p.1))) =
    true := by
  decide +kernel

/-- The inexact entries. -/
theorem inexact_eq : exp2fInHard.filter (fun p => p.2.1 != p.2.2) =
    [(0xb50a7fae, 0x3f7ffff9, 0x3f7ffffa), (0xb6a477af, 0x3f7fffc7, 0x3f7fffc8)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The listed inputs: the integers from `exact_ok`, the hard cases each from its lane checked with
no margin, strictly. -/
theorem hard_word (x : Binary32) {l h : ℕ}
    (hl : exp2fInHard.lookup (ExecFloat.Binary.toNatBits x) = some (l, h)) :
    Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) ((2 : ℝ) ^ (val x)) ∧
      (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ (2 : ℝ) ^ (val x)) := by
  have hm := lookup_mem hl
  have hx : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  by_cases hlh : l = h
  · subst hlh
    have hc := List.all_eq_true.1 exact_ok _ hm
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc
    obtain ⟨-, vw⟩ := Mathri.Sin.of_decodes hc.1
    obtain ⟨fl, vl⟩ := Mathri.Sin.of_decodes hc.2
    rw [← hx] at vw
    have e : (2 : ℝ) ^ val x = val (ExecFloat.Binary.ofNatBits l : Binary32) := by
      rw [vw, vl]; push_cast; exact Real.rpow_intCast 2 _
    refine ⟨?_, fun h => (h rfl).elim⟩
    rw [e]; exact encl_self fl
  · have hf : (ExecFloat.Binary.toNatBits x, (l, h)) ∈
        exp2fInHard.filter (fun p => p.2.1 != p.2.2) :=
      List.mem_filter.2 ⟨hm, by simpa using hlh⟩
    rw [inexact_eq] at hf
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨hw, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
    · rw [hw] at hx; subst hx
      exact hard_case (Cert.neg_spec 4 (by norm_num) (by norm_num)).1 Cert.NegM21.hard_b50a7fae
        (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    · rw [hw] at hx; subst hx
      exact hard_case (Cert.neg_spec 7 (by norm_num) (by norm_num)).1 Cert.NegM18.hard_b6a477af
        (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end Mathri.Exp2.F32.IN

namespace Mathri.TMD

/-- **The statement of the axiom `exp2f_in_tmd`, proved**, with no axiom beyond Lean's. -/
theorem exp2f_in_tmd_proved : Exp2fInTMD exp2fInHard := by
  intro x hx h1 h2 h3
  split
  · rename_i l hi hy; exact Mathri.Exp2.F32.IN.hard_word x hy
  · rename_i hy; exact Mathri.Exp2.F32.IN.far_word x hx h1 h2 h3 hy

end Mathri.TMD
