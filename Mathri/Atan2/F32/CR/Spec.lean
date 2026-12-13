/-
**The correctly rounded `atan2f`** (axiom `Mathri.TMD.atan2f_tmd`): the tiny branch rounds `G`
(`Mathri.Atan2.F32.Tiny`); elsewhere `r` is within `12·2^-53·G` of `G`, and either Ziv's test
passes (`ziv_pass`) or the accurate path rounds `G` (`a2fAcc_spec`, under the axiom). The clamp
(`a/b < 2^-61`, `r = π/2` or `π`) always passes Ziv's test, which the instance decides.
-/
module

public import Mathri.Atan2.F32.CR.AccSpec
public import Mathri.Atan2.F32.CR.Ziv
public import Mathri.Atan2.F32.CR.TMD
public import Mathri.Atan2.F32.Spec

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords AtInst ArcAccData ArcAccInst ArcLinOK atB pos_ge)

set_option exponentiation.threshold 2000

/-- Whether Ziv's test passes on `r`. -/
def zivPass (r : Binary64) : Bool :=
  decide (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZhi))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZlo))))

/-- The range of `G`. -/
theorem a2fG_bnd {xpos inv : Bool} {Q : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 1)
    (h27 : xpos = true → inv = false → 1 / 2 ^ 27 ≤ Q) :
    1 / 2 ^ 60 ≤ a2fG xpos inv Q ∧ a2fG xpos inv Q ≤ 4 := by
  have hφ0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 h0.le
  have hφ1 : Real.arctan Q ≤ Real.pi / 4 := Mathri.Real.arctan_le_pi_div_four h1
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  unfold a2fG
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    have := atan_half h0.le h1
    have h27' := h27 rfl rfl
    constructor <;> linarith only [this, h27', hφ1, hp4]
  · simp only [ite_true]
    constructor <;> linarith only [hφ0, hφ1, hp3, hp4]

/-- The bound of the table-maker's dilemma on `±f` holds on `f`. -/
private theorem tmd_abs {f s : ℝ} {k : ℕ} (hs : s = 1 ∨ s = -1)
    (h : Model.roundAt F32.fmt (s * f - |s * f| / 2 ^ k) =
      Model.roundAt F32.fmt (s * f + |s * f| / 2 ^ k)) :
    Model.roundAt F32.fmt (f - |f| / 2 ^ k) = Model.roundAt F32.fmt (f + |f| / 2 ^ k) := by
  rcases hs with rfl | rfl
  · simpa using h
  · rw [neg_one_mul, abs_neg, show -f - |f| / 2 ^ k = -(f + |f| / 2 ^ k) by ring,
      show -f + |f| / 2 ^ k = -(f - |f| / 2 ^ k) by ring, Model.roundAt_neg_nearest,
      Model.roundAt_neg_nearest, neg_inj] at h
    exact h.symm

/-- The axiom, on the magnitude `G`. -/
private theorem tmd_G {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) (h27 : 0 < F32.val x → 1 / 2 ^ 27 ≤ |F32.val y| / |F32.val x|) :
    Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x) - |a2fF (F32.val y) (F32.val x)| / 2 ^ 90) =
      Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x) + |a2fF (F32.val y) (F32.val x)| / 2 ^ 90) := by
  have h := Mathri.TMD.atan2f_tmd y x hy hx hy0 hx0 h27
  rw [atan2R_sgn hy hy0 hx0] at h
  exact tmd_abs (by split_ifs <;> simp) h

/-- The words of `accEnv`. -/
theorem accEnv_words (a b : Binary64) (xpos inv : Bool) :
    (accEnv a b xpos inv).word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ∧
      (accEnv a b xpos inv).word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) ∧
      (accEnv a b xpos inv).word 2 = (if (!xpos) then 1 else 0 : BitVec 64) ∧
      (accEnv a b xpos inv).word 3 = (if inv then 1 else 0 : BitVec 64) := by
  cases xpos <;> cases inv <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The tail of `atan2f_cr`** on `r` within `atB G` of `G`: the word of `RN(G)`. -/
private theorem a2fTailCR_spec (pool : Nat → Binary32) {W : AtWords} {D : ArcAccData} (hD : ArcAccInst D)
    (hDL : ArcLinOK D = true)
    (hZ : ∀ xpos inv : Bool, (xpos = true → inv = true) → zivPass (a2fR W xpos inv (f64w 0)) = true)
    {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) {r a b : Binary64} {xpos inv : Bool} (rf : Fin64 r)
    (re : |val r - a2fF (F32.val y) (F32.val x)| ≤ atB (a2fF (F32.val y) (F32.val x)))
    (hxp : xpos = true ↔ 0 < F32.val x)
    (va : val a = (if inv then |F32.val x| else |F32.val y|))
    (vb : val b = (if inv then |F32.val y| else |F32.val x|)) (fa : Fin64 a) (fb : Fin64 b)
    (ga : F32.OnGrid (val a)) (ha0 : 0 < val a) (hab : val a ≤ val b)
    (rq : 1 / 2 ^ 61 ≤ val a / val b ∨ r = a2fR W xpos inv (f64w 0))
    (r27 : xpos = true → inv = false → 1 / 2 ^ 27 ≤ val a / val b) :
    ∃ z : Binary32, F32.Fin32 z ∧ F32.val z = Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x)) ∧
      a2fTailCR pool D r a b xpos inv = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  have hQ0 : 0 < val a / val b := div_pos ha0 hb0
  have hQ1 : val a / val b ≤ 1 := (div_le_one hb0).2 hab
  have hG : a2fG xpos inv (val a / val b) = a2fF (F32.val y) (F32.val x) := by
    rw [va, vb]; exact a2fG_eq hx0 hy0 xpos inv hxp
  obtain ⟨hGlo, hG4⟩ := a2fG_bnd hQ0 hQ1 r27
  rw [hG] at hGlo hG4
  unfold a2fTailCR
  dsimp only
  by_cases hp : zivPass r = true
  · have hp' := hp
    unfold zivPass at hp'
    rw [decide_eq_true_eq] at hp'
    rw [ite_eq_left (by rw [decide_eq_true_eq]; exact hp')]
    obtain ⟨f, v⟩ := ziv_pass rf hGlo hG4 re hp'
    exact ⟨_, f, v, rfl⟩
  · have hp' := hp
    unfold zivPass at hp'
    rw [ite_eq_right hp']
    -- the accurate path: away from the clamp
    have hQ61 : 1 / 2 ^ 61 ≤ val a / val b := by
      by_cases hti : xpos = true ∧ inv = false
      · exact le_trans (by norm_num) (r27 hti.1 hti.2)
      · rcases rq with h | h
        · exact h
        · refine absurd (h ▸ hZ xpos inv fun h1 => ?_) hp
          cases inv
          · exact absurd ⟨h1, rfl⟩ hti
          · rfl
    have ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := le_trans (by norm_num) (pos_ge ga ha0)
    have hT := tmd_G hy hx hy0 hx0 fun hpos => by
      have hX := abs_pos.2 hx0
      cases inv
      · simp only [Bool.false_eq_true, ite_false] at va vb
        rw [← va, ← vb]; exact r27 (hxp.2 hpos) rfl
      · simp only [ite_true] at va vb
        rw [va, vb] at hab
        exact le_trans (by norm_num) ((one_le_div hX).2 hab)
    rw [← hG] at hT
    obtain ⟨hpre, f, v⟩ := a2fAcc_spec hD fa fb ha hab hQ61 xpos inv r27 (k := 90) (by norm_num) hT
    obtain ⟨w0, w1, w2, w3⟩ := accEnv_words a b xpos inv
    have ea : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
    have eb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat = ExecFloat.Binary.toNatBits b := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 b)]
    have hev := a2fAccIR_eval pool hDL (accEnv a b xpos inv) w0 w1 w2 w3 (by rw [ea, eb]; exact hpre)
    rw [ea, eb] at hev
    rw [hev]
    refine ⟨_, f, by rw [v, hG], ?_⟩
    rw [Mathri.F32.toNatBits_ofNatBits32 _ (a2fAcc_lt hpre)]

/-- **`atan2f` correctly rounded** (axiom `Mathri.TMD.atan2f_tmd`). -/
theorem atan2fG_cr (pool : Nat → Binary32) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ}
    (hI : AtInst W c1 c2 c3 d) {D : ArcAccData} (hD : ArcAccInst D) (hDL : ArcLinOK D = true)
    (hZ : ∀ xpos inv : Bool, (xpos = true → inv = true) → zivPass (a2fR W xpos inv (f64w 0)) = true) :
    Atan2Spec32CR (atan2fG (a2fGen W (a2fTailCR pool D))) := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2fG_ends _⟩
  obtain ⟨z, zf, zv, hz⟩ : ∃ z : Binary32, F32.Fin32 z ∧
      F32.val z = Model.roundAt F32.fmt (a2fF (F32.val y) (F32.val x)) ∧
      a2fGen W (a2fTailCR pool D) (wordOf x) (wordOf x &&& 0x7fffffff#32)
        (wordOf y &&& 0x7fffffff#32) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) := by
    rcases a2fGen_cases hI (a2fTailCR pool D) hx hy hx0 hy0 with h |
        ⟨r, a, b, xpos, inv, rf, re, hxp, va, vb, fa, fb, ga, -, ha0, hab, rq, r27, hz⟩
    · exact h
    · rw [hz]
      exact a2fTailCR_spec pool hD hDL hZ hy hx hy0 hx0 rf re hxp va vb fa fb ga ha0 hab rq r27
  exact shell_rn _ hy hx hy0 hx0 zf zv hz

end Mathri.Atan2
