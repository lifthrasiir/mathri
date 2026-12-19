/-
The interval CellPoly `sinpif` and `cospif` (`Mathri.Pi.F32.IN.CellFn`) in every mode: the ends of
the kernel's binary64, of an exception's and of the tiny product enclose `F(x)` strictly
(`pc_kernel_in`, `pc_exc_in`, `pcSin_tiny_in`), as `pc_kernel`, `pc_exc`, `pcSin_tiny` show it
rounds in each mode. The exceptions `EIn` of the interval programs hold those of the correctly
rounded ones and their hard inputs (`PCExcIn`), so that every binary64 the ends come from lies
strictly inside the cell of `|F(x)|`.
-/
module

public import Mathri.Pi.F32.IN.CellFn
public import Mathri.Pi.F32.CR.CellPoly.Round
public import Mathri.Pi.F32.CR.CellPoly.Tiny
public import Mathri.Pi.F32.CR.CellPoly.SinSpec
public import Mathri.F32.EndsSel
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Every word of `E` and of `hard` is a word of `EIn`. -/
def pcCover (E : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) (EIn : List (ℕ × ℕ)) : Bool :=
  (hard.all fun p => EIn.any fun q => q.1 == p.1) && (E.all fun p => EIn.any fun q => q.1 == p.1)

/-- **The exceptions of the interval program**: checked as those of the correctly rounded one
(`PCOK`), with a perfect hash, and covering its exceptions and hard inputs. -/
structure PCExcIn (cos : Bool) (lo : ℕ) (E : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ))
    (EIn near : List (ℕ × ℕ)) (H : Mathri.IR.ExHash) : Prop where
  excOK : pcExcOK lo near EIn = true
  excSgnOK : ∀ m : Mode, pcExcSgn cos m EIn = true
  hashOK : cpHashOK H EIn = true
  cover : pcCover E hard EIn = true

/-- An input no word of `EIn` names is no hard input and no exception of `E`. -/
theorem pcExcIn_cover {cos : Bool} {lo : ℕ} {E : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn near : List (ℕ × ℕ)} {H : Mathri.IR.ExHash} (hi : PCExcIn cos lo E hard EIn near H)
    {x : Binary32}
    (hE : ∀ p ∈ EIn, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 p.1) :
    ¬ (∃ p ∈ hard, p.1 = ExecFloat.Binary.toNatBits x) ∧
      ¬ (∃ p ∈ E, p.1 = ExecFloat.Binary.toNatBits x) := by
  have hc := hi.cover
  simp only [pcCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨q, hq, e'⟩ := hc.1 p hp
    exact hE q hq (by rw [e', e])
  · rintro ⟨p, hp, e⟩
    obtain ⟨q, hq, e'⟩ := hc.2 p hp
    exact hE q hq (by rw [e', e])

/-- `sin(πr)` is at least `2^-149` on `[2^-52, 1/2]`. -/
theorem pc_sin_lo {r : ℝ} (h0 : 2 ^ (-52 : ℤ) ≤ r) (h1 : r ≤ 1 / 2) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sin (Real.pi * r) := by
  have hpi := Real.pi_pos
  have hr0 : 0 ≤ r := le_trans (by positivity) h0
  have hj := Real.mul_le_sin (x := Real.pi * r) (by positivity) (by nlinarith)
  have e : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
  rw [e] at hj
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 * 2 ^ (-52 : ℤ) := by norm_num
  linarith

private theorem sign_iff {g Y S : ℝ} (hg : g = 1 ∨ g = -1) (hY : 0 < Y) (hS : 0 < S) :
    g * Y < 0 ↔ g * S < 0 := by
  rcases hg with rfl | rfl
  · simp only [one_mul]; exact ⟨fun h => absurd h (not_lt.2 hY.le), fun h => absurd h (not_lt.2 hS.le)⟩
  · constructor <;> intro _ <;> linarith

private theorem abs_sgn {g Y : ℝ} (hg : g = 1 ∨ g = -1) : |g * Y| = |Y| := by
  rcases hg with rfl | rfl <;> simp

/-- `pcExcIn` gives `k` off `E`, else the ends of the listed binary64. -/
theorem pcExcIn_cases (m : Mode) (E : List (ℕ × ℕ)) (ux : BitVec 32) (k : F32.Ends32) :
    (pcExcIn m E ux k = k ∧ ∀ p ∈ E, ux ≠ BitVec.ofNat 32 p.1) ∨
      ∃ p ∈ E, ux = BitVec.ofNat 32 p.1 ∧ pcExcIn m E ux k = F32.tail2FM m (f64w p.2) := by
  cases h : cpLook E ux with
  | none =>
    exact Or.inl ⟨by simp only [pcExcIn, h], fun p hp e => F32.cpLook_none' h p hp e.symm⟩
  | some z =>
    obtain ⟨p, hp, e1, e2⟩ := F32.cpLook_some' h
    exact Or.inr ⟨p, hp, e1.symm, by simp only [pcExcIn, h, e2]⟩

set_option maxHeartbeats 1000000 in
/-- **The ends of the kernel's result enclose `F(x)`**, on the reduced path with `2^-52 ≤ r ≤ 1/2`,
for an input that is no exception of `EIn` (which lists the hard inputs too). -/
theorem pc_kernel_in {cos : Bool} {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {ε : ℚ} {lo : ℕ}
    {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {skip : List ℕ}
    (h : PCOK cos P c cs N ε lo E near hard skip) {F : ℝ → ℝ} {flo fhi : ℝ} {q : ℕ}
    (hax : Mathri.TMD.PifCell F flo fhi q near) {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash}
    (hi : PCExcIn cos lo E hard EIn near H) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hE : ∀ p ∈ EIn, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 p.1)
    (hFa : |F (|F32.val x|)| = |F (F32.val x)|)
    (h0 : 0 < |F32.val x|) (hlo : flo ≤ |F32.val x|) (hhi : |F32.val x| < fhi)
    (hq : ∀ k : ℤ, q * |F32.val x| ≠ k)
    (hrf : Fin64 (pcR cos m x)) (hr0 : 2 ^ (-52 : ℤ) ≤ val (pcR cos m x))
    (hr1 : val (pcR cos m x) ≤ 1 / 2)
    (hK : ∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧ val (pcR cos m x) = pcRR cos (|F32.val x| - K))
    (hF : F (F32.val x) = pcSgn (pcSg cos m x) * Real.sin (Real.pi * val (pcR cos m x))) :
    F32.EnclX
      (F32.tail2FM m (pcSigned (pcSg cos m x) (pcKer m (f64w P.c) (P.cs.map f64w) (pcR cos m x)))).1
      (F32.tail2FM m (pcSigned (pcSg cos m x) (pcKer m (f64w P.c) (P.cs.map f64w) (pcR cos m x)))).2.1
      (F (F32.val x)) := by
  have hcov := pcExcIn_cover hi hE
  obtain ⟨hyf, hyq, hys⟩ := pcKer_rel m h.ker hrf hr0 hr1
  generalize hr : pcR cos m x = r at hrf hr0 hr1 hK hF hyf hyq hys ⊢
  generalize hy : pcKer m (f64w P.c) (P.cs.map f64w) r = y at hyf hyq hys ⊢
  generalize hsg : pcSg cos m x = sg at hF ⊢
  have hS149 := pc_sin_lo hr0 hr1
  have hp52 : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have hS : 0 < Real.sin (Real.pi * val r) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity)
      (by nlinarith [Real.pi_pos])
  generalize hSd : Real.sin (Real.pi * val r) = S at hS hF hys hS149
  have hB : (0 : ℝ) ≤ 1 / 2 ^ 49 * S := by positivity
  have hy0 : 0 < val y := by
    obtain ⟨a1, -⟩ := abs_le.1 hys
    have : 1 / 2 ^ 49 * S < S := by linarith only [hS]
    linarith only [a1, this]
  have hFS : |F (F32.val x)| = S := by
    rw [hF, abs_sgn (pcSgn_eq sg), abs_of_pos hS]
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F (F32.val x)| := by rw [hFS]; exact hS149
  have hFS' : |F (|F32.val x|)| = S := hFa.trans hFS
  obtain ⟨haf, hav⟩ := pcSigned_spec sg hyf
  have hav' : val (pcSigned sg y) = pcSgn sg * val y := hav
  have hsgn : val (pcSigned sg y) < 0 ↔ F (F32.val x) < 0 := by
    rw [hav', hF]; exact sign_iff (pcSgn_eq sg) hy0 hS
  have haabs : |val (pcSigned sg y)| = val y := by
    rw [hav', abs_sgn (pcSgn_eq sg), abs_of_pos hy0]
  have hmax : val y ≤ F32.maxR := by
    have hS1 : S ≤ 1 := hSd ▸ Real.sin_le_one _
    have hM : (2 : ℝ) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    obtain ⟨-, a2⟩ := abs_le.1 hys
    have : 1 / 2 ^ 49 * S ≤ 1 := by linarith only [hS1]
    linarith only [a2, this, hS1, hM]
  have hax' := pc_axiom hax hx h0 hlo hhi hq
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellB at hn1 hn2
    rw [hFS'] at hn1 hn2
    obtain ⟨a1, a2⟩ := abs_le.1 hys
    exact F32.tail2M_enclX_cell_signed m (n := n) haf (by rw [haabs]; exact hmax) h149 hsgn
      (by rw [haabs]; linarith only [hn1, a1]) (by rw [haabs]; linarith only [hn2, a2])
      (by rw [hFS]; linarith only [hn1, hB]) (by rw [hFS]; linarith only [hn2, hB])
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [hFS'] at hn1 hn2
    by_cases hh : ∃ p ∈ hard, p.1 = ExecFloat.Binary.toNatBits x
    · exact absurd (hcov.1 hh) (by simp)
    · have hw := F32.bits32_lt x
      have hs : skip.contains (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false := by
        by_contra hc
        have hc' : skip.contains (ExecFloat.Binary.toNatBits x % 2 ^ 31) = true := by
          simpa using hc
        have := all_mem h.skipOK (by simpa using hc')
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_append, List.mem_map] at this
        have hor : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
            ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 := by
          omega
        have hin : ∀ w, ((∃ a ∈ hard, a.1 = w) ∨ ∃ a ∈ E, a.1 = w) →
            w = ExecFloat.Binary.toNatBits x → False := by
          rintro w (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) e
          · exact hh ⟨p, hp, e⟩
          · exact hcov.2 ⟨p, hp, e⟩
        rcases hor with e | e
        · exact hin _ this.1 e.symm
        · exact hin _ this.2 e.symm
      obtain ⟨K, hK1, hKr⟩ := hK
      have hxa := F32.val_abs hx
      rw [← F32.toNatBits_abs32] at hl hs
      rw [← hxa] at hK1 hKr
      rw [h.dec.1, h.dec.2, hKr] at hyq
      obtain ⟨b1, b2⟩ := pcNearOK_spec h.nearOK (mem_of_lookup hl) hs hK1 hyq
      exact F32.tail2M_enclX_cell_signed m (n := n) haf (by rw [haabs]; exact hmax) h149 hsgn
        (by rw [haabs]; exact b1) (by rw [haabs]; exact b2) (by rw [hFS]; exact hn1)
        (by rw [hFS]; exact hn2)

set_option maxHeartbeats 1000000 in
/-- **The ends of an exception enclose `F(x)`**: its `z` lies in the cell of `|F(x)|`, with the sign
of `F(x)`. -/
theorem pc_exc_in {cos : Bool} {lo : ℕ} {E near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {EIn : List (ℕ × ℕ)} {H : Mathri.IR.ExHash}
    (hi : PCExcIn cos lo E hard EIn near H) {F : ℝ → ℝ} {flo fhi : ℝ} {q : ℕ}
    (hax : Mathri.TMD.PifCell F flo fhi q near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    {p : ℕ × ℕ} (hp : p ∈ EIn) (hw : ExecFloat.Binary.toNatBits x = p.1)
    (hFa : |F (|F32.val x|)| = |F (F32.val x)|)
    (h0 : 0 < |F32.val x|) (hlo : flo ≤ |F32.val x|) (hhi : |F32.val x| < fhi)
    (hq : ∀ k : ℤ, q * |F32.val x| ≠ k)
    (hr52 : 2 ^ (-52 : ℤ) ≤ val (pcR cos m x)) (hr1 : val (pcR cos m x) ≤ 1 / 2)
    (hF : F (F32.val x) = pcSgn (pcSg cos m x) * Real.sin (Real.pi * val (pcR cos m x))) :
    F32.EnclX (F32.tail2FM m (f64w p.2)).1 (F32.tail2FM m (f64w p.2)).2.1 (F (F32.val x)) := by
  have hr0 : 0 < val (pcR cos m x) := lt_of_lt_of_le (by positivity) hr52
  have hS149 := pc_sin_lo hr52 hr1
  have hS : 0 < Real.sin (Real.pi * val (pcR cos m x)) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity)
      (by nlinarith [Real.pi_pos])
  generalize Real.sin (Real.pi * val (pcR cos m x)) = S at hS hF hS149
  have hFS : |F (F32.val x)| = S := by
    rw [hF, abs_sgn (pcSgn_eq _), abs_of_pos hS]
  have hFS' : |F (|F32.val x|)| = S := hFa.trans hFS
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F (F32.val x)| := by rw [hFS]; exact hS149
  have hsg := all_mem (hi.excSgnOK m) hp
  simp only [decide_eq_true_eq] at hsg
  rw [← hw, ExecFloat.Binary.ofNatBits_toNatBits] at hsg
  have he := all_mem hi.excOK hp
  simp only [Bool.and_eq_true] at he
  obtain ⟨-, he⟩ := he
  have hax' := pc_axiom hax hx h0 hlo hhi hq
  rw [hw] at hax'
  generalize near.lookup (p.1 % 2 ^ 31) = o at hax' he
  cases o with
  | none => exact absurd he (by simp)
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    rw [hFS'] at hn1 hn2
    simp only [Bool.and_eq_true] at he
    obtain ⟨hz, hs⟩ := he
    obtain ⟨zf, z1, z2, zmax⟩ := pcInCellAbs_spec hz
    generalize hqz : ExecFloat.Binary.toRat? (f64w p.2) = oq at hs
    cases oq with
    | none => exact absurd hs (by simp)
    | some qz =>
      simp only [decide_eq_true_eq] at hs
      have hv : val (f64w p.2) = qz := ExecFloat.Binary.toReal_of_toRat?_eq_some hqz
      have hsgn : val (f64w p.2) < 0 ↔ F (F32.val x) < 0 := by
        rw [hv, Rat.cast_lt_zero, hs, hF, hsg]
        unfold pcSgn
        split_ifs with h1 h2 h2
        · simp only [neg_mul, one_mul, Left.neg_neg_iff]; exact ⟨fun _ => hS, fun _ => h1⟩
        · exact absurd rfl h2
        · simp at h2
        · simp only [one_mul]; exact ⟨fun e => absurd e h1, fun e => absurd e (not_lt.2 hS.le)⟩
      exact F32.tail2M_enclX_cell_signed m zf zmax h149 hsgn z1 z2 (by rw [hFS]; exact hn1)
        (by rw [hFS]; exact hn2)
private theorem pi64_err' :
    |((884279719003555 / 281474976710656 : ℚ) : ℝ) - Real.pi| ≤ 1 / 2 ^ 52 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; push_cast; constructor <;> norm_num <;> linarith

/-- `sin` near zero: within `t³/6` of `t`, and at least `t - t³/6` in magnitude. -/
private theorem sin_small' (X : ℝ) :
    |Real.sin (Real.pi * X) - Real.pi * X| ≤ (Real.pi * |X|) ^ 3 / 6 ∧
      Real.pi * |X| - (Real.pi * |X|) ^ 3 / 6 ≤ |Real.sin (Real.pi * X)| := by
  have key : ∀ T : ℝ, 0 ≤ T → |Real.sin T - T| ≤ T ^ 3 / 6 ∧ T - T ^ 3 / 6 ≤ |Real.sin T| := by
    intro T hT
    rcases hT.lt_or_eq with hT | hT
    · have a1 := Real.sin_gt_sub_cube hT
      have a2 := Real.sin_le hT.le
      have hp : 0 ≤ T ^ 3 := by positivity
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      exact le_trans (by linarith) (le_abs_self _)
    · subst hT; simp
  have e : |Real.sin (Real.pi * X) - Real.pi * X| =
      abs (Real.sin (Real.pi * |X|) - Real.pi * |X|) ∧
      |Real.sin (Real.pi * X)| = |Real.sin (Real.pi * |X|)| := by
    rcases abs_choice X with h | h <;> rw [h]
    · exact ⟨rfl, rfl⟩
    · rw [mul_neg, Real.sin_neg, abs_neg,
        show -Real.sin (Real.pi * X) - -(Real.pi * X) = -(Real.sin (Real.pi * X) - Real.pi * X) by
          ring, abs_neg]
      exact ⟨rfl, rfl⟩
  rw [e.1, e.2]
  exact key _ (by have := Real.pi_pos; positivity)

/-- Within `e < |s|` of `s`: the same sign, and the magnitude within `e` of `|s|`. -/
private theorem near_sign' {y s e : ℝ} (h : |y - s| ≤ e) (he : e < |s|) :
    (y < 0 ↔ s < 0) ∧ |s| - e ≤ |y| ∧ |y| ≤ |s| + e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; rw [abs_zero] at he; linarith [abs_nonneg (y - 0)]) with hs | hs
  · rw [abs_of_neg hs] at he ⊢
    have hy : y < 0 := by linarith
    rw [abs_of_neg hy]
    exact ⟨⟨fun _ => hs, fun _ => hy⟩, by linarith, by linarith⟩
  · rw [abs_of_pos hs] at he ⊢
    have hy : 0 < y := by linarith
    rw [abs_of_pos hy]
    exact ⟨⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 hs.le)⟩, by linarith,
      by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **The ends at the tiny inputs of `sinpif`** enclose `sin(πx)` in every mode. -/
theorem pcSin_tiny_in {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near)
    (hnt : pcNoTiny near = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) :
    F32.EnclX (F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))).1
      (F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))).2.1 (Real.sin (Real.pi * F32.val x)) := by
  have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ha0; exact absurd ha0 (by omega)
  have hA0 : 0 < |F32.val x| := abs_pos.2 hX0
  have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
    rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
  have hAm := pc_min hx hX0
  obtain ⟨hef, hev⟩ := extM_spec m hx
  obtain ⟨hpf, hpv⟩ := pc_pi64
  have hpe := pi64_err'
  have hb : |val (extM m x) * val (f64w wPCPi)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hev, hpv, abs_mul]
    have : |((884279719003555 / 281474976710656 : ℚ) : ℝ)| ≤ 4 := by norm_num [abs_le]
    have h29 : (2 : ℝ) ^ (-29 : ℤ) ≤ 1 := by norm_num
    calc |F32.val x| * |((884279719003555 / 281474976710656 : ℚ) : ℝ)| ≤ 1 * 4 :=
          mul_le_mul (by linarith) this (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by
          rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num
  obtain ⟨hyf, hye⟩ := mulM_err m hef hpf hb
  simp only [mul64M]
  generalize ExecFloat.Binary.mul (extM m x) (f64w wPCPi) m = y at hyf hye ⊢
  rw [hev, hpv] at hye
  generalize hA : |F32.val x| = A at hA0 hA1 hAm
  generalize hpq : ((884279719003555 / 281474976710656 : ℚ) : ℝ) = pq at hye hpe
  obtain ⟨s1, s2⟩ := sin_small' (F32.val x)
  rw [hA] at s1 s2
  generalize hs : Real.sin (Real.pi * F32.val x) = s at s1 s2
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hA1' : A < 1 / 2 ^ 29 := by
    rw [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-29 : ℤ) by norm_num]; exact hA1
  have hAm' : 1 / 2 ^ 149 ≤ A := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact hAm
  clear hA1 hAm
  have hA2 : A * A ≤ 1 / 2 ^ 58 := by
    have := mul_le_mul hA1'.le hA1'.le hA0.le (by norm_num)
    linarith only [this]
  have hT3 : (Real.pi * A) ^ 3 / 6 ≤ A * (11 / 2 ^ 58) := by
    have h1 : (Real.pi * A) ^ 3 = Real.pi ^ 3 * (A * A) * A := by ring
    have h2 : Real.pi ^ 3 ≤ 4 ^ 3 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith only [hpi2]) 3
    rw [h1]
    have : Real.pi ^ 3 * (A * A) ≤ 4 ^ 3 * (1 / 2 ^ 58) :=
      mul_le_mul h2 hA2 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right this hA0.le
    linarith only [this, hA0]
  have hη : 2 * η ≤ A * (1 / 2 ^ 60) := by
    have : (2 : ℝ) * η ≤ 1 / 2 ^ 1074 := by norm_num
    generalize 2 * η = H at this ⊢
    linarith only [this, hAm']
  have hXA : |F32.val x * pq| ≤ A * 4 := by
    rw [abs_mul, hA]
    have : |pq| ≤ 4 := by rw [← hpq]; norm_num [abs_le]
    exact mul_le_mul_of_nonneg_left this hA0.le
  have hXe : |F32.val x * pq - Real.pi * F32.val x| ≤ A * (1 / 2 ^ 52) := by
    rw [show F32.val x * pq - Real.pi * F32.val x = F32.val x * (pq - Real.pi) by ring, abs_mul, hA]
    exact mul_le_mul_of_nonneg_left hpe hA0.le
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have herr : |val y - s| ≤ A * (6 / 2 ^ 52) := by
    have t1 := abs_sub_le (val y) (F32.val x * pq) s
    have t2 := abs_sub_le (F32.val x * pq) (Real.pi * F32.val x) s
    have t3 : 2 * u * |F32.val x * pq| ≤ 1 / 2 ^ 52 * (A * 4) := by
      rw [hu]; exact mul_le_mul_of_nonneg_left hXA (by norm_num)
    generalize 2 * u = U at hye t3
    generalize 2 * η = H at hye hη
    have s1' : |Real.pi * F32.val x - s| ≤ (Real.pi * A) ^ 3 / 6 := by rw [abs_sub_comm]; exact s1
    linarith only [t1, t2, t3, hye, hη, hXe, s1', hT3, hA0]
  have hpA : 3.14 * A ≤ Real.pi * A := mul_le_mul_of_nonneg_right hpi1.le hA0.le
  have hsA : A * 3 ≤ |s| := by linarith only [s2, hT3, hpA, hA0]
  have hlt : A * (6 / 2 ^ 52) < |s| := by linarith only [hsA, hA0]
  obtain ⟨hsg, hy1, hy2⟩ := near_sign' herr hlt
  -- the axiom's cell
  have hq : ∀ k : ℤ, ((2 : ℕ) : ℝ) * |F32.val x| ≠ k := by
    intro k hk
    rw [hA] at hk
    have h1 : (0 : ℝ) < k := by push_cast at hk; linarith
    have h2 : (k : ℝ) < 1 := by
      push_cast at hk
      have : A < 1 / 2 := by linarith only [hA1']
      linarith only [hk, this]
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hax' := pc_axiom hax hx (hA ▸ hA0) (hA ▸ hA0.le)
    (by rw [hA]; linarith only [hA1']) hq
  have hFa : |Real.sin (Real.pi * |F32.val x|)| = |s| := by
    rw [← hs]
    rcases abs_choice (F32.val x) with e | e <;> rw [e]
    rw [mul_neg, Real.sin_neg, abs_neg]
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | some n =>
    have := all_mem hnt (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellB at hn1 hn2
    rw [hFa] at hn1 hn2
    have hB : A * (6 / 2 ^ 52) ≤ 1 / 2 ^ 49 * |s| := by linarith only [hsA, hA0]
    have hs1 : |s| ≤ 1 := by rw [← hs]; exact Real.abs_sin_le_one _
    have hM : (2 : ℝ) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    have hB1 : A * (6 / 2 ^ 52) ≤ 1 := by linarith only [hB, hs1]
    have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |s| := by
      rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; linarith only [hsA, hAm']
    exact F32.tail2M_enclX_cell_signed m (n := n) hyf (by linarith only [hy2, hs1, hB1, hM]) h149 hsg
      (by linarith only [hy1, hn1, hB]) (by linarith only [hy2, hn2, hB])
      (by linarith only [hn1, abs_nonneg s]) (by linarith only [hn2, abs_nonneg s])

end Mathri.Pi
