/-
`sinhf_in`, `coshf_in` and `tanhf_in` (`Mathri.Sinh.F32.IN.Fn`) enclose their functions strictly
(`F32.EnclX`), given the strict axioms of `Mathri.Sinh.F32.IN.TMD`.

* The kernels of `mathri_<f>f_cr` are within `c·2^-53·|F|` of `F` and below `2^128·(1 - 2^-21)`
  (`sinhKer_spec`, `coshKer_spec`, `tanhKer_spec`), so their values round to finite binary32 numbers;
  the axioms' `2^-150` keeps `+0` away from `F` (`kerMain`).
* The main paths take their ends from `F32.absTail_enclX` with the axiom at `|x|` (`sinh`
  and `tanh` odd, `cosh` even), and below `2^-12` from the tiny paths (`Mathri.Real.sinh_tiny`,
  `tanh_tiny_pos`, `cosh_tiny`).
* Past the main paths: `|sinh x|, cosh x ≥ 2^128` (`big_of_ge`), enclosed by the largest finite
  binary32 and `∞`; `1 - 2^-27 ≤ tanh |x| < 1` from `10` up, enclosed by `1` and its neighbour.
-/
module

public import Mathri.Sinh.F32.IN.Fn
public import Mathri.Sinh.F32.IN.TMD
public import Mathri.Sinh.F32.Spec
public import Mathri.Atan.F32.IN.Spec
import Mathri.Real.HypTiny
import Mathri.F32.Decode
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats
open Mathri.F32 (absInShell absInShell_zero absTail_enclX encl_neg hardWords inHardOK tinyAboveF
  tinyAbove_enclX tinyBelowF tinyBelow_enclX tiny_test word_lt_fin)
open Mathri.F32 (Ends32 encl_max endsW endsW_eq word32_lit word_and_abs)
open Mathri.F32 (ax_toNat fin_ax nan_ax word32_toNat wordOf wordOf_toNat)
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (signedKerF signedKer_close)

set_option maxRecDepth 8000

/-! ## Kernels -/

/-- The facts on a kernel value that the shells need, from its bound `c·2^-53·|F|`, for a value below
`2^128·(1 - 2^-21)`. -/
theorem kerMain {v : Binary64} {F c : ℝ} (kf : Fin64 v) (kb : |val v - F| ≤ c / 2 ^ 53 * |F|)
    (hv : |val v| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) (hF0 : F ≠ 0)
    (hp : ∀ y : Binary32, F32.Fin32 y → |F32.val y - F| ≤ Mathri.TMD.hypInB c F → F32.val y = F) :
    Fin64 v ∧ F32.Fin32 (rndF v) ∧ F32.val (rndF v) = Model.roundAt F32.fmt (val v) ∧
      |val v - F| ≤ Mathri.TMD.hypInB c F ∧ (val v = 0 ∨ F32.val (rndF v) ≠ 0) := by
  obtain ⟨rf, rv⟩ := rnd_spec_max kf (by rw [F32.posMax_eq]; refine hv.trans ?_; norm_num)
  have hB : c / 2 ^ 53 * |F| ≤ Mathri.TMD.hypInB c F := by
    unfold Mathri.TMD.hypInB; have : (0 : ℝ) < 1 / 2 ^ 150 := by positivity
    linarith only [this]
  refine ⟨kf, rf, rv, kb.trans hB, .inr (rv ▸ F32.rn_ne_zero ?_)⟩
  by_contra hz
  rw [not_lt] at hz
  obtain ⟨h0f, h0v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  apply hF0
  have := hp _ h0f (by
    rw [h0v, Rat.cast_zero, zero_sub, abs_neg]
    have e : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    have := abs_sub_abs_le_abs_sub F (val v)
    rw [abs_sub_comm] at this
    rw [e] at hz
    unfold Mathri.TMD.hypInB
    linarith only [this, hz, kb])
  rw [h0v, Rat.cast_zero] at this
  exact this.symm

/-- The magnitude of a signed kernel value is the kernel's. -/
theorem signedKer_abs {ker : BitVec 32 → Binary64} {x : Binary32}
    (kf : Fin64 (ker (wordOf x &&& 0x7fffffff#32))) :
    |val (signedKerF ker x)| = |val (ker (wordOf x &&& 0x7fffffff#32))| := by
  unfold signedKerF
  split_ifs
  · rfl
  · rw [F64.val_neg kf, abs_neg]

/-- A nonnegative-ish kernel value below the threshold, from its bound against `F ≥ 0`. -/
private theorem ker_abs_le {K F B : ℝ} (_hF : 0 ≤ F) (hb : |K - F| ≤ B) (hBF : B ≤ F)
    (hK : K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) : |K| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  have := (abs_le.1 hb).1
  rw [abs_of_nonneg (by linarith only [this, hBF])]; exact hK

/-! ## Enclosures between neighbours -/

/-- **A strict enclosure by two nonzero neighbours**: `v` strictly between `lo` and `hi`, with no
binary32 strictly between them. -/
private theorem enclX_open {lo hi : Binary32} {v : ℝ} (fl : F32.Fin32 lo) (fh : F32.Fin32 hi)
    (h1 : F32.val lo < v) (h2 : v < F32.val hi)
    (hgap : ∀ z : Binary32, F32.Fin32 z → F32.val lo < F32.val z → F32.val hi ≤ F32.val z)
    (hl0 : F32.val lo ≠ 0) (hh0 : F32.val hi ≠ 0) : F32.EnclX lo hi v := by
  refine F32.enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z hz hlo hhi => ?_⟩
    (fun z hz e => ?_) (fun _ _ e => absurd e hl0) (fun _ _ e => absurd e hh0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fl) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fh) (by decide)
    have := hgap z hz hlo; linarith only [this, hhi]
  · have := hgap z hz (e ▸ h1); linarith only [this, e, h2]

/-- `[M, +∞]` encloses strictly every value from `2^128` up. -/
private theorem enclX_big {f : ℝ} (h : 2 ^ 128 ≤ f) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hE := encl_max (f := f) (by rw [hMv]; push_cast; linarith only [h])
  refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h]))
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_pos (by positivity)] at this
    have : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith
  · rw [hMv] at e; norm_num at e

/-- `[-∞, -M]` encloses strictly every value from `-2^128` down. -/
private theorem enclX_nbig {f : ℝ} (h : f ≤ -2 ^ 128) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0xff800000) (ExecFloat.Binary.ofNatBits 0xff7fffff) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -((2 ^ 24 - 1) * 2 ^ 104))
    (by decide +kernel)
  have hE := encl_neg (encl_max (f := -f) (by
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [v]; push_cast; linarith only [h]))
  rw [neg_neg, show -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff800000 by decide,
    show -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff7fffff by decide] at hE
  refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h])) (fun _ _ e => ?_)
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_neg (by
      have : (0 : ℝ) < 2 ^ 128 := by positivity
      linarith only [this, h])] at this
    have : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith
  · rw [hMv] at e; norm_num at e

/-! ## Shared facts on the shells -/

/-- On a finite `x` below the word `lim`, a shell on `lim` is the trig shell. -/
private theorem lim_main {lim : BitVec 32} {x : Binary32} {A B : Ends32}
    (h : (wordOf x &&& 0x7fffffff#32).toNat < lim.toNat) :
    (if (wordOf x &&& 0x7fffffff#32).toNat < lim.toNat then A else B) = A := ite_eq_left h

/-! ## `sinhf_in` -/

/-- **The strict enclosure of `sinh x`** on finite inputs. -/
private theorem sinhIn_enclX {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 28 Real.sinh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) hard)
    (hhard : inHardOK true (sinhInF S ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (sinhInF S ex x).1 (sinhInF S ex x).2.1 (Real.sinh (F32.val x)) := by
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat
  · have hr := abs_le_thr hx hb
    have hf := word_lt_fin hx
    have hG : sinhInF S ex x = absInShell true tinyAboveF (signedKerF (sinhKerF S)) ex x := by
      rw [sinhInF, sinhInG, ite_eq_left hb]
    by_cases ht : |F32.val x| < 1 / 4096
    · have ht' := (tiny_test hx).2 ht
      rw [hG]
      unfold absInShell
      simp only [hf, ht', ite_true]
      exact tinyAbove_enclX Real.sinh_neg (fun t h0 h1 => Mathri.Real.sinh_tiny h0 h1) hx ht
    have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
    have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
    have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
    refine absTail_enclX (F := Real.sinh) (B := fun t => Mathri.TMD.hypInB 28 (Real.sinh t))
      (fun t => by simp [Real.sinh_neg]) (fun t => by simp [Mathri.TMD.hypInB, Real.sinh_neg, abs_neg])
      hx (v := signedKerF (sinhKerF S) x)
      (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
      (htmd _ (F32.abs_fin hx) (by rw [va]; exact ⟨hlo, hr⟩)) (fun hp => ?_) hw hex hhard
    have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
    obtain ⟨kf0, kb0, kh⟩ := sinhKer_spec hI hx hr hx0
    obtain ⟨kf, kb⟩ := signedKer_close Real.sinh_neg hx ⟨kf0, kb0⟩
    have hs0 : 0 ≤ Real.sinh |F32.val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
    rw [← Real.abs_sinh] at kb
    refine kerMain kf kb ?_ (fun e => hx0 (Real.sinh_eq_zero.1 e)) hp
    rw [signedKer_abs kf0]
    exact ker_abs_le hs0 kb0 (by
      have : (28 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      nlinarith only [this, hs0]) kh
  · have hge := thr_ge hx hb
    have hbig := (big_of_ge hge).1
    rw [sinhInF, sinhInG, ite_eq_right hb]
    unfold bigF
    rw [ite_eq_left (fin_ax hx), wordOf_toNat]
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    by_cases hs : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat
    · rw [ite_eq_left hs, endsW_eq]
      have hx0 : 0 ≤ F32.val x := s1 hs
      rw [abs_of_nonneg hx0] at hbig
      exact enclX_big hbig
    · rw [ite_eq_right hs, endsW_eq]
      have hx0 : F32.val x ≤ 0 := s2 (by exact Nat.le_of_not_lt hs)
      rw [abs_of_nonpos hx0, Real.sinh_neg] at hbig
      exact enclX_nbig (by linarith only [hbig])

/-- **`sinhf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem sinhInFn_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 28 Real.sinh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) hard)
    (hhard : inHardOK true (sinhInF S ex) hard = true) :
    SinhSpec32In (sinhInFn S ex name H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [sinhInFn_run]; exact sinhIn_enclX hI hw hex htmd hhard hx
  · rw [sinhInFn_run]; unfold sinhInF sinhInG bigF; simp +decide only [ite_true, ite_false, endsW]
  · rw [sinhInFn_run]; unfold sinhInF sinhInG bigF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := nan_ax hx
    rw [sinhInFn_run]; unfold sinhInF sinhInG bigF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide
  · have hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
      rw [ax_toNat]
      have := (F32.val_word_sign x hx)
      have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra h; exact this.2.2.1 h h0
      rw [hz]; decide
    rw [sinhInFn_run, sinhInF, sinhInG, ite_eq_left hb]
    have := absInShell_zero true (signedKerF (sinhKerF S)) ex (tiny := tinyAboveF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyAboveF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## `coshf_in` -/

/-- The tiny path of `cosh`: `[1, 1⁺]` encloses `cosh x` strictly, `[1, 1]` at `±0`. -/
private theorem coshTiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (coshTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (coshTinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (Real.cosh (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨o1, o2⟩ := F32.one32_spec
  unfold coshTinyF
  rw [word_and_abs _ hw]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) _
    rw [s4 hz, Real.cosh_zero, ← o2]
    exact F32.enclX_self o1
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  simp only [hz', ite_false, endsW_eq]
  show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800001) _
  obtain ⟨c1, c2⟩ := Mathri.Real.cosh_tiny (s3 hz) ht
  obtain ⟨n1, n2⟩ := F32.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by decide +kernel)
  have hN := F32.next_spec o1 (by rw [o2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  refine enclX_open o1 n1 (by rw [o2]; exact c1) (by rw [n2]; push_cast; exact c2)
    (fun z hz hzl => (hN.2 z hz hzl).2) (by rw [o2]; norm_num) (by rw [n2]; norm_num)

/-- **The strict enclosure of `cosh x`** on finite inputs. -/
private theorem coshIn_enclX {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : Mathri.Exp.EfInst S.E c1 c2 c3 c4 c5 n il)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 6 Real.cosh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) hard)
    (hhard : inHardOK false (coshInF S ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (coshInF S ex x).1 (coshInF S ex x).2.1 (Real.cosh (F32.val x)) := by
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat
  · have hr := abs_le_thr hx hb
    have hf := word_lt_fin hx
    have hG : coshInF S ex x = absInShell false coshTinyF (absKerF (coshKerF S)) ex x := by
      rw [coshInF, coshInG, ite_eq_left hb]
    by_cases ht : |F32.val x| < 1 / 4096
    · have ht' := (tiny_test hx).2 ht
      rw [hG]
      unfold absInShell
      simp only [hf, ht', ite_true]
      exact coshTiny_enclX hx ht
    have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
    have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
    have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
    refine absTail_enclX (F := Real.cosh) (B := fun t => Mathri.TMD.hypInB 6 (Real.cosh t))
      (fun t => by simp [Real.cosh_neg]) (fun t => by simp [Mathri.TMD.hypInB, Real.cosh_neg])
      hx (v := absKerF (coshKerF S) x)
      (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
      (htmd _ (F32.abs_fin hx) (by rw [va]; exact ⟨hlo, hr⟩)) (fun hp => ?_) hw hex hhard
    obtain ⟨kf, kb, kh⟩ := coshKer_spec hI hx hr
    have hc0 := Real.cosh_pos (F32.val x)
    have kb' : |val (absKerF (coshKerF S) x) - Real.cosh (F32.val x)| ≤
        6 / 2 ^ 53 * |Real.cosh (F32.val x)| := by
      rw [abs_of_pos hc0]
      refine kb.trans ?_
      have : (5 : ℝ) / 2 ^ 53 ≤ 6 / 2 ^ 53 := by norm_num
      nlinarith only [this, hc0]
    refine kerMain kf kb' (ker_abs_le hc0.le kb (by
      have : (5 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      nlinarith only [this, hc0]) kh) hc0.ne' hp
  · have hge := thr_ge hx hb
    have hbig := (big_of_ge hge).2
    rw [Real.cosh_abs] at hbig
    rw [coshInF, coshInG, ite_eq_right hb]
    unfold bigEvenF
    rw [ite_eq_left (fin_ax hx), endsW_eq]
    exact enclX_big hbig

/-- **`coshf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem coshInFn_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : Mathri.Exp.EfInst S.E c1 c2 c3 c4 c5 n il)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 6 Real.cosh (fun t => 1 / 4096 ≤ t ∧ t ≤ 11719932 / 131072) hard)
    (hhard : inHardOK false (coshInF S ex) hard = true) :
    CoshSpec32In (coshInFn S ex name H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [coshInFn_run]; exact coshIn_enclX hI hw hex htmd hhard hx
  · rw [coshInFn_run]; unfold coshInF coshInG bigEvenF; simp +decide only [ite_true, ite_false, endsW]
  · rw [coshInFn_run]; unfold coshInF coshInG bigEvenF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := nan_ax hx
    rw [coshInFn_run]; unfold coshInF coshInG bigEvenF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide

/-! ## `tanhf_in` -/

/-- From `10` up, `[1⁻, 1]` encloses `tanh |x|` strictly, and `[-1, -1⁺]` its negation. -/
private theorem tanhBig_enclX {t : ℝ} (h : 10 ≤ t) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f7fffff) (ExecFloat.Binary.ofNatBits 0x3f800000)
      (Real.tanh t) ∧
    F32.EnclX (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0xbf7fffff)
      (Real.tanh (-t)) := by
  obtain ⟨g1, g2⟩ := Mathri.Real.tanh_ge_ten h
  obtain ⟨o1, o2⟩ := F32.one32_spec
  obtain ⟨m1, m2⟩ := F32.mone32_spec
  obtain ⟨p1, p2⟩ := F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24) (by decide +kernel)
  obtain ⟨q1, q2⟩ := F32.of_decodes (w := 0xbf7fffff) (q := -(1 - 1 / 2 ^ 24))
    (by decide +kernel)
  have hP := F32.prev_spec (.inl ⟨o1, by rw [o2]; norm_num⟩)
  rw [word32_lit _ (by norm_num)] at hP
  have hN := F32.next_neg m1 (by rw [m2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  have e27 : (1 : ℝ) - 1 / 2 ^ 24 < 1 - 1 / 2 ^ 27 := by norm_num
  constructor
  · refine enclX_open p1 o1 (by rw [p2]; push_cast; linarith only [e27, g1]) (by rw [o2]; exact g2)
      (fun z hz hzl => ?_) (by rw [p2]; norm_num) (by rw [o2]; norm_num)
    by_contra hc
    have := hP.2.2.2 z hz (.inr (not_le.1 hc))
    linarith only [this, hzl]
  · rw [Real.tanh_neg]
    have hq : F32.val (ExecFloat.Binary.ofNatBits 0xbf7fffff : Binary32) = -(1 - 1 / 2 ^ 24) := by
      rw [q2]; push_cast; ring
    refine enclX_open m1 q1 (by rw [m2]; linarith only [g2]) (by rw [hq]; linarith only [e27, g1])
      (fun z hz hzl => hN.2.2 z hz hzl) (by rw [m2]; norm_num) (by rw [q2]; norm_num)

/-- `|x| < 10` below the word of `10`. -/
private theorem lt_ten {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) : |F32.val x| < 10 := by
  rw [ax_toNat] at h
  have := F32.word_lt_le32 hx (c := 0x41200000) (by norm_num) h
  have hw : F32.wordAbs32 (0x41200000 - 1) = 10 - 1 / 2 ^ 20 := by
    unfold F32.wordAbs32; norm_num
  rw [hw] at this
  linarith only [this]

/-- `|x| ≥ 10` from the word of `10` up. -/
private theorem ge_ten {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) : 10 ≤ |F32.val x| := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  rw [hw, ← ax_toNat] at hc
  have h' : 0x41200000 ≤ (wordOf x &&& 0x7fffffff#32).toNat := by
    have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x41200000 := h
    omega
  rcases Nat.lt_or_ge 0x41200000 (wordOf x &&& 0x7fffffff#32).toNat with h1 | h1
  · exact (hc.2.2 h1).le
  · exact (hc.2.1 (by omega)).ge

/-- **The strict enclosure of `tanh x`** on finite inputs. -/
private theorem tanhIn_enclX {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 36 Real.tanh (fun t => 1 / 4096 ≤ t ∧ t < 10) hard)
    (hhard : inHardOK true (tanhInF S ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (tanhInF S ex x).1 (tanhInF S ex x).2.1 (Real.tanh (F32.val x)) := by
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat
  · have hr := lt_ten hx hb
    have hf := word_lt_fin hx
    have hG : tanhInF S ex x = absInShell true tinyBelowF (signedKerF (tanhKerF S)) ex x := by
      rw [tanhInF, tanhInG, ite_eq_left hb]
    by_cases ht : |F32.val x| < 1 / 4096
    · have ht' := (tiny_test hx).2 ht
      rw [hG]
      unfold absInShell
      simp only [hf, ht', ite_true]
      exact tinyBelow_enclX Real.tanh_neg (fun t h0 h1 => Mathri.Real.tanh_tiny_pos h0 h1) hx ht
    have hlo : 1 / 4096 ≤ |F32.val x| := not_lt.1 ht
    have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
    have va : F32.val (ExecFloat.Binary.abs x) = |F32.val x| := F32.val_abs hx
    refine absTail_enclX (F := Real.tanh) (B := fun t => Mathri.TMD.hypInB 36 (Real.tanh t))
      (fun t => by simp [Real.tanh_neg]) (fun t => by simp [Mathri.TMD.hypInB, Real.tanh_neg, abs_neg])
      hx (v := signedKerF (tanhKerF S) x)
      (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
      (htmd _ (F32.abs_fin hx) (by rw [va]; exact ⟨hlo, hr⟩)) (fun hp => ?_) hw hex hhard
    have hx0 : F32.val x ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
    obtain ⟨kf0, kb0⟩ := tanhKer_spec hI hx hb hx0
    obtain ⟨kf, kb⟩ := signedKer_close Real.tanh_neg hx ⟨kf0, kb0⟩
    have hs0 : 0 ≤ Real.tanh |F32.val x| := tanh_nonneg' (abs_nonneg _)
    have habs : |Real.tanh (F32.val x)| = Real.tanh |F32.val x| := by
      rcases le_total 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (tanh_nonneg' h)]
      · have := tanh_nonneg' (neg_nonneg.2 h)
        rw [Real.tanh_neg] at this
        rw [abs_of_nonpos h, Real.tanh_neg, abs_of_nonpos (by linarith only [this])]
    rw [← habs] at kb
    have hne : Real.tanh (F32.val x) ≠ 0 := by
      intro e; rw [e, abs_zero] at habs
      have : 0 < Real.tanh |F32.val x| := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.2 (abs_pos.2 hx0)) (Real.cosh_pos _)
      linarith only [this, habs]
    refine kerMain kf kb ?_ hne hp
    rw [signedKer_abs kf0]
    have h1 := Real.tanh_lt_one |F32.val x|
    obtain ⟨k1, k2⟩ := abs_le.1 kb0
    have hm : 36 / 2 ^ 53 * Real.tanh |F32.val x| ≤ Real.tanh |F32.val x| :=
      mul_le_of_le_one_left hs0 (by norm_num)
    have hm0 : 0 ≤ 36 / 2 ^ 53 * Real.tanh |F32.val x| := by positivity
    rw [abs_of_nonneg (by linarith only [k1, hm])]
    have : (2 : ℝ) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by norm_num
    linarith only [h1, hm, k2, this]
  · have hge := ge_ten hx hb
    obtain ⟨e1, e2⟩ := tanhBig_enclX hge
    rw [tanhInF, tanhInG, ite_eq_right hb]
    unfold bigF
    rw [ite_eq_left (fin_ax hx), wordOf_toNat]
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    by_cases hs : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat
    · rw [ite_eq_left hs, endsW_eq]
      rw [abs_of_nonneg (s1 hs)] at e1
      exact e1
    · rw [ite_eq_right hs, endsW_eq]
      rw [abs_of_nonpos (s2 (Nat.le_of_not_lt hs)), neg_neg] at e2
      exact e2

/-- **`tanhf_in`**, given the strict axiom, with its hard cases as exceptions. -/
theorem tanhInFn_spec {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.HypInTMD 36 Real.tanh (fun t => 1 / 4096 ≤ t ∧ t < 10) hard)
    (hhard : inHardOK true (tanhInF S ex) hard = true) :
    TanhSpec32In (tanhInFn S ex name H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanhInFn_run]; exact tanhIn_enclX hI hw hex htmd hhard hx
  · rw [tanhInFn_run]; unfold tanhInF tanhInG bigF; simp +decide only [ite_true, ite_false, endsW]
  · rw [tanhInFn_run]; unfold tanhInF tanhInG bigF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := nan_ax hx
    rw [tanhInFn_run]; unfold tanhInF tanhInG bigF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide
  · have hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat := by
      rw [ax_toNat]
      have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
      rw [hz]; decide
    rw [tanhInFn_run, tanhInF, tanhInG, ite_eq_left hb]
    have := absInShell_zero true (signedKerF (tanhKerF S)) ex (tiny := tinyBelowF)
      (fun x hx h0 => ?_) hx h0
    · simp only [Prod.mk.injEq] at this ⊢; exact this
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold tinyBelowF
    rw [word_and_abs _ hw, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Sinh
