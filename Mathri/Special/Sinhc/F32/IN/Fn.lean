/-
`sinhcf_in` (`shcInFn`), without FMA, from a binary64 `sinhc` within an ulp whose body the program calls,
in the interval shell of `sinf_in` (`Mathri.F32.absInShell`):

    |x| < the word 0x42bbeaee    the shell on `sinhc X`, `X = x` in binary64; below `2^-12`: [1, 1⁺]
                                 ([1, 1] at ±0)
    finite                       [largest finite, +∞]
    ±∞: [+∞, +∞];  NaN: [NaN, NaN]

It encloses `sinhc x` strictly, under `Mathri.TMD.sinhcf_in_tmd`, whose listed inputs are the shell's
exceptions (`shcInFn_spec`).
-/
module

public import Mathri.Special.Sinhc.Spec
public import Mathri.Special.F32.WideTMD
public import Mathri.F32.InShellSpec
public import Mathri.Special.F64.CallD
import Mathri.Special.Sinhc.F32.Fn
import Mathri.Special.Sinhc.F32.CR.Fn
import Mathri.Special.Sinhc.Real
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
public import Mathri.F32.Word
import Mathri.F32.EndsX

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F32.IN

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsWIR endsW_eq absInShell absInShellIR absInShellIR_eval wordOf
  word_and_abs tiny_test word_lt_fin hardWords inHardOK absTail_enclX)

/-- Below `2^-12`: `[1, 1]` at `±0`, `[1, 1⁺]` elsewhere. -/
def tinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
  else endsW 0x3f800000#32 0x3f800001#32

/-- `tinyF`, in the context `[ax, ux, x]`. -/
def tinyIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
    (endsWIR 0x3f800000#32 0x3f800001#32)

/-- Past the overflow word. -/
def bigF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then endsW 0x7f7fffff#32 0x7f800000#32
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `bigF`, in the context `[x]`. -/
def bigIR : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f7fffff#32 0x7f800000#32)
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- The model of the program. -/
def shcInF (s : Binary64 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42bbeaee#32).toNat then
    absInShell false tinyF (fun x => s (extF x)) ex x
  else bigF (wordOf x)

/-- The program, `s` the C function `cn`. -/
def shcInFn (name cn : String) (s : Fn1D) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Fn1I :=
  ⟨name, .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42bbeaee#32))
    (absInShellIR false tinyIR (callD cn s (.ext (v# 2))) ex H) bigIR⟩

theorem shcInFn_run (name cn : String) (s : Fn1D) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (shcInFn name cn s ex H).run x =
      ((shcInF s.run ex x).1, (shcInF s.run ex x).2.1) := by
  have h1 := absInShellIR_eval false (tiny := tinyIR) (tinyF := tinyF)
    (ker := callD cn s (.ext (v# 2))) (kerF := fun x => s.run (extF x))
    (fun x => by
      simp only [tinyIR, tinyF, Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW])
    (fun x => rfl) ex H x
  unfold Exp.eval at h1
  unfold Fn1I.run shcInFn shcInF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1]
  unfold wordOf
  split_ifs with h
  · rfl
  · unfold bigIR bigF
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsWIR, endsW]

/-- The tiny path encloses `sinhc x` strictly. -/
theorem tiny_enclX {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (tinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (sinhcR (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨o1, o2⟩ := F32.one_spec
  unfold tinyF
  rw [word_and_abs _ hw]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) _
    rw [s4 hz, sinhcR, ite_eq_left rfl, ← o2]
    exact F32.enclX_self o1
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  simp only [hz', ite_false, endsW_eq]
  show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800001) _
  have ha : 0 < |F32.val x| := abs_pos.2 (s3 hz)
  refine F32.enclX_one ?_ ?_
  · rw [← sinhcR_abs, sinhcR_of_ne ha.ne', lt_div_iff₀ ha, one_mul]
    exact Real.self_lt_sinh_iff.2 ha
  · have h1 := (abs_le.1 (sinhc_small (ht.le.trans (by norm_num)))).1
    have h2 := mul_self_le_mul_self ha.le ht.le
    rw [← sq_abs] at h1
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]

/-- **The strict enclosure of `sinhc x`** on finite inputs. -/
theorem shcIn_enclX {s : Binary64 → Binary64} (hs : SinhcSpec64 s 0)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.WideInTMD sinhcR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x42bbeaed) hard)
    (hhard : inHardOK false (shcInF s ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (shcInF s ex x).1 (shcInF s ex x).2.1 (sinhcR (F32.val x)) := by
  have e2 : (0x42bbeaee#32).toNat = 0x42bbeaee := rfl
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x42bbeaee#32).toNat
  · have hf := word_lt_fin hx
    have hG : shcInF s ex x = absInShell false tinyF (fun x => s (extF x)) ex x := by
      rw [shcInF, ite_eq_left hb]
    rw [F32.ax_toNat, e2] at hb
    by_cases ht : |F32.val x| < 1 / 4096
    · have ht' := (tiny_test hx).2 ht
      rw [hG]
      unfold absInShell
      simp only [hf, ht', ite_true]
      exact tiny_enclX hx ht
    have ht' : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat := fun h => ht ((tiny_test hx).1 h)
    have hlo : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      have := F32.ax_toNat x
      unfold wordOf at this
      rw [this] at ht'
      exact not_lt.1 ht'
    refine absTail_enclX (F := sinhcR) (B := fun t => Mathri.TMD.wideInB (sinhcR t))
      (fun t => by simp [sinhcR_neg]) (fun t => by simp [Mathri.TMD.wideInB, sinhcR_neg])
      hx (v := s (extF x))
      (by rw [hG]; unfold absInShell; simp only [hf, ht', ite_true, ite_false])
      (htmd _ (F32.abs_fin hx) (by rw [F32.toNatBits_abs32]; omega)) (fun hp => ?_) hw hex hhard
    obtain ⟨kf, kb, kh⟩ := CR.ker_close hs hx hb
    have h1 := one_le_sinhcR (F32.val x)
    exact F32.wideMain kf kb (by rw [abs_of_pos (by linarith only [h1])]; exact kh)
      (by linarith only [h1]) hp
  · rw [shcInF, ite_eq_right hb]
    rw [F32.ax_toNat, e2] at hb
    unfold bigF
    rw [ite_eq_left (F32.fin_ax hx), endsW_eq]
    exact F32.enclX_big (big_ge hx hb)

/-- **`sinhcf_in`**, under its axiom, with its listed inputs as exceptions. -/
theorem shcInFn_spec {s : Fn1D} (hs : SinhcSpec64 s.run 0) (name cn : String)
    {ex : List (BitVec 32 × BitVec 32)} {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.WideInTMD sinhcR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x42bbeaed) hard)
    (hhard : inHardOK false (shcInF s.run ex) hard = true) :
    SinhcSpec32In (shcInFn name cn s ex H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [shcInFn_run]; exact shcIn_enclX hs hw hex htmd hhard hx
  · rw [shcInFn_run]; unfold shcInF bigF; simp +decide only [ite_true, ite_false, endsW]
  · rw [shcInFn_run]; unfold shcInF bigF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := F32.nan_ax hx
    rw [shcInFn_run]; unfold shcInF bigF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide

end Mathri.Special.Sinhc.F32.IN
