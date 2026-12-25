/-
`sincpif_in` (`spcInFn`), without FMA, from a binary64 `sincpi` within an ulp whose body the program calls.
With `X = x` in binary64:

    |x| < 2^-14     [1⁻, 1] ([1, 1] at ±0)
    finite          the ends of `sinf_in` from `sincpi X` (`Mathri.F32.absTailF`)
    ±∞: [+0, +0];  NaN: [NaN, NaN]

It encloses `sincpi x` strictly, under `Mathri.TMD.sincpif_in_tmd`, whose listed inputs are the exceptions
(`spcInFn_spec`). At a nonzero integer the binary64 value is a zero, and so are both ends.
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.F32.WideTMD
public import Mathri.F32.InShellSpec
public import Mathri.F32.Word
public import Mathri.Special.F64.CallD
import Mathri.Special.Sincpi.F32.CR.Fn
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
import Mathri.F32.EndsX
import Mathri.F64.Class
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.IN

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsWIR endsW_eq absTailF absTailIR absTailIR_eval absExF wordOf
  hardWords inHardOK absTail_enclX exWordF exNone exWordF_look)

/-- The model of the program. -/
def spcInF (s : Binary64 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x38800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
    else endsW 0x3f7fffff#32 0x3f800000#32
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    absTailF false ex (wordOf x) (wordOf x &&& 0x7fffffff#32) (s (extF x))
  else if (wordOf x &&& 0x7fffffff#32) = 0x7f800000#32 then endsW 0#32 0#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The program, `s` the C function `cn`. -/
def spcInFn (name cn : String) (s : Fn1D) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Fn1I :=
  ⟨name, .let_ "" (.bits (v# 0)) (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x38800000#32))
      (.ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
        (endsWIR 0x3f7fffff#32 0x3f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.let_ "" (callD cn s (.ext (v# 2))) (absTailIR false H ex))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0#32 0#32)
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))))⟩

theorem spcInFn_run (name cn : String) (s : Fn1D) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (spcInFn name cn s ex H).run x =
      ((spcInF s.run ex x).1, (spcInF s.run ex x).2.1) := by
  unfold Fn1I.run spcInFn spcInF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, absTailIR_eval, callD_eval, endsWIR]
  unfold wordOf endsW
  split_ifs <;> rfl

/-- The words of the axiom: `2^-14 ≤ x < 2^23`, `x` not an integer. -/
def inDom (w : ℕ) : Prop := 0x38800000 ≤ w ∧ w ≤ 0x4affffff ∧
  ∀ n : ℤ, F32.val (ExecFloat.Binary.ofNatBits w : Binary32) ≠ n

/-- The listed inputs do not give a zero, so that no integer is among them. -/
def noZero (s : Binary64 → Binary64) (hard : List (ℕ × ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.toNatBits (s (extF (ExecFloat.Binary.ofNatBits p.1))) % 2 ^ 63 != 0

theorem mem_of_lookup3 {l : List (ℕ × ℕ × ℕ)} {a : ℕ} {b : ℕ × ℕ} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    rw [List.lookup_cons] at h
    by_cases hc : a = c
    · subst hc; simp at h; simp [h]
    · rw [show (a == c) = false by simpa using hc] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Both ends from a zero are zeros. -/
theorem tail_zero {v : Binary64} (f : Fin64 v) (h : val v = 0) :
    ∃ z : Binary32, F32.tailF v = (z, z, ()) ∧ F32.Fin32 z ∧ F32.val z = 0 := by
  have hw : ExecFloat.Binary.toNatBits v % 2 ^ 63 = 0 := by
    by_contra hc
    exact (val_word_sign v f).2.2.1 hc h
  have hb := toNatBits_lt64 v
  have : ExecFloat.Binary.toNatBits v = 0 ∨ ExecFloat.Binary.toNatBits v = 2 ^ 63 := by omega
  rw [← ExecFloat.Binary.ofNatBits_toNatBits v]
  rcases this with e | e <;> rw [e]
  · refine ⟨ExecFloat.Binary.ofNatBits 0, by decide +kernel, ?_⟩
    exact F32.zero_of_magword (by decide +kernel)
  · refine ⟨ExecFloat.Binary.ofNatBits (2 ^ 31), by decide +kernel, ?_⟩
    exact F32.zero_of_magword (by decide +kernel)

/-- **The strict enclosure of `sincpi x`** on finite inputs. -/
theorem spcIn_enclX {s : Binary64 → Binary64} (hs : SincpiSpec64 s 0)
    {ex : List (BitVec 32 × BitVec 32)} {hard : List (ℕ × ℕ × ℕ)} (hw : hardWords hard = true)
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.WideInTMD sincpiR inDom hard)
    (hz : noZero s hard = true)
    (hhard : inHardOK false (spcInF s ex) hard = true) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (spcInF s ex x).1 (spcInF s ex x).2.1 (sincpiR (F32.val x)) := by
  have e1 : (0x38800000#32).toNat = 0x38800000 := rfl
  have hf := F32.fin_ax hx
  have hax := F32.ax_toNat x
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x38800000
  · have h := (CR.side hx).1 h1
    unfold spcInF
    rw [hax, e1, ite_eq_left h1, show (1#32).toNat = 1 from rfl]
    by_cases h0 : F32.val x = 0
    · have hz0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
      rw [hz0, ite_eq_left (by norm_num), endsW_eq]
      obtain ⟨o1, o2⟩ := F32.one_spec
      have := F32.enclX_self o1
      rwa [o2, show (1 : ℝ) = sincpiR (F32.val x) by
        rw [h0]; unfold sincpiR; rw [mul_zero, Real.sinc_zero]] at this
    · rw [ite_eq_right (by
        intro hc
        exact h0 ((F32.val_word_sign x hx).2.2.2 (by omega))), endsW_eq]
      refine F32.enclX_one_lo (CR.near_one h) ?_
      have hp : 0 < Real.pi * |F32.val x| := mul_pos Real.pi_pos (abs_pos.2 h0)
      rw [← CR.sincpiR_abs]
      unfold sincpiR
      rw [Real.sinc_of_ne_zero hp.ne', div_lt_one hp]
      exact Real.sin_lt hp
  · have h := (CR.side hx).2 h1
    have hG : spcInF s ex x = absTailF false ex (wordOf x) (wordOf x &&& 0x7fffffff#32) (s (extF x)) := by
      unfold spcInF
      rw [ite_eq_right (by rw [hax, e1]; exact h1), ite_eq_left hf]
    obtain ⟨kf, ki, kn⟩ := CR.ker_close hs hx h
    by_cases hn : ∃ n : ℤ, F32.val x = n
    · -- an integer: no exception, and two zeros
      obtain ⟨v0, F0⟩ := ki hn
      have hskip : exWordF ex (wordOf x &&& 0x7fffffff#32) = exNone := by
        rw [exWordF_look, exLook_none]
        · rfl
        · intro p hp he
          have h2 := List.all_eq_true.1 hex p hp
          rw [he, hax, Option.isSome_iff_exists] at h2
          obtain ⟨y, hy⟩ := h2
          have h3 := List.all_eq_true.1 hz _ (mem_of_lookup3 hy)
          have fa := F32.abs_fin hx
          have va := F32.val_abs hx
          have hn' : ∃ n : ℤ, F32.val (ExecFloat.Binary.abs x) = n := by
            obtain ⟨n, hn⟩ := hn
            exact ⟨|n|, by rw [va, hn]; push_cast; rfl⟩
          obtain ⟨kf', ki', -⟩ := CR.ker_close hs fa (by rw [va, abs_abs]; exact h)
          rw [← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits, bne_iff_ne] at h3
          exact (val_word_sign _ kf').2.2.1 h3 (ki' hn').1
      obtain ⟨z, hz1, hz2, hz3⟩ := tail_zero kf v0
      have : spcInF s ex x = (z, z, ()) := by
        rw [hG]
        unfold absTailF absExF
        rw [hskip, ite_eq_left rfl, ite_self, hz1]
      rw [this, F0, ← hz3]
      exact F32.enclX_self hz2
    · have hn' : ∀ n : ℤ, F32.val x ≠ n := fun n e => hn ⟨n, e⟩
      have hws := CR.word_small hx hn'
      refine absTail_enclX (F := sincpiR) (B := fun t => Mathri.TMD.wideInB (sincpiR t))
        (fun t => by simp [CR.sincpiR_neg]) (fun t => by simp [Mathri.TMD.wideInB, CR.sincpiR_neg])
        hx (v := s (extF x)) hG
        (htmd _ (F32.abs_fin hx) ⟨by rw [F32.toNatBits_abs32]; omega, by rw [F32.toNatBits_abs32]; omega,
          fun n e => by
            rw [ExecFloat.Binary.ofNatBits_toNatBits, F32.val_abs hx] at e
            rcases abs_choice (F32.val x) with h' | h' <;> rw [h'] at e
            · exact hn' n e
            · exact hn' (-n) (by push_cast; linarith only [e])⟩) (fun hp => ?_) hw hex hhard
      obtain ⟨F0, kb⟩ := kn hn'
      exact F32.wideMain kf kb ((CR.le_one _).trans (by norm_num)) F0 hp

/-- **`sincpif_in`**, under its axiom, with its listed inputs as exceptions. -/
theorem spcInFn_spec {s : Fn1D} (hs : SincpiSpec64 s.run 0) (name cn : String)
    {ex : List (BitVec 32 × BitVec 32)} {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hw : hardWords hard = true) (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.WideInTMD sincpiR inDom hard)
    (hz : noZero s.run hard = true)
    (hhard : inHardOK false (spcInF s.run ex) hard = true) :
    SincpiSpec32In (spcInFn name cn s ex H).run := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [spcInFn_run]; exact spcIn_enclX hs hw hex htmd hz hhard hx
  · rw [spcInFn_run]; unfold spcInF; simp +decide only [ite_true, ite_false, endsW]
  · rw [spcInFn_run]; unfold spcInF; simp +decide only [ite_true, ite_false, endsW]
  · have h1 := F32.nan_ax hx
    rw [spcInFn_run]; unfold spcInF
    rw [ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun h => h1 (lt_of_lt_of_le h (by decide))),
      ite_eq_right (fun e => by rw [e] at h1; exact h1 (by decide))]
    decide

end Mathri.Special.Sincpi.F32.IN
