/-
The fast path of the binary32 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`) in round-to-nearest,
with FMA, in front of a program `s` that keeps the promise on every input:

    ux = bits(x)
    if 2^-12 ≤ |x| < 2^20:  y = the row kernel (`Mathri.Special.Cot.kerFmaIR`), within 2^-42 of the function
        _cr:  (float)y if y is not near a midpoint of binary32, else s(x)
        _in:  the two binary32 around y if y is not near a binary32, else s(x)
    else s(x)

The tests look at the low 29 bits of the word of `y`, which give its place between two binary32. About one
input in `2^16` goes on to `s`, which has the cell axiom and the exceptions: the fast path needs neither.
-/
module

public import Mathri.Special.Cot.F32.IN.AnyTry
public import Mathri.F32.TruncEnds
public import Mathri.F32.TruncFast
public import Mathri.F32.Directed
import Mathri.F32.Dual
import Mathri.F32.Decode
public import Mathri.Special.Cot.F32.CR.Mid
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.IR.RenameMode

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.IR Mathri.F32 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

/-- `2^-12 ≤ |x| < 2^20`, in the context `[ux, x]`. -/
def midCondIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 rMid.lo)))
    (.word (BitVec.ofNat 32 (rMid.hi - rMid.lo)))

/-- The row kernel. In the lanes of a vector outside the range it takes `2^-12`. -/
def midKerIR (k : Kind) : Exp [.u32, .f32] .f64 :=
  .let_ "xs" (.ite midCondIR (v# 1) (.f32 rMid.lo)) ((kerFmaIR k).rename maskRen)

/-- The program `s` on the argument `x`. -/
def slowCallIR {Γ : List Ty} {t : Ty} (name : String) (s : Exp [.f32] t) (x : Exp Γ .f32) : Exp Γ t :=
  .call (ps := [.f32]) (params := ["x"]) name .dontCare s (.tcons x .tnil)

/-- `mathri_<f>f_cr`: `s` behind the fast path. -/
def frontCRFn (k : Kind) (slowName : String) (s : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.ite midCondIR
      (.note (.rem "2^-12 <= |x| < 2^20: one binary64 value y within 2^-42 of the function.") <|
       .let_ "y" (midKerIR k)
        (.note (.rem "The low 29 bits of y tell its place between two floats. Away from the midpoint, y
            rounds") <|
         .note (.rem "as the function does.") <|
         .let_ "b" (.bits64 (v# 0))
          (.ite (.expect (.ult (.word 0x1fff#32)
              (.and (.iadd (.trunc (v# 0)) (.word 0xf0001000#32)) (.word 0x1fffffff#32))) true)
            (.rnd (v# 1))
            (slowCallIR slowName s.body (v# 3)))))
      (slowCallIR slowName s.body (v# 1)))⟩

/-- `mathri_<f>f_in`: `s` behind the fast path. -/
def frontInFn (k : Kind) (slowName : String) (s : Fn1I) (name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.ite midCondIR
      (.note (.rem "2^-12 <= |x| < 2^20: one binary64 value y within 2^-42 of the function.") <|
       .let_ "y" (midKerIR k) (truncIR wT (v# 0) (slowCallIR slowName s.body (v# 3))))
      (slowCallIR slowName s.body (v# 1)))⟩

/-! ## Their models -/

/-- The word of `x`. -/
private noncomputable abbrev uw (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

private theorem midKer_evalM (k : Kind) (x : Binary32) (h : rMid.mag (uw x)) :
    (midKerIR k).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (uw x) (.cons x .nil)) =
      kerFma k .nearest x := by
  have hr : ∀ (y : Binary32) (ux : BitVec 32), ((kerFmaIR k).rename maskRen).evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) = kerFma k .nearest y :=
    fun y ux => by
      rw [Exp.rename_evalM .nearest _ (kerFmaIR k) maskRen (.cons ux (.cons y .nil)) _ (by
        intro t v
        rcases v with _ | (_ | v)
        · rfl
        · rfl
        · exact nomatch v), kerFmaIR_evalM]
  unfold Range.mag at h
  simp only [midKerIR, midCondIR, Exp.evalM, Env.get, decide_eq_true_eq, hr]
  rw [ite_eq_left h]

private theorem midCond_evalM (x : Binary32) :
    midCondIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (uw x) (.cons x .nil)) =
      decide (rMid.mag (uw x)) := by
  unfold midCondIR Range.mag
  rfl

private theorem frontCR_run (k : Kind) (slowName : String) (s : Fn1) (name : String) (x : Binary32) :
    (frontCRFn k slowName s name).run x =
      if rMid.mag (uw x) then
        if midOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerFma k .nearest x))) = true then
          F64.rndF (kerFma k .nearest x)
        else s.run x
      else s.run x := by
  rw [← Fn1.runM_nearest, ← Fn1.runM_nearest s]
  unfold frontCRFn Fn1.runM slowCallIR
  simp only [Exp.evalM, Env.get, Env.pushT, midCond_evalM, decide_eq_true_eq]
  by_cases h : rMid.mag (uw x)
  swap
  · rw [ite_eq_right h, ite_eq_right h]
    rfl
  rw [ite_eq_left h, ite_eq_left h, midKer_evalM k x h]
  unfold midOK
  simp only [decide_eq_true_eq]
  rfl

private theorem frontIn_run (k : Kind) (slowName : String) (s : Fn1I) (name : String) (x : Binary32) :
    (frontInFn k slowName s name).run x =
      if rMid.mag (uw x) then truncF wT (kerFma k .nearest x) (s.run x) else s.run x := by
  have hc : ∀ (y : Binary64) (b : BitVec 64),
      (slowCallIR slowName s.body (v# 3) : Exp [.u64, .f64, .u32, .f32] _).evalM .nearest
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons y (.cons (uw x) (.cons x .nil)))) =
          ((s.run x).1, (s.run x).2, ()) := fun _ _ => by
    rw [← Fn1I.runM_nearest]
    rfl
  have hs : (slowCallIR slowName s.body (v# 1) : Exp [.u32, .f32] _).evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (uw x) (.cons x .nil)) =
        ((s.run x).1, (s.run x).2, ()) := by
    rw [← Fn1I.runM_nearest]
    rfl
  have key : (frontInFn k slowName s name).body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) =
      if rMid.mag (uw x) then
        ((truncF wT (kerFma k .nearest x) (s.run x)).1, (truncF wT (kerFma k .nearest x) (s.run x)).2, ())
      else ((s.run x).1, (s.run x).2, ()) := by
    unfold frontInFn
    simp only [Exp.evalM, Env.get, midCond_evalM, decide_eq_true_eq, hs]
    split_ifs with h
    · exact truncIR_evalM .nearest _ wT (midKer_evalM k x h) fun b => hc _ b
    · rfl
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM
  rw [key]
  split_ifs <;> rfl

/-! ## The proofs -/

/-- In the range of the fast path. -/
private theorem mid_range {x : Binary32} (h : rMid.mag (uw x)) :
    Fin32 x ∧ 1 / 4096 ≤ |F32.val x| ∧ |F32.val x| < 1048576 := by
  have hw := bits32_lt x
  unfold Range.mag rMid at h
  dsimp only at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have a : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000 := by omega
  have hx : Fin32 x := fin_of_magword (b.trans_le (by norm_num))
  have e1 : wordAbs32 0x39800000 = 1 / 4096 := by unfold wordAbs32; norm_num
  have e2 : wordAbs32 0x49800000 = 1048576 := by unfold wordAbs32; norm_num
  refine ⟨hx, ?_, e2 ▸ (word_cmp32 hx (by norm_num)).1 b⟩
  obtain ⟨-, c2, c3⟩ := word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [← e1]
  rcases a.eq_or_lt with h | h
  · exact (c2 h.symm).ge
  · exact (c3 h).le

/-- The values of the kernel, for the tests. -/
private theorem mid_ker (k : Kind) {x : Binary32} (h : rMid.mag (uw x)) :
    Fin32 x ∧ F32.val x ≠ 0 ∧ KerOK (kerFma k .nearest x) (k.F (F32.val x)) ∧
      |k.F (F32.val x)| ≤ 2 ^ (126 : ℤ) := by
  obtain ⟨hx, lo, hi⟩ := mid_range h
  have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) lo)
  have K := kerFma_spec k .nearest hx lo hi
  refine ⟨hx, h0, K, ?_⟩
  obtain ⟨-, -, fy, e⟩ := K
  obtain ⟨hs32, hc32, -⟩ := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact lo)
    (by norm_num; exact hi)
  have s0 : 0 < |Real.sin (F32.val x)| := lt_of_lt_of_le (by positivity) hs32
  have c0 : 0 < |Real.cos (F32.val x)| := lt_of_lt_of_le (by positivity) hc32
  have bnd : ∀ a b : ℝ, |a| ≤ 1 → 1 / 2 ^ 100 ≤ |b| → |a / b| ≤ 2 ^ (126 : ℤ) := by
    intro a b ha hb
    have b0 : 0 < |b| := lt_of_lt_of_le (by positivity) hb
    rw [abs_div, div_le_iff₀ b0]
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 ^ (126 : ℤ))
    refine ha.trans (le_trans ?_ this)
    norm_num
  have sl : 1 / 2 ^ 100 ≤ |Real.sin (F32.val x)| := le_trans (by norm_num) hs32
  have cl : 1 / 2 ^ 100 ≤ |Real.cos (F32.val x)| := le_trans (by norm_num) hc32
  cases k
  · change |Real.cos (F32.val x) / Real.sin (F32.val x)| ≤ _
    exact bnd _ _ (Real.abs_cos_le_one _) sl
  · change |1 / Real.sin (F32.val x)| ≤ _
    exact bnd _ _ abs_one.le sl
  · change |1 / Real.cos (F32.val x)| ≤ _
    exact bnd _ _ abs_one.le cl

/-- **`_cr`**: the value of `s`, or the rounding of the function. -/
theorem frontCR_spec (k : Kind) (slowName : String) (s : Fn1) (name : String) (x : Binary32) :
    (frontCRFn k slowName s name).run x = s.run x ∨
      (Fin32 x ∧ F32.val x ≠ 0 ∧ (2 : ℝ) ^ (-120 : ℤ) ≤ |k.F (F32.val x)| ∧
        Fin32 ((frontCRFn k slowName s name).run x) ∧
        F32.val ((frontCRFn k slowName s name).run x) = Model.roundAt F32.fmt (k.F (F32.val x))) := by
  rw [frontCR_run]
  split_ifs with h hc
  · obtain ⟨hx, h0, ⟨y1, -, fy, e⟩, y2⟩ := mid_ker k h
    obtain ⟨fr, vr⟩ := mid_rn fy y1 y2 e hc
    exact Or.inr ⟨hx, h0, y1, fr, vr⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- **`_in`**: the ends of `s`, or a strict enclosure of the function, if those of `s` are. -/
theorem frontIn_spec (k : Kind) (slowName : String) (s : Fn1I) (name : String)
    (hs : ∀ x : Binary32, Fin32 x → F32.val x ≠ 0 → EnclX (s.run x).1 (s.run x).2 (k.F (F32.val x)))
    (x : Binary32) :
    (frontInFn k slowName s name).run x = s.run x ∨
      (Fin32 x ∧ F32.val x ≠ 0 ∧
        EnclX ((frontInFn k slowName s name).run x).1 ((frontInFn k slowName s name).run x).2
          (k.F (F32.val x))) := by
  rw [frontIn_run]
  split_ifs with h
  swap
  · exact Or.inl rfl
  obtain ⟨hx, h0, ⟨y1, y2, fy, e⟩, -⟩ := mid_ker k h
  refine Or.inr ⟨hx, h0, ?_⟩
  set y := kerFma k .nearest x
  set Y := k.F (F32.val x)
  have hY0 := abs_nonneg Y
  have t1 := abs_sub_abs_le_abs_sub (F64.val y) Y
  have t2 := abs_sub_abs_le_abs_sub Y (F64.val y)
  rw [abs_sub_comm] at t2
  have s1 : 1 / 2 ^ 42 * |Y| ≤ 1 / 4 * |Y| := mul_le_mul_of_nonneg_right (by norm_num) hY0
  have p1 : (2 : ℝ) ^ (-120 : ℤ) = 32 * 2 ^ (-125 : ℤ) := by
    rw [show (-120 : ℤ) = -125 + 5 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have q1 : (0 : ℝ) < 2 ^ (-125 : ℤ) := zpow_pos (by norm_num) _
  have q2 : (0 : ℝ) < 2 ^ (127 : ℤ) := zpow_pos (by norm_num) _
  have hY2 : |Y| ≤ 2 * |F64.val y| := by linarith only [t2, e, s1, hY0]
  refine trunc_enclX (T := wT) (by decide) (by decide) (ε := 1 / 2 ^ 41) fy ?_ ?_ (by norm_num)
    (by rw [show wT.toNat = 4096 from rfl]; norm_num) (by norm_num) ?_ (hs x hx h0)
  · linarith only [t2, e, s1, y1, p1, q1, hY0]
  · linarith only [t1, e, s1, y2, q2, hY0]
  · refine e.trans ?_
    linarith only [hY2]

/-! ## The promises -/

open Mathri.Tgamma (nzero32) in
private theorem zeros : F32.val zero32 = 0 ∧ F32.val nzero32 = 0 := by
  constructor
  · obtain ⟨-, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [show zero32 = ExecFloat.Binary.ofNatBits 0 by decide +kernel, v, Rat.cast_zero]
  · obtain ⟨-, v⟩ := of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
    rw [show nzero32 = ExecFloat.Binary.ofNatBits 0x80000000 by decide +kernel, v, Rat.cast_zero]

/-- `mathri_<f>f_cr` of `cot` and `csc`. -/
theorem frontCR_pole {k : Kind} {slowName : String} {s : Fn1} (h : PoleSpec32CR k.F s.run) (name : String) :
    PoleSpec32CR k.F (frontCRFn k slowName s name).run := by
  have key := frontCR_spec k slowName s name
  have same : ∀ x, ¬(Fin32 x ∧ F32.val x ≠ 0) → (frontCRFn k slowName s name).run x = s.run x :=
    fun x c => (key x).resolve_right fun r => c ⟨r.1, r.2.1⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, -, b, fr, vr⟩
    · rw [e]; exact h1 x hx h0
    · exact isRound_nearest_of_rn fr vr
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)) b)
  · rw [same _ fun c => c.2 zeros.1]; exact h2
  · rw [same _ fun c => c.2 zeros.2]; exact h3
  · rw [same x fun c => hx c.1]; exact h4 x hx

/-- `mathri_secf_cr`. -/
theorem frontCR_sec {slowName : String} {s : Fn1} (h : Mathri.Special.Sec.SecSpec32CR s.run) (name : String) :
    Mathri.Special.Sec.SecSpec32CR (frontCRFn .sec slowName s name).run := by
  have key := frontCR_spec .sec slowName s name
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, -, -, fr, vr⟩
    · rw [e]; exact h1 x hx
    · exact ⟨fr, vr⟩
  · rw [(key x).resolve_right fun r => hx r.1]; exact h2 x hx

/-- `mathri_<f>f_in` of `cot` and `csc`. -/
theorem frontIn_pole {k : Kind} {slowName : String} {s : Fn1I} (h : PoleSpec32In k.F s.run) (name : String) :
    PoleSpec32In k.F (frontInFn k slowName s name).run := by
  have key := frontIn_spec k slowName s name h.1
  have same : ∀ x, ¬(Fin32 x ∧ F32.val x ≠ 0) → (frontInFn k slowName s name).run x = s.run x :=
    fun x c => (key x).resolve_right fun r => c ⟨r.1, r.2.1⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, -, r⟩
    · rw [e]; exact h1 x hx h0
    · exact r
  · rw [same _ fun c => c.2 zeros.1]; exact h2
  · rw [same _ fun c => c.2 zeros.2]; exact h3
  · rw [same x fun c => hx c.1]; exact h4 x hx

/-- `mathri_secf_in`. -/
theorem frontIn_sec {slowName : String} {s : Fn1I} (h : Mathri.Special.Sec.SecSpec32In s.run) (name :
String) :
    Mathri.Special.Sec.SecSpec32In (frontInFn .sec slowName s name).run := by
  have key := frontIn_spec .sec slowName s name fun x hx _ => h.1 x hx
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, -, r⟩
    · rw [e]; exact h1 x hx
    · exact r
  · rw [(key x).resolve_right fun r => hx r.1]; exact h2 x hx

end Mathri.Special.Cot
