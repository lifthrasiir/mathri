/-
The shell of a binary32 function of one argument computed in binary64: a constant below a threshold
`|x| < t`, a kernel on the binary64 of `x` from there on, a constant at `±∞`, NaN on NaN
(`wideIR`, its Lean model `wideF`, and its value on each class of inputs).
-/
module

public import Mathri.F64.Cvt
public import Mathri.F32.Word
public import Mathri.F32.Cmp
import Mathri.F32.Class
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- `|x| < t`: `s`; finite: `K` in the context `[X, |x|'s word, x]`, `X` the binary64 of `x`;
`±∞`: `i`; NaN: NaN. -/
def wideIR (t s i : BitVec 32) (K : Exp [.f64, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "" (.and (.bits (v# 0)) (.word (0x7fffffff#32)))
  (.ite (.ult (v# 0) (.word t)) (.ofBits (.word s))
    (.ite (.ult (v# 0) (.word (0x7f800000#32)))
      (.let_ "" (.ext (v# 1)) K)
      (.ite (.eq (v# 0) (.word (0x7f800000#32))) (.ofBits (.word i))
        (.ofBits (.word (0x7fc00000#32))))))

/-- The model of `wideIR`, `k` that of the kernel on the word of `|x|`, the binary64 of `x` and `x`. -/
def wideF (t s i : BitVec 32) (k : BitVec 32 → Binary64 → Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < t.toNat then ExecFloat.Binary.ofNatBits s.toNat
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    k (wordOf x &&& 0x7fffffff#32) (F64.extF x) x
  else if wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then ExecFloat.Binary.ofNatBits i.toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem wideIR_run (name : String) (t s i : BitVec 32) (K : Exp [.f64, .u32, .f32] .f32)
    (k : BitVec 32 → Binary64 → Binary32 → Binary32)
    (h : ∀ X w x, K.eval (.cons X (.cons w (.cons x .nil))) = k w X x) :
    (⟨name, wideIR t s i K⟩ : Fn1).run = wideF t s i k := by
  funext x
  unfold Fn1.run wideIR wideF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> first | rfl | exact h _ _ _

section

variable {t s i : BitVec 32} {k : BitVec 32 → Binary64 → Binary32 → Binary32}

/-- Below the threshold. -/
theorem wideF_small (ht : 2 ^ 23 ≤ t.toNat) {x : Binary32} (hx : Fin32 x)
    (h : |val x| < wordAbs32 t.toNat) : wideF t s i k x = ExecFloat.Binary.ofNatBits s.toNat := by
  unfold wideF
  rw [ite_eq_left]
  rw [ax_toNat]
  obtain ⟨-, h2, h3⟩ := word_cmp32 hx ht
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) t.toNat with h' | h' | h'
  · exact h'
  · exact absurd (h2 h') h.ne
  · exact absurd (h3 h') (not_lt.2 h.le)

/-- From the threshold on. -/
theorem wideF_fin (ht : 2 ^ 23 ≤ t.toNat) {x : Binary32} (hx : Fin32 x)
    (h : wordAbs32 t.toNat ≤ |val x|) :
    wideF t s i k x = k (wordOf x &&& 0x7fffffff#32) (F64.extF x) x := by
  unfold wideF
  rw [ite_eq_right, ite_eq_left (fin_ax hx)]
  rw [ax_toNat]
  exact fun h' => absurd ((word_cmp32 hx ht).1 h') (not_lt.2 h)

/-- At the infinities. -/
theorem wideF_inf (ht : t.toNat ≤ 0x7f800000) :
    wideF t s i k inf32 = ExecFloat.Binary.ofNatBits i.toNat ∧
      wideF t s i k ninf32 = ExecFloat.Binary.ofNatBits i.toNat := by
  have h1 : wordOf inf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
  have h2 : wordOf ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
  have h3 : ¬ (0x7f800000#32).toNat < t.toNat := not_lt.2 ht
  unfold wideF
  rw [h1, h2]
  constructor <;> rw [ite_eq_right h3, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- On NaN. -/
theorem wideF_nan (ht : t.toNat ≤ 0x7f800000) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (wideF t s i k x) = true := by
  have h := nan_ax hx
  have e : (0x7f800001#32).toNat = 0x7f800001 := rfl
  have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  rw [e] at h
  unfold wideF
  rw [ite_eq_right (by omega), ite_eq_right (by rw [e0]; omega), ite_eq_right]
  · exact nan32_isNaN
  · intro h'; rw [h', e0] at h; omega

end

end Mathri.F32
