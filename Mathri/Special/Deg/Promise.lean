/-
The `sindf`, `cosdf` and `tandf` families (`Mathri.Promise`), and their directed roundings
(`Mathri.Dir32`).
-/
module

public import Mathri.Special.Deg.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi FloatLib.Floats

private theorem acc32_weaken {a b : Acc} (hab : a.le b) {y : Binary32} {v : ℝ} (h : Acc32 a.opt y v) :
    Acc32 b.opt y v :=
  match a, b, hab with
  | .cr, .cr, _ => h
  | .cr, .p _, hn => F32.close_of_rn h hn
  | .p _, .p _, hmn => F32.close_mono h hmn

theorem degSpec32_weaken {w : PiFn} {f : Binary32 → Binary32} {a b : Acc}
    (h : DegSpec32 w f a.opt) (hab : a.le b) : DegSpec32 w f b.opt := by
  cases w
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩
  · exact ⟨fun x hx hc => acc32_weaken hab (h.1 x hx hc), h.2⟩

def degName : PiFn → String
  | .sin => "sin"
  | .cos => "cos"
  | .tan => "tan"

/-- The values at the zeros and poles, for the documentation. -/
def degSpecial : PiFn → String
  | .sin => "sind(180 n) = +-0 with the sign of x for every integer n"
  | .cos => "cosd(180 n + 90) = +0 for every integer n"
  | .tan => "tand(180 n) = +-0 (+0 for x = +180 n, n even, or -180 n, n odd) and tand(180 n + 90) = +inf\n   for even n, -inf for odd n"

/-- The binary32 family of `w`: `sindf`, `cosdf` or `tandf`. -/
def deg32 (w : PiFn) : Family IR.Fn1 where
  name := degName w ++ "df"
  progs := .f32
  promise f a := DegSpec32 w f.run a.opt
  weaken h hab := degSpec32_weaken h hab
  doc :=
    let f := degName w ++ "df"
    s!"for every finite binary32 x off the zeros and poles, mathri_{f}_pN(x) is finite and within
   2^N ulp of {degName w}(pi x / 180), the {degName w} of x degrees, and mathri_{f}_cr(x) is that value
   correctly rounded to nearest-even; {degSpecial w}; NaN and infinities give NaN."

def ofDeg32 (c : CertifiedDeg32) : Impl (deg32 c.which) :=
  { fn := c.fn, acc := .ofOpt c.p, theorem_ := c.theorem_, axiom_ := c.axiom_
    sound := by
      show DegSpec32 c.which c.fn.run (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt]; exact c.sound }

/-- The ends at the zeros and poles of the interval versions, for the documentation. -/
def degSpecialIn : PiFn → String
  | .sin => "[+-0, +-0] with the sign of x at every multiple of 180"
  | .cos => "[+0, +0] at every 180 n + 90"
  | .tan => "[r, r] at the zeros and poles, with r the value of mathri_tandf_cr"

/-- The interval version of `sindf`, `cosdf` or `tandf`. -/
def deg32In (w : PiFn) : InFamily IR.Fn1I where
  name := degName w ++ "df"
  progs := .f32
  promise f := DegSpec32In w f.run
  doc := s!"for every finite binary32 x off the zeros and poles, mathri_{degName w}df_in(x) is
   [lo, hi] with lo <= {degName w}(pi x / 180) <= hi and no finite binary32 strictly between lo and
   hi (lo == hi only where {degName w}(pi x / 180) is a binary32);
   {degSpecialIn w};
   NaN and infinities give [NaN, NaN]."

def ofDeg32In (c : CertifiedDeg32In) : InImpl (deg32In c.which) :=
  ⟨c.fn, c.theorem_, some c.axiom_, c.sound, none⟩

/-- `fn` of `x` degrees. -/
noncomputable def degR : PiFn → ℝ → ℝ
  | .sin, X => Real.sin (Real.pi * (X / 180))
  | .cos, X => Real.cos (Real.pi * (X / 180))
  | .tan, X => Real.tan (Real.pi * (X / 180))

/-- Where `fn` of `x` degrees is neither zero nor infinite. -/
def degDom : PiFn → ℝ → Prop
  | .sin, X => ∀ n : ℤ, X ≠ 180 * n
  | .cos, X => ∀ n : ℤ, X ≠ 180 * n + 90
  | .tan, X => ∀ n : ℤ, X ≠ 90 * n

/-- The directed roundings of `mathri_{sin,cos,tan}df_cr`, from the interval versions. -/
def degDir32 (c : CertifiedDeg32In) : Dir32 where
  func := degName c.which ++ "df"
  F := .mk (degR c.which)
  dom := degDom c.which
  inF := deg32In c.which
  impl := ofDeg32In c
  strict f h x hx hd := by
    rw [Erased.out_mk]
    revert h hd
    generalize c.which = w
    intro h hd
    cases w with
    | sin => exact h.1 x hx hd
    | cos => exact h.1 x hx hd
    | tan => exact h.1 x hx hd

end Mathri.Special.Deg
