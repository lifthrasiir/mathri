/-
The `agmf` and `agm` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Agm.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Agm

/-- The promise of `mathri_agmf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def agmfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => AgmSpec32 f.run n

theorem agmfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, agmfPromise f a → a.le b → agmfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn =>
    ⟨fun x y hx hy h1 h2 => F32.close_mono (h.1 x y hx hy h1 h2) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def agmf : Family IR.Fn2 where
  name := "agmf"
  progs := .f32x2
  promise := agmfPromise
  weaken := agmfPromise_weaken
  doc := "for every pair of finite binary32 x, y > 0, mathri_agmf_pN(x, y) is finite and within 2^N
   ulp of agm(x, y), the arithmetic-geometric mean; a zero with a finite x >= 0 gives +0; +inf gives
   +inf with a positive number or +inf and NaN with a zero; a negative number, -inf or a NaN gives
   NaN."
  noCR := some "a function of two arguments has no searched hardest cases to round"

def ofAgmf (c : CertifiedAgmf) : Impl agmf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_agm_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def agmPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => AgmSpec64 f.run n

theorem agmPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, agmPromise f a → a.le b → agmPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn =>
    ⟨fun x y hx hy h1 h2 => F64.close_mono (h.1 x y hx hy h1 h2) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def agm : Family IR.Fn2D where
  name := "agm"
  progs := .f64x2
  promise := agmPromise
  weaken := agmPromise_weaken
  doc := "for every pair of finite binary64 x, y > 0, mathri_agm_pN(x, y) is finite and within 2^N
   ulp of agm(x, y), the arithmetic-geometric mean; a zero with a finite x >= 0 gives +0; +inf gives
   +inf with a positive number or +inf and NaN with a zero; a negative number, -inf or a NaN gives
   NaN."
  noCR := some "a function of two arguments has no searched hardest cases to round"

def ofAgm (c : CertifiedAgm) : Impl agm := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Agm
