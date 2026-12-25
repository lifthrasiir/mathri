/-
The `entrf` and `entr` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Entr.Spec
public import Mathri.Special.F32.XLogWeaken
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Entr

/-- The promise of `mathri_entrf_<acc>`. -/
def entrfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => EntrSpec32CR f.run
  | .p n => EntrSpec32 f.run n

theorem entrfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, entrfPromise f a → a.le b → entrfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 => (h.1 x hx h0).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def entrf : Family IR.Fn1 where
  name := "entrf"
  progs := .f32
  promise := entrfPromise
  weaken := entrfPromise_weaken
  noCR := some "no program is proved correctly rounded"
  doc := "for every finite binary32 x > 0, mathri_entrf_pN(x) is within 2^N ulp of -x log(x), or -inf
   where that is within 2^N ulp of leaving the finite range; +-0 gives +0; x < 0, -inf and +inf give
   -inf; a NaN gives NaN."

def ofEntrf (c : CertifiedEntrf) : Impl entrf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_entr_<acc>`. -/
def entrPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => EntrSpec64CR f.run
  | .p n => EntrSpec64 f.run n

theorem entrPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, entrPromise f a → a.le b → entrPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 => (h.1 x hx h0).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def entr : Family IR.Fn1D where
  name := "entr"
  progs := .f64
  promise := entrPromise
  weaken := entrPromise_weaken
  noCR := some "no program is proved correctly rounded"
  doc := "for every finite binary64 x > 0, mathri_entr_pN(x) is within 2^N ulp of -x log(x), or -inf
   where that is within 2^N ulp of leaving the finite range; +-0 gives +0; x < 0, -inf and +inf give
   -inf; a NaN gives NaN."

def ofEntr (c : CertifiedEntr) : Impl entr := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Entr
