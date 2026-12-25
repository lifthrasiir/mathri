/-
The `atanpif`, `asinpif`, `acospif`, `atan2pif`, `atanpi`, `asinpi`, `acospi` and `atan2pi` families
(`Mathri.Promise`).
-/
module

public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.Atan2Spec
public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.Atan2Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Atanpi

/-- The promise of `mathri_atanpif_<acc>`. -/
def atanpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AtanpiSpec32CR f.run
  | .p n => AtanpiSpec32 f.run n

theorem atanpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, atanpifPromise f a → a.le b → atanpifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanpif : Family IR.Fn1 where
  name := "atanpif"
  progs := .f32
  promise := atanpifPromise
  weaken := atanpifPromise_weaken
  doc := "for every finite binary32 x, mathri_atanpif_pN(x) is finite and within 2^N ulp of
   atan(x)/pi, and mathri_atanpif_cr(x) is atan(x)/pi correctly rounded to nearest-even;
   +-inf give +-1/2, +-0 give +-0, NaN gives NaN."

def ofAtanpif (c : CertifiedAtanpif) : Impl atanpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanpifCR (c : CertifiedAtanpifCR) : Impl atanpif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanpif_cell", c.sound, none⟩

/-- The promise of `mathri_asinpif_<acc>`. -/
def asinpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsinpiSpec32CR f.run
  | .p n => AsinpiSpec32 f.run n

theorem asinpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asinpifPromise f a → a.le b → asinpifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinpif : Family IR.Fn1 where
  name := "asinpif"
  progs := .f32
  promise := asinpifPromise
  weaken := asinpifPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_asinpif_pN(x) is finite and within 2^N ulp
   of asin(x)/pi, and mathri_asinpif_cr(x) is asin(x)/pi correctly rounded to nearest-even; +-1
   give +-1/2, +-0 give +-0, every other input gives NaN."

def ofAsinpif (c : CertifiedAsinpif) : Impl asinpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinpifCR (c : CertifiedAsinpifCR) : Impl asinpif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinpif_cell", c.sound, none⟩

/-- The promise of `mathri_acospif_<acc>`. -/
def acospifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcospiSpec32CR f.run
  | .p n => AcospiSpec32 f.run n

theorem acospifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acospifPromise f a → a.le b → acospifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acospif : Family IR.Fn1 where
  name := "acospif"
  progs := .f32
  promise := acospifPromise
  weaken := acospifPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_acospif_pN(x) is finite and within 2^N ulp
   of acos(x)/pi, and mathri_acospif_cr(x) is acos(x)/pi correctly rounded to nearest-even; +-0
   give 1/2, 1 gives +0, -1 gives 1, every other input gives NaN."

def ofAcospif (c : CertifiedAcospif) : Impl acospif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcospifCR (c : CertifiedAcospifCR) : Impl acospif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acospif_cell", c.sound, none⟩

/-- The interval version of `atanpif`. -/
def atanpifIn : InFamily IR.Fn1I where
  name := "atanpif"
  progs := .f32
  promise f := AtanpiSpec32In f.run
  doc := "for every finite binary32 x, mathri_atanpif_in(x) is [lo, hi] with lo <= atan(x)/pi <= hi
   and no finite binary32 strictly between lo and hi (lo == hi only where atan(x)/pi is a binary32:
   x = +-0 gives [x, x], x = +-1 gives [+-1/4, +-1/4]); +-inf give [+-1/2, +-1/2]; NaN gives
   [NaN, NaN]."

/-- The interval version with FMA and the one without, whose slow path is on the kernel of `atanpif_cr`, under
the axiom of `atanpif_cr`. -/
def ofAtanpifInCell (c n : CertifiedAtanpifIn) : InImpl atanpifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanpif_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `asinpif`. -/
def asinpifIn : InFamily IR.Fn1I where
  name := "asinpif"
  progs := .f32
  promise f := AsinpiSpec32In f.run
  doc := "for every finite binary32 x in [-1, 1], mathri_asinpif_in(x) is [lo, hi] with
   lo <= asin(x)/pi <= hi and no finite binary32 strictly between lo and hi (lo == hi only where
   asin(x)/pi is a binary32: x = +-0 gives [x, x], x = +-1 gives [+-1/2, +-1/2]); every other input
   gives [NaN, NaN]."

/-- The interval version with FMA and the one without, whose slow path is on the kernel of `asinpif_cr`, under
the axiom of `asinpif_cr`. -/
def ofAsinpifInCell (c n : CertifiedAsinpifIn) : InImpl asinpifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinpif_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `acospif`. -/
def acospifIn : InFamily IR.Fn1I where
  name := "acospif"
  progs := .f32
  promise f := AcospiSpec32In f.run
  doc := "for every finite binary32 x in [-1, 1], mathri_acospif_in(x) is [lo, hi] with
   lo <= acos(x)/pi <= hi and no finite binary32 strictly between lo and hi (lo == hi only where
   acos(x)/pi is a binary32: x = +-0 gives [1/2, 1/2], x = 1 gives [+0, +0], x = -1 gives [1, 1]);
   every other input gives [NaN, NaN]."

/-- The interval version with FMA and the one without, whose slow path is on the kernel of `acospif_cr`, under
the axiom of `acospif_cr`. -/
def ofAcospifInCell (c n : CertifiedAcospifIn) : InImpl acospifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acospif_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_atan2pif_<acc>`. -/
def atan2pifPromise (f : IR.Fn2) : Acc → Prop
  | .cr => Atan2piSpec32CR f.run
  | .p n => Atan2piSpec32 f.run n

theorem atan2pifPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, atan2pifPromise f a → a.le b → atan2pifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn =>
      ⟨fun y x hy hx hy0 hx0 => F32.close_of_rn (h.1 y x hy hx hy0 hx0) hn, h.2⟩
  | .p _, .p _, h, hmn =>
      ⟨fun y x hy hx hy0 hx0 => F32.close_mono (h.1 y x hy hx hy0 hx0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atan2pif : Family IR.Fn2 where
  name := "atan2pif"
  progs := .f32x2
  promise := atan2pifPromise
  weaken := atan2pifPromise_weaken
  doc := "for every pair of finite nonzero binary32 y, x, mathri_atan2pif_pN(y, x) is finite and
   within 2^N ulp of atan2(y, x)/pi, the argument of x + iy over pi, in (-1, 1], and
   mathri_atan2pif_cr(y, x) is atan2(y, x)/pi correctly rounded to nearest-even; zeros, infinities
   and NaN follow ISO C 23 (atan2pi(+-0, x) is +-0 for x with a clear sign bit, +-1 otherwise;
   +-1/2, +-1/4, +-3/4 for the infinities)."

def ofAtan2pif (c : CertifiedAtan2pif) : Impl atan2pif :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtan2pifCR (c : CertifiedAtan2pifCR) : Impl atan2pif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan2pif_tmd", c.sound, none⟩

/-- The interval version of `atan2pif`. -/
def atan2pifIn : InFamily IR.Fn2I where
  name := "atan2pif"
  progs := .f32x2
  promise f := Atan2piSpec32In f.run
  doc := "for every pair of finite nonzero binary32 y, x, mathri_atan2pif_in(y, x) is [lo, hi] with
   lo < atan2(y, x)/pi < hi and no finite binary32 between them, or [v, v] when the value v is a
   binary32 (+-1/4, +-3/4 at |y| = |x|); a NaN gives [NaN, NaN]; the other zeros and infinities
   give [c, c] for the exact value c of ISO C 23 (+-0, +-1, +-1/2, +-1/4, +-3/4)."

/-- The interval `atan2pif` with FMA, and its FMA-free variant. -/
def ofAtan2pifIn (c n : CertifiedAtan2pifIn) : InImpl atan2pifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan2pif_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_atanpi_<acc>`. -/
def atanpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AtanpiSpec64CR f.run
  | .p n => AtanpiSpec64 f.run n

theorem atanpiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, atanpiPromise f a → a.le b → atanpiPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanpi : Family IR.Fn1D where
  name := "atanpi"
  progs := .f64
  promise := atanpiPromise
  weaken := atanpiPromise_weaken
  doc := "for every finite binary64 x, mathri_atanpi_pN(x) is finite and within 2^N ulp of
   atan(x)/pi, and mathri_atanpi_cr(x) is atan(x)/pi correctly rounded to nearest-even;
   +-inf give +-1/2, +-0 give +-0, NaN gives NaN."

def ofAtanpi (c : CertifiedAtanpi) : Impl atanpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanpiCR (c : CertifiedAtanpiCR) : Impl atanpi :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanpi_tmd", c.sound, none⟩

/-- The binary64 interval version of `atanpi`. -/
def atanpiIn : InFamily IR.Fn1DI where
  name := "atanpi"
  progs := .f64
  promise f := AtanpiSpec64In f.run
  doc := "for every finite binary64 x, mathri_atanpi_in(x) is [lo, hi] with lo <= atan(x)/pi <= hi
   and no finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x],
   and x = ±1, which gives [±1/4, ±1/4]; 0 < |x| < 4·2^-1074 gives [+0, 2^-1074] or
   [-2^-1074, -0]); ±inf give [±1/2, ±1/2]; NaN gives [NaN, NaN]."

/-- The interval `atanpi` with FMA, and its FMA-free variant. -/
def ofAtanpiIn (c n : CertifiedAtanpiIn) : InImpl atanpiIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanpi_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_asinpi_<acc>`. -/
def asinpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AsinpiSpec64CR f.run
  | .p n => AsinpiSpec64 f.run n

theorem asinpiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asinpiPromise f a → a.le b → asinpiPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinpi : Family IR.Fn1D where
  name := "asinpi"
  progs := .f64
  promise := asinpiPromise
  weaken := asinpiPromise_weaken
  doc := "for every finite binary64 x in [-1, 1], mathri_asinpi_pN(x) is finite and within 2^N ulp
   of asin(x)/pi, and mathri_asinpi_cr(x) is asin(x)/pi correctly rounded to nearest-even; +-1
   give +-1/2, +-0 give +-0, every other input gives NaN."

def ofAsinpi (c : CertifiedAsinpi) : Impl asinpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinpiCR (c : CertifiedAsinpiCR) : Impl asinpi :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinpi_tmd", c.sound, none⟩

/-- The binary64 interval version of `asinpi`. -/
def asinpiIn : InFamily IR.Fn1DI where
  name := "asinpi"
  progs := .f64
  promise f := AsinpiSpec64In f.run
  doc := "for every finite binary64 x in [-1, 1], mathri_asinpi_in(x) is [lo, hi] with
   lo <= asin(x)/pi <= hi and no finite binary64 strictly between lo and hi (lo == hi only at
   x = ±0, which gives [x, x], and x = ±1, which gives [±1/2, ±1/2]; 0 < |x| < 4·2^-1074 gives
   [+0, 2^-1074] or [-2^-1074, -0]); every other input gives [NaN, NaN]."

/-- The interval `asinpi` with FMA, and its FMA-free variant. -/
def ofAsinpiIn (c n : CertifiedAsinpiIn) : InImpl asinpiIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinpi_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_acospi_<acc>`. -/
def acospiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AcospiSpec64CR f.run
  | .p n => AcospiSpec64 f.run n

theorem acospiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acospiPromise f a → a.le b → acospiPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acospi : Family IR.Fn1D where
  name := "acospi"
  progs := .f64
  promise := acospiPromise
  weaken := acospiPromise_weaken
  doc := "for every finite binary64 x in [-1, 1], mathri_acospi_pN(x) is finite and within 2^N ulp
   of acos(x)/pi, and mathri_acospi_cr(x) is acos(x)/pi correctly rounded to nearest-even; every
   input off [-1, 1] gives NaN."

def ofAcospi (c : CertifiedAcospi) : Impl acospi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcospiCR (c : CertifiedAcospiCR) : Impl acospi :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acospi_tmd", c.sound, none⟩

/-- The binary64 interval version of `acospi`. -/
def acospiIn : InFamily IR.Fn1DI where
  name := "acospi"
  progs := .f64
  promise f := AcospiSpec64In f.run
  doc := "for every finite binary64 x in [-1, 1], mathri_acospi_in(x) is [lo, hi] with
   lo <= acos(x)/pi <= hi and no finite binary64 strictly between lo and hi (lo == hi only at
   x = ±0, which gives [1/2, 1/2], x = 1, which gives [+0, +0], and x = -1, which gives [1, 1]);
   every other input gives [NaN, NaN]."

/-- The interval `acospi` with FMA, and its FMA-free variant. -/
def ofAcospiIn (c n : CertifiedAcospiIn) : InImpl acospiIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acospi_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_atan2pi_<acc>`. -/
def atan2piPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => Atan2piSpec64CR f.run
  | .p n => Atan2piSpec64 f.run n

theorem atan2piPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, atan2piPromise f a → a.le b → atan2piPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn =>
      ⟨fun y x hy hx hy0 hx0 => F64.close_of_rn (h.1 y x hy hx hy0 hx0) hn, h.2⟩
  | .p _, .p _, h, hmn =>
      ⟨fun y x hy hx hy0 hx0 => F64.close_mono (h.1 y x hy hx hy0 hx0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atan2pi : Family IR.Fn2D where
  name := "atan2pi"
  progs := .f64x2
  promise := atan2piPromise
  weaken := atan2piPromise_weaken
  doc := "for every pair of finite nonzero binary64 y, x, mathri_atan2pi_pN(y, x) is finite and
   within 2^N ulp of atan2(y, x)/pi, the argument of x + iy over pi, in (-1, 1], and
   mathri_atan2pi_cr(y, x) is atan2(y, x)/pi correctly rounded to nearest-even; zeros, infinities
   and NaN follow ISO C 23 (atan2pi(+-0, x) is +-0 for x with a clear sign bit, +-1 otherwise;
   +-1/2, +-1/4, +-3/4, +-0 or +-1 at the other zeros and infinities)."

def ofAtan2pi (c : CertifiedAtan2pi) : Impl atan2pi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtan2piCR (c : CertifiedAtan2piCR) : Impl atan2pi :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan2pi_tmd", c.sound, some ⟨c.noFail⟩⟩

/-- The interval version of the binary64 `atan2pi`. -/
def atan2piIn : InFamily IR.Fn2DI where
  name := "atan2pi"
  progs := .f64x2
  promise f := Atan2piSpec64In f.run
  doc := "for every pair of finite nonzero binary64 y, x, mathri_atan2pi_in(y, x) is [lo, hi] with
   lo < atan2(y, x)/pi < hi and no finite binary64 between them, or [v, v] when the value v is a
   binary64 (+-1/4, +-3/4 at |y| = |x|); a NaN gives [NaN, NaN]; the other zeros and infinities
   give [c, c] for the exact value c of ISO C 23 (+-0, +-1, +-1/2, +-1/4, +-3/4)."

/-- The interval `atan2pi` with FMA, and its FMA-free variant. -/
def ofAtan2piIn (c n : CertifiedAtan2piIn) : InImpl atan2piIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan2pi_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Atanpi
