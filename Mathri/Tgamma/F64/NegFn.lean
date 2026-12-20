/-
The binary64 `tgamma` from `-184` to `-8.5`, by the reflection, as a Lean model in round-to-nearest
(`tgX nf L x`, `nf`: no FMA). With `y = -x = -(n + t)`, `n = round(x)`, `t = x - n` (exact),

    Γ(x) = (-1)^n · Γ(1 + t)·Γ(1 - t) / (t·y·Γ(y)),

so that `|Γ(x)| = 2^X`, `X = log2 Q - log2 Γ(y)`, `Q = Γ(1 + t)Γ(1 - t)/(|t|·y)`:

    (g1, g2), (g1', g2') = the cells at t and -t (`tgGc`), normalized (Fast2Sum) to (gh, gl), (gh', gl')
    ph = gh·gh',  pl = (gh·gh' - ph) + (gh·gl' + gl·gh')       ≈ Γ(1 + t)Γ(1 - t)
    dh = |t|·y,   dl = |t|·y - dh                               (TwoProduct, exact)
    (q1, q2) = (ph + pl)/(dh + dl)                              (`ddDiv`)
    (r1, r2) = log2 q1 (log2's kernel),  hn = r1 + r2,  ln = (r1 - hn) + r2
    c = (q2/q1)·N1h                                             ≈ -log2(1 + q2/q1)
    (th, tl) = log2 Γ(y) (`tgStir`)
    Xh = hn - th,  Xl = (the error of Xh) + ((ln - c) - tl)     (Fast2Sum, the larger first)
-/
module

public import Mathri.Tgamma.F64.StirFn
public import Mathri.Tgamma.F64.MidFn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP)
open Mathri.Log2 (L64Words l64KerN w1024)

/-- `0` in binary64. -/
def wZero64 : Nat := 0

/-- The cells at `t` and `-t`, normalized, and their double-double product. -/
noncomputable def tgP (nf : Bool) (t : Binary64) : Binary64 × Binary64 :=
  let g := tgGc t
  let g' := tgGc (-t)
  let gh := g.1 + g.2
  let gl := (g.1 - gh) + g.2
  let gh' := g'.1 + g'.2
  let gl' := (g'.1 - gh') + g'.2
  let ph := gh * gh'
  (ph, pdTP nf gh gh' ph + (gh * gl' + gl * gh'))

/-- `|t|`. -/
noncomputable def tgAbs (t : Binary64) : Binary64 := if decide (t < f64w wZero64) then -t else t

/-- `Q = Γ(1 + t)Γ(1 - t)/(|t|·y)` as a double-double, `t = x - round(x)`, `y = -x`. -/
noncomputable def tgQ (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let p := tgP nf (tgTt x)
  let dh := tgAbs (tgTt x) * -x
  ddDiv nf p.1 p.2 dh (pdTP nf (tgAbs (tgTt x)) (-x) dh)

/-- `log2 q1`, normalized. -/
noncomputable def tgLq (nf : Bool) (L : L64Words) (q1 : Binary64) : Binary64 × Binary64 :=
  let r := l64KerN nf L q1 (d64 w1024)
  let hn := r.1 + r.2
  (hn, (r.1 - hn) + r.2)

/-- **The exponent of the reflection**: `Xh + Xl ≈ log2 |Γ(x)|`. -/
noncomputable def tgX (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let q := tgQ nf x
  let lq := tgLq nf L q.1
  let c := (q.2 / q.1) * f64w wN1h
  let st := tgStir nf L (-x)
  let cb := decide (lq.1 < st.1)
  let big := if cb then -st.1 else lq.1
  let sm := if cb then lq.1 else -st.1
  let Xh := big + sm
  (Xh, ((big - Xh) + sm) + ((lq.2 - c) - st.2))

end Mathri.Tgamma
