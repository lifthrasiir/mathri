/-
The `lgammaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Lgamma.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close
import Mathri.F32.Grid
import Mathri.F64.EFT
import Mathri.Pow.Promise

@[expose] public section

namespace Mathri.Lgamma

open FloatLib.Floats

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`. -/
private theorem spec_mono {f : Binary32 → Binary32} {m n : ℤ} (h : LgammaSpec32 f m) (hmn : m ≤ n) :
    LgammaSpec32 f n :=
  ⟨fun x hx hr => ⟨fun hv => F32.close_mono ((h.1 x hx hr).1 hv) hmn, (h.1 x hx hr).2⟩, h.2⟩

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`. -/
private theorem spec_of_cr {f : Binary32 → Binary32} (h : LgammaSpec32CR f) {n : ℤ} (hn : 0 ≤ n) :
    LgammaSpec32 f n :=
  spec_mono ⟨fun x hx hr => Tgamma.isRound_close .nearest (h.1 x hx hr), h.2⟩ hn

/-- The promise of `mathri_lgammaf_<acc>`. -/
def lgammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => LgammaSpec32CR f.run
  | .p n => LgammaSpec32 f.run n

theorem lgammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, lgammafPromise f a → a.le b → lgammafPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => spec_of_cr h hn
  | .p _, .p _, h, hmn => spec_mono h hmn
  | .p _, .cr, _, h => h.elim

def lgammaf : Family IR.Fn1 where
  name := "lgammaf"
  progs := .f32
  promise := lgammafPromise
  weaken := lgammafPromise_weaken
  doc := "for every finite binary32 x other than 0 and the negative integers, mathri_lgammaf_pN(x)
   is within 2^N ulp of log|Gamma(x)| up to the largest finite binary32 and +inf or that value
   past it, and mathri_lgammaf_cr(x) is log|Gamma(x)| correctly rounded to nearest-even (+inf
   from the overflow threshold up); 1 and 2 give +0, +-0, the negative integers and +-inf give
   +inf, NaN gives NaN."

def ofLgammaf (c : CertifiedLgammaf) : Impl lgammaf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLgammafCR (c : CertifiedLgammafCR) : Impl lgammaf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.lgammaf_cell", c.sound, none⟩

/-- The interval version of `lgammaf`. -/
def lgammafIn : InFamily IR.Fn1I where
  name := "lgammaf"
  progs := .f32
  promise f := LgammaSpec32In f.run
  doc := "for every finite binary32 x other than 0 and the negative integers, mathri_lgammaf_in(x)
   is [lo, hi] with lo <= log|Gamma(x)| <= hi and no finite binary32 strictly between lo and hi
   (lo == hi only at x = 1 and 2, which give [+0, +0]), [max finite, +inf] from the overflow
   threshold x = 0x1.895f1cp121 up; 0, the negative integers and +-inf give [+inf, +inf]; NaN
   gives [NaN, NaN]."

/-- The interval version on the kernel of `lgammaf_cr` with FMA, and its FMA-free variant, under the
axiom of `lgammaf_cr`. -/
def ofLgammafInCell (c n : CertifiedLgammafIn) : InImpl lgammafIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.lgammaf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_lgammaf_<acc>`, of the function a program computes. -/
def lgammafOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => LgammaSpec32CR g
  | .p n => LgammaSpec32 g n

/-- A program of `lgammaf` proved in every rounding mode. -/
def anyLgammaf (c : CertifiedLgammaf) (h : ∀ m : IR.Mode, LgammaSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨lgammaf, lgammafOn, fun _ a => by cases a <;> exact Iff.rfl, { ofLgammaf c with axiom_ := ax },
    h, thm⟩

/-! ## binary64 -/

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
private theorem close64_mono {z : Binary64} {r : ℝ} {m n : ℤ}
    (h : Mathri.F64.Close64 z r m) (hmn : m ≤ n) :
    Mathri.F64.Close64 z r n := by
  have hu : 0 ≤ F64.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F64.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F64.ulp r ≤ 2 ^ n * F64.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (F64.close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

/-- Correct rounding is within `2^n` ulp, `0 ≤ n`. -/
theorem lgammaSpec64_of_cr {f : Binary64 → Binary64} (h : LgammaSpec64CR f) {n : ℤ} (hn : 0 ≤ n) :
    LgammaSpec64 f n :=
  ⟨fun x hx hr => Mathri.F64.RN64.close (h.1 x hx hr) hn, h.2⟩

/-- The promise of `mathri_lgamma_<acc>`. -/
def lgammaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => LgammaSpec64CR f.run
  | .p n => LgammaSpec64 f.run n

theorem lgammaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, lgammaPromise f a → a.le b → lgammaPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hr => Mathri.F64.RN64.close (h.1 x hx hr) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hr => close64_mono (h.1 x hx hr) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `lgamma` family (`lgamma64`: `lgamma` names the function). -/
def lgamma64 : Family IR.Fn1D where
  name := "lgamma"
  progs := .f64
  promise := lgammaPromise
  weaken := lgammaPromise_weaken
  doc := "for every finite binary64 x other than 0 and the negative integers, mathri_lgamma_pN(x)
   is within 2^N ulp of log|Gamma(x)|, or +inf where a value within 2^N ulp of it is beyond the
   largest finite binary64, and mathri_lgamma_cr(x) is log|Gamma(x)| correctly rounded to
   nearest-even (+inf from the overflow threshold up); 1 and 2 give +0, +-0, the negative integers
   and +-inf give +inf, NaN gives NaN."

/-- A `pN` program, its cold path the program of `_cr`, on the axiom of `_cr`. -/
def ofLgamma (c : CertifiedLgamma) : Impl lgamma64 :=
  ⟨c.fn, .p c.p, c.theorem_, some "Mathri.TMD.lgamma_tmd", c.sound, none⟩

def ofLgammaCR (c : CertifiedLgammaCR) : Impl lgamma64 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.lgamma_tmd", c.sound, some ⟨c.noFail⟩⟩

/-- The binary64 interval version of `lgamma`. -/
def lgammaIn : InFamily IR.Fn1DI where
  name := "lgamma"
  progs := .f64
  promise f := LgammaSpec64In f.run
  doc := "for every finite binary64 x other than 0 and the negative integers, mathri_lgamma_in(x)
   is [lo, hi] with lo <= log|Gamma(x)| <= hi and no finite binary64 strictly between lo and hi
   (lo == hi only at x = 1 and 2, which give [+0, +0]), [max finite, +inf] from the overflow
   threshold up; 0, the negative integers and +-inf give [+inf, +inf]; NaN gives [NaN, NaN]."

/-- The interval `lgamma` with FMA, and its FMA-free variant (both on the axiom
`Mathri.TMD.lgamma_tmd`). -/
def ofLgammaIn (c n : CertifiedLgammaIn) : InImpl lgammaIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.lgamma_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Lgamma
