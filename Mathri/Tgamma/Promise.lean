/-
The `tgammaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Tgamma.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close
import Mathri.F32.Grid
import Mathri.F64.EFT
import Mathri.Pow.Promise

@[expose] public section

namespace Mathri.Tgamma

open FloatLib.Floats

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`. -/
private theorem spec_mono {f : Binary32 → Binary32} {m n : ℤ} (h : TgammaSpec32 f m) (hmn : m ≤ n) :
    TgammaSpec32 f n :=
  ⟨fun x hx hr => ⟨fun hv => F32.close_mono ((h.1 x hx hr).1 hv) hmn, (h.1 x hx hr).2⟩, h.2⟩

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`. -/
private theorem spec_of_cr {f : Binary32 → Binary32} (h : TgammaSpec32CR f) {n : ℤ} (hn : 0 ≤ n) :
    TgammaSpec32 f n :=
  spec_mono ⟨fun x hx hr => isRound_close .nearest (h.1 x hx hr), h.2⟩ hn

/-- The promise of `mathri_tgammaf_<acc>`. -/
def tgammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => TgammaSpec32CR f.run
  | .p n => TgammaSpec32 f.run n

theorem tgammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, tgammafPromise f a → a.le b → tgammafPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => spec_of_cr h hn
  | .p _, .p _, h, hmn => spec_mono h hmn
  | .p _, .cr, _, h => h.elim

def tgammaf : Family IR.Fn1 where
  name := "tgammaf"
  progs := .f32
  promise := tgammafPromise
  weaken := tgammafPromise_weaken
  doc := "for every finite binary32 x other than 0 and the negative integers, mathri_tgammaf_pN(x)
   is within 2^N ulp of Gamma(x) up to the largest finite binary32 and +-inf or +-that value past
   it, and mathri_tgammaf_cr(x) is Gamma(x) correctly rounded to nearest-even (+-inf from the
   overflow threshold up); +-0 give +-inf, the negative integers and -inf give NaN, +inf gives +inf,
   NaN gives NaN."

def ofTgammaf (c : CertifiedTgammaf) : Impl tgammaf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofTgammafCR (c : CertifiedTgammafCR) : Impl tgammaf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.tgammaf_cell", c.sound, none⟩

/-- The promise of `mathri_tgammaf_<acc>`, of the function a program computes. -/
def tgammafOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => TgammaSpec32CR g
  | .p n => TgammaSpec32 g n

/-- A program of `tgammaf` proved in every rounding mode. -/
def anyTgammaf (c : CertifiedTgammaf) (h : ∀ m : IR.Mode, TgammaSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨tgammaf, tgammafOn, fun _ a => by cases a <;> exact Iff.rfl, { ofTgammaf c with axiom_ := ax },
    h, thm⟩

/-- The interval version of `tgammaf`. -/
def tgammafIn : InFamily IR.Fn1I where
  name := "tgammaf"
  progs := .f32
  promise f := TgammaSpec32In f.run
  doc := "for every finite binary32 x other than 0 and the negative integers, mathri_tgammaf_in(x)
   is [lo, hi] with lo <= Gamma(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi
   exactly where Gamma(x) is a binary32: x = 1 ... 14 give (x-1)!); where Gamma(x) exceeds the
   largest finite binary32 M it is [M, +inf] or [-inf, -M]; +-0 give [+-inf, +-inf], +inf gives
   [+inf, +inf], the negative integers and -inf give [NaN, NaN], NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `tgammaf_cr`, under the axiom of `tgammaf_cr`, with FMA
and without. -/
def ofTgammafInCell (c n : CertifiedTgammafIn) : InImpl tgammafIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tgammaf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-! ## binary64 -/

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
theorem close64_mono {z : Binary64} {r : ℝ} {m n : ℤ} (h : Mathri.F64.Close64 z r m) (hmn : m ≤ n) :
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
theorem tgammaSpec64_of_cr {f : Binary64 → Binary64} (h : TgammaSpec64CR f) {n : ℤ} (hn : 0 ≤ n) :
    TgammaSpec64 f n :=
  ⟨fun x hx hr => Mathri.F64.RN64.close (h.1 x hx hr) hn, h.2⟩

/-- The promise of `mathri_tgamma_<acc>`. -/
def tgammaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => TgammaSpec64CR f.run
  | .p n => TgammaSpec64 f.run n

theorem tgammaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, tgammaPromise f a → a.le b → tgammaPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hr => Mathri.F64.RN64.close (h.1 x hx hr) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hr => close64_mono (h.1 x hx hr) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `tgamma` family (`tgamma64`: `tgamma` names the function). -/
def tgamma64 : Family IR.Fn1D where
  name := "tgamma"
  progs := .f64
  promise := tgammaPromise
  weaken := tgammaPromise_weaken
  doc := "for every finite binary64 x other than 0 and the negative integers, mathri_tgamma_pN(x)
   is within 2^N ulp of Gamma(x), or +-inf where a value within 2^N ulp of it is beyond the largest
   finite binary64, and mathri_tgamma_cr(x) is Gamma(x) correctly rounded to nearest-even (+-inf
   from the overflow threshold up); +-0 give +-inf, the negative integers and -inf give NaN, +inf
   gives +inf, NaN gives NaN."

/-- A `pN` program, its cold path the program of `_cr`, on the axiom of `_cr`. -/
def ofTgamma (c : CertifiedTgamma) : Impl tgamma64 :=
  ⟨c.fn, .p c.p, c.theorem_, some "Mathri.TMD.tgamma_tmd", c.sound, none⟩

def ofTgammaCR (c : CertifiedTgammaCR) : Impl tgamma64 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.tgamma_tmd", c.sound, some ⟨c.noFail⟩⟩

/-- The binary64 interval version of `tgamma`. -/
def tgammaIn : InFamily IR.Fn1DI where
  name := "tgamma"
  progs := .f64
  promise f := TgammaSpec64In f.run
  doc := "for every finite binary64 x other than 0 and the negative integers, mathri_tgamma_in(x)
   is [lo, hi] with lo <= Gamma(x) <= hi and no finite binary64 strictly between lo and hi (lo == hi
   exactly where Gamma(x) is a binary64: x = 1 ... 23 give (x-1)!); where |Gamma(x)| exceeds the
   largest finite binary64 M it is [M, +inf] or [-inf, -M]; +-0 give [+-inf, +-inf], +inf gives
   [+inf, +inf], the negative integers and -inf give [NaN, NaN], NaN gives [NaN, NaN]."

/-- The interval `tgamma` with FMA, and its FMA-free variant (both on the axiom
`Mathri.TMD.tgamma_tmd`). -/
def ofTgammaIn (c n : CertifiedTgammaIn) : InImpl tgammaIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tgamma_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Tgamma
