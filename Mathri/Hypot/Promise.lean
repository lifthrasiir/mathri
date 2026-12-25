/-
The `hypotf` and `hypot` families (`Mathri.Promise`).
-/
module

public import Mathri.Hypot.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Hypot

open Mathri.F64 (ovf64 max64 ovf64_def max64_def)

/-- `2^m ulp ≤ 2^n ulp` for `m ≤ n`, at a nonnegative ulp. -/
private theorem pow_ulp_mono {w : ℝ} (hw : 0 ≤ w) {m n : ℤ} (h : m ≤ n) : 2 ^ m * w ≤ 2 ^ n * w :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) hw

theorem ulp32_nonneg (v : ℝ) : 0 ≤ F32.ulp v := by
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem ulp64_nonneg (v : ℝ) : 0 ≤ F64.ulp v := by
  obtain ⟨c, -, hc, -⟩ := F64.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem max32_lt_ovf32 : max32 < ovf32 := by
  rw [max32_def, ovf32_def]
  gcongr <;> norm_num

theorem max64_lt_ovf64 : max64 < ovf64 := by
  rw [max64_def, ovf64_def]
  gcongr <;> norm_num

/-- The promise of `mathri_hypotf_<acc>`. -/
def hypotfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => HypotSpec32CR f.run
  | .p n => HypotSpec32 f.run n

theorem hypotfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, hypotfPromise f a → a.le b → hypotfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p n, h, hn => by
      refine ⟨fun x y hx hy => ?_, h.2.2⟩
      rcases lt_or_ge (norm (F32.val x) (F32.val y)) ovf32 with hl | hl
      · exact .inl (F32.close_of_rn (h.1 x y hx hy hl) hn)
      · refine .inr ⟨h.2.1 x y hx hy hl, ?_⟩
        have := mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) n).le
          (ulp32_nonneg (norm (F32.val x) (F32.val y)))
        linarith only [this, hl, max32_lt_ovf32]
  | .p _, .p _, h, hmn => by
      refine ⟨fun x y hx hy => ?_, h.2⟩
      rcases h.1 x y hx hy with h1 | h1
      · exact .inl (F32.close_mono h1 hmn)
      · exact .inr ⟨h1.1, h1.2.trans_le ((add_le_add_iff_left _).2
        (pow_ulp_mono (ulp32_nonneg _) hmn))⟩
  | .p _, .cr, _, h => h.elim

def hypotf : Family IR.Fn2 where
  name := "hypotf"
  progs := .f32x2
  promise := hypotfPromise
  weaken := hypotfPromise_weaken
  doc := "for every pair of finite binary32 x, y, mathri_hypotf_pN(x, y) is within 2^N ulp of
   sqrt(x^2 + y^2), or +inf where sqrt(x^2 + y^2) + 2^N ulp exceeds the largest finite value, and
   mathri_hypotf_cr(x, y) is sqrt(x^2 + y^2) correctly rounded to nearest-even (+inf from the
   overflow threshold 2^128 - 2^103 up); an infinite input gives +inf (with a NaN too), else a NaN
   gives NaN; two zeros give +0."

def ofHypotf (c : CertifiedHypotf) : Impl hypotf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofHypotfCR (c : CertifiedHypotfCR) : Impl hypotf := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_hypot_<acc>`. -/
def hypotPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => HypotSpec64CR f.run
  | .p n => HypotSpec64 f.run n

theorem hypotPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, hypotPromise f a → a.le b → hypotPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p n, h, hn => by
      refine ⟨fun x y hx hy => ?_, h.2.2⟩
      rcases lt_or_ge (norm (F64.val x) (F64.val y)) ovf64 with hl | hl
      · exact .inl (F64.close_of_rn (h.1 x y hx hy hl) hn)
      · refine .inr ⟨h.2.1 x y hx hy hl, ?_⟩
        have := mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) n).le
          (ulp64_nonneg (norm (F64.val x) (F64.val y)))
        linarith only [this, hl, max64_lt_ovf64]
  | .p _, .p _, h, hmn => by
      refine ⟨fun x y hx hy => ?_, h.2⟩
      rcases h.1 x y hx hy with h1 | h1
      · exact .inl (F64.close_mono h1 hmn)
      · exact .inr ⟨h1.1, h1.2.trans_le ((add_le_add_iff_left _).2
        (pow_ulp_mono (ulp64_nonneg _) hmn))⟩
  | .p _, .cr, _, h => h.elim

def hypot : Family IR.Fn2D where
  name := "hypot"
  progs := .f64x2
  promise := hypotPromise
  weaken := hypotPromise_weaken
  doc := "for every pair of finite binary64 x, y, mathri_hypot_pN(x, y) is within 2^N ulp of
   sqrt(x^2 + y^2), or +inf where sqrt(x^2 + y^2) + 2^N ulp exceeds the largest finite value, and
   mathri_hypot_cr(x, y) is sqrt(x^2 + y^2) correctly rounded to nearest-even (+inf from the
   overflow threshold 2^1024 - 2^970 up); an infinite input gives +inf (with a NaN too), else a NaN
   gives NaN; two zeros give +0."

def ofHypot (c : CertifiedHypot) : Impl hypot := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofHypotCR (c : CertifiedHypotCR) : Impl hypot := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `hypotf`. -/
def hypotfIn : InFamily IR.Fn2I where
  name := "hypotf"
  progs := .f32x2
  promise f := HypotSpec32In f.run
  doc := "for every pair of finite binary32 x, y, mathri_hypotf_in(x, y) is [lo, hi] with
   lo <= sqrt(x^2 + y^2) <= hi and no finite binary32 strictly between lo and hi (lo == hi exactly
   when sqrt(x^2 + y^2) is a binary32; hi = +inf above the largest finite value); an infinite input
   gives [+inf, +inf] (with a NaN too), else a NaN gives [NaN, NaN]; two zeros give [+0, +0]."

/-- The interval `hypotf` with FMA, and its FMA-free variant. -/
def ofHypotfIn (c n : CertifiedHypotfIn) : InImpl hypotfIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `hypot`. -/
def hypotIn : InFamily IR.Fn2DI where
  name := "hypot"
  progs := .f64x2
  promise f := HypotSpec64In f.run
  doc := "for every pair of finite binary64 x, y, mathri_hypot_in(x, y) is [lo, hi] with
   lo <= sqrt(x^2 + y^2) <= hi and no finite binary64 strictly between lo and hi (lo == hi exactly
   when sqrt(x^2 + y^2) is a binary64; hi = +inf above the largest finite value); an infinite input
   gives [+inf, +inf] (with a NaN too), else a NaN gives [NaN, NaN]; two zeros give [+0, +0]."

/-- The interval `hypot` with FMA, and its FMA-free variant. -/
def ofHypotIn (c n : CertifiedHypotIn) : InImpl hypotIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Hypot
