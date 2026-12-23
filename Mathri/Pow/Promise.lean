/-
The `powf`, `pownf`, `powrf` families (`Mathri.Promise`).
-/
module

public import Mathri.Pow.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Pow

open FloatLib.Floats

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
private theorem Close32.mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) :
    Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (F32.close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith⟩

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`, `±∞` included. -/
private theorem RN32.close {z : Binary32} {r : ℝ} (h : RN32 z r) {n : ℤ} (hn : 0 ≤ n) : Close32 z r n := by
  by_cases hr : |r| < ovf32
  · exact Or.inl (F32.close_of_rn (h.1 hr) hn)
  · refine Or.inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ 2 ^ n * F32.ulp r := by
      obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
      exact mul_nonneg (by positivity) (hc ▸ (zpow_pos (by norm_num) c).le)
    have : max32 < ovf32 := by rw [max32_def, ovf32_def]; norm_num
    linarith [not_lt.1 hr]

/-- The promise of `mathri_powf_<acc>`. -/
def powfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => PowSpec32CR f.run
  | .p n => PowSpec32 f.run n

theorem powfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, powfPromise f a → a.le b → powfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hd => (h.1 x y hd).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hd => (h.1 x y hd).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def powf : Family IR.Fn2 where
  name := "powf"
  progs := .f32x2
  promise := powfPromise
  weaken := powfPromise_weaken
  doc := "for finite binary32 x != 0 and y with x > 0 or y an integer, mathri_powf_pN(x, y) is
   within 2^N ulp of x^y, or +-inf where a value within 2^N ulp of x^y is beyond the largest finite
   binary32, and mathri_powf_cr(x, y) is x^y correctly rounded to nearest-even (+-inf from the
   overflow threshold up); zeros, infinities, NaN and x < 0 with y not an integer follow ISO C
   Annex F."

def ofPowf (c : CertifiedPowf) : Impl powf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofPowfCR (c : CertifiedPowfCR) : Impl powf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.powf_tmd", c.sound, none⟩

/-- The promise of `mathri_powrf_<acc>`. -/
def powrfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => PowrSpec32CR f.run
  | .p n => PowrSpec32 f.run n

theorem powrfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, powrfPromise f a → a.le b → powrfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hd => (h.1 x y hd).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hd => (h.1 x y hd).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def powrf : Family IR.Fn2 where
  name := "powrf"
  progs := .f32x2
  promise := powrfPromise
  weaken := powrfPromise_weaken
  doc := "for finite binary32 x > 0 and y, mathri_powrf_pN(x, y) is within 2^N ulp of x^y =
   e^(y log x), or +inf where a value within 2^N ulp of x^y is beyond the largest finite binary32,
   and mathri_powrf_cr(x, y) is x^y correctly rounded to nearest-even (+inf from the overflow
   threshold up); zeros, infinities, NaN and x < 0 follow ISO C Annex F (F.10.4.7)."

def ofPowrf (c : CertifiedPowrf) : Impl powrf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofPowrfCR (c : CertifiedPowrfCR) : Impl powrf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.powf_tmd", c.sound, none⟩

def pownfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => PownSpec32CR f.run
  | .p n => PownSpec32 f.run n

theorem pownfPromise_weaken {f : IR.Fn2N} :
    ∀ {a b : Acc}, pownfPromise f a → a.le b → pownfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x n hf h0 => (h.1 x n hf h0).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x n hf h0 => (h.1 x n hf h0).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def pownf : Family IR.Fn2N where
  name := "pownf"
  progs := .f32n
  promise := pownfPromise
  weaken := pownfPromise_weaken
  doc := "for finite binary32 x != 0 and any int64_t n, mathri_pownf_pN(x, n) is within 2^N ulp
   of x^n, or +-inf where a value within 2^N ulp of x^n is beyond the largest finite binary32, and
   mathri_pownf_cr(x, n) is x^n correctly rounded to nearest-even (+-inf from the overflow
   threshold up); n = 0, zeros, infinities and NaN follow ISO C Annex F (F.10.4.6)."

def ofPownf (c : CertifiedPownf) : Impl pownf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofPownfCR (c : CertifiedPownfCR) : Impl pownf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.powf_tmd, Mathri.TMD.pownf_tmd", c.sound, none⟩

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
private theorem Close64.mono {z : Binary64} {r : ℝ} {m n : ℤ} (h : Close64 z r m) (hmn : m ≤ n) :
    Close64 z r n := by
  have hu : 0 ≤ F64.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F64.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F64.ulp r ≤ 2 ^ n * F64.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (F64.close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith⟩

set_option maxRecDepth 10000 in
/-- Correct rounding is within `2^n` ulp for `n ≥ 0`, `±∞` included. -/
private theorem RN64.close {z : Binary64} {r : ℝ} (h : RN64 z r) {n : ℤ} (hn : 0 ≤ n) : Close64 z r n := by
  by_cases hr : |r| < ovf64
  · exact Or.inl (F64.close_of_rn (h.1 hr) hn)
  · refine Or.inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ 2 ^ n * F64.ulp r := by
      obtain ⟨c, -, hc, -⟩ := F64.ulp_spec r
      exact mul_nonneg (by positivity) (hc ▸ (zpow_pos (by norm_num) c).le)
    have : max64 < ovf64 := by
      rw [max64_def, ovf64_def]
      exact sub_lt_sub_left (pow_lt_pow_right₀ (by norm_num) (by norm_num)) _
    linarith [not_lt.1 hr]

/-- The interval version of `powf`. -/
def powfIn : InFamily IR.Fn2I where
  name := "powf"
  progs := .f32x2
  promise f := PowSpec32In f.run
  doc := "for finite binary32 x != 0 and y with x > 0 or y an integer, mathri_powf_in(x, y) is
   [lo, hi] with lo <= x^y <= hi, lo = hi exactly when x^y is a binary32, and no finite binary32
   strictly between them ([largest finite, +-inf] beyond it, [0, 2^-149] below the least
   subnormal, the signs of x^y); every other input gives the value of ISO C Annex F at both ends."

def ofPowfIn (c : CertifiedPowfIn) : InImpl powfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.powf_in_tmd", c.sound, none⟩

/-- The interval version of `powrf`. -/
def powrfIn : InFamily IR.Fn2I where
  name := "powrf"
  progs := .f32x2
  promise f := PowrSpec32In f.run
  doc := "for finite binary32 x > 0 and y, mathri_powrf_in(x, y) is a strict enclosure [lo, hi] of
   x^y, as mathri_powf_in's; every other input gives the value of ISO C Annex F (F.10.4.7) at both
   ends."

def ofPowrfIn (c : CertifiedPowrfIn) : InImpl powrfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.powf_in_tmd", c.sound, none⟩

/-- The interval version of `pownf`. -/
def pownfIn : InFamily IR.Fn2NI where
  name := "pownf"
  progs := .f32n
  promise f := PownSpec32In f.run
  doc := "for finite binary32 x != 0 and any int64_t n, mathri_pownf_in(x, n) is a strict
   enclosure [lo, hi] of x^n, as mathri_powf_in's; n = 0, zeros, infinities and NaN give the value
   of ISO C Annex F (F.10.4.6) at both ends."

def ofPownfIn (c : CertifiedPownfIn) : InImpl pownfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.powf_in_tmd, Mathri.TMD.pownf_in_tmd", c.sound, none⟩

/-- The interval version of `pow`. -/
def powIn : InFamily IR.Fn2DI where
  name := "pow"
  progs := .f64x2
  promise f := PowSpec64In f.run f.fails
  doc := "for finite binary64 x != 0 and y with x > 0 or y an integer, mathri_pow_in(x, y) is
   [lo, hi] with lo <= x^y <= hi, lo = hi exactly when x^y is a binary64, and no finite binary64
   strictly between them ([largest finite, +-inf] beyond it, [0, 2^-1074] below the least
   subnormal, the signs of x^y), unless the run fails, which it does not for y an integer from
   -180 to 13113; every other input gives the value of ISO C Annex F at both ends."
  mayFail := some "y not an integer from -180 to 13113"

def ofPowIn (c n : CertifiedPowIn) : InImpl powIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.pow_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `powr`. -/
def powrIn : InFamily IR.Fn2DI where
  name := "powr"
  progs := .f64x2
  promise f := PowrSpec64In f.run f.fails
  doc := "for finite binary64 x > 0 and y, mathri_powr_in(x, y) is a strict enclosure [lo, hi] of
   x^y, as mathri_pow_in's, unless the run fails, which it does not for y an integer from -180 to
   13113; every other input gives the value of ISO C Annex F (F.10.4.7) at both ends."
  mayFail := some "y not an integer from -180 to 13113"

def ofPowrIn (c n : CertifiedPowrIn) : InImpl powrIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.pow_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `pown`. -/
def pownIn : InFamily IR.Fn2NDI where
  name := "pown"
  progs := .f64n
  promise f := PownSpec64In f.run f.fails
  doc := "for finite binary64 x != 0 and any int64_t n, mathri_pown_in(x, n) is a strict
   enclosure [lo, hi] of x^n, as mathri_pow_in's, unless the run fails, which it does not for
   -180 <= n <= 13113; n = 0, zeros, infinities and NaN give the value of ISO C Annex F (F.10.4.6)
   at both ends."
  mayFail := some "n outside -180 to 13113"

def ofPownIn (c n : CertifiedPownIn) : InImpl pownIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.pow_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_pow_<acc>`. -/
def powPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => PowSpec64CR f.run f.fails
  | .p n => PowSpec64F f.run f.fails n

theorem powPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, powPromise f a → a.le b → powPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hd hnf => (h.1 x y hd hnf).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hd hnf => (h.1 x y hd hnf).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def pow : Family IR.Fn2D where
  name := "pow"
  progs := .f64x2
  promise := powPromise
  weaken := powPromise_weaken
  doc := "for finite binary64 x != 0 and y with x > 0 or y an integer, mathri_pow_pN(x, y) is
   within 2^N ulp of x^y, or +-inf where a value within 2^N ulp of x^y is beyond the largest finite
   binary64, and mathri_pow_cr(x, y) is x^y correctly rounded to nearest-even (+-inf from the
   overflow threshold up); zeros, infinities, NaN and x < 0 with y not an integer follow ISO C
   Annex F. Unless y is an integer from -180 to 13113, where searches of the hardest cases exist,
   mathri_pow_cr may find that it cannot round x^y: it then reports the call on stderr and exits."
  mayFail := some "y not an integer from -180 to 13113"

def ofPow (c : CertifiedPow) : Impl pow :=
  ⟨c.fn, .p c.p, c.theorem_, none,
    ⟨fun x y hd _ => c.sound.1 x y hd, c.sound.2, fun x y _ => c.noFail x y⟩, none⟩

def ofPowCR (c : CertifiedPowCR) : Impl pow :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.pow_tmd", c.sound, none⟩

/-- The promise of `mathri_powr_<acc>`. -/
def powrPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => PowrSpec64CR f.run f.fails
  | .p n => PowrSpec64F f.run f.fails n

theorem powrPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, powrPromise f a → a.le b → powrPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hd hnf => (h.1 x y hd hnf).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hd hnf => (h.1 x y hd hnf).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def powr : Family IR.Fn2D where
  name := "powr"
  progs := .f64x2
  promise := powrPromise
  weaken := powrPromise_weaken
  doc := "for finite binary64 x > 0 and y, mathri_powr_pN(x, y) is within 2^N ulp of x^y =
   e^(y log x), or +inf where a value within 2^N ulp of x^y is beyond the largest finite binary64,
   and mathri_powr_cr(x, y) is x^y correctly rounded to nearest-even (+inf from the overflow
   threshold up); zeros, infinities, NaN and x < 0 follow ISO C Annex F (F.10.4.7). Unless y is
   an integer from -180 to 13113, mathri_powr_cr may fail as mathri_pow_cr does."
  mayFail := some "y not an integer from -180 to 13113"

def ofPowr (c : CertifiedPowr) : Impl powr :=
  ⟨c.fn, .p c.p, c.theorem_, none,
    ⟨fun x y hd _ => c.sound.1 x y hd, c.sound.2, fun x y _ => c.noFail x y⟩, none⟩

def ofPowrCR (c : CertifiedPowrCR) : Impl powr :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.pow_tmd", c.sound, none⟩

/-- The promise of `mathri_pown_<acc>`: where a run does not fail, and a run fails only outside
`-180 ≤ n ≤ 13113`. -/
def pownPromise (f : IR.Fn2ND) : Acc → Prop
  | .cr => PownSpec64CR f.run f.fails
  | .p n => PownSpec64F f.run f.fails n

theorem pownPromise_weaken {f : IR.Fn2ND} :
    ∀ {a b : Acc}, pownPromise f a → a.le b → pownPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x n hf h0 hnf => (h.1 x n hf h0 hnf).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x n hf h0 hnf => (h.1 x n hf h0 hnf).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def pown : Family IR.Fn2ND where
  name := "pown"
  progs := .f64n
  promise := pownPromise
  weaken := pownPromise_weaken
  doc := "for finite binary64 x != 0 and any int64_t n, mathri_pown_pN(x, n) is within 2^N ulp
   of x^n, or +-inf where a value within 2^N ulp of x^n is beyond the largest finite binary64, and
   mathri_pown_cr(x, n) is x^n correctly rounded to nearest-even (+-inf from the overflow
   threshold up); n = 0, zeros, infinities and NaN follow ISO C Annex F (F.10.4.6). Outside
   -180 <= n <= 13113, where no search of the hardest cases exists, mathri_pown_cr may find that
   it cannot round x^n: it then reports the call on stderr and exits."
  mayFail := some "n outside -180 to 13113"

def ofPown (c : CertifiedPown) : Impl pown :=
  ⟨c.fn, .p c.p, c.theorem_, none,
    ⟨fun x n hf h0 _ => c.sound.1 x n hf h0, c.sound.2, fun x n _ _ => c.noFail x n⟩, none⟩

def ofPownCR (c : CertifiedPownCR) : Impl pown :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.pow_tmd", c.sound, none⟩

end Mathri.Pow
