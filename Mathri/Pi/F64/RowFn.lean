/-
The binary64 `sinpi` and `cospi` on a kernel whose value `h + l` is within `B·2^-69` of the function,
relatively (`RowOK`): that of `Mathri.Pi.F64.RowKernel` with FMA, `B = 168`, or that of
`Mathri.Pi.F64.NoFma.RowKernel` without:

* `p0` returns `h + l`;
* `cr` returns it where the ends `h + (l ∓ e·h)` agree, else a correctly rounded program; `e` is
  `1.5·2^-62`, or without FMA the power of two `2^-62`, whose product with `h` is exact;
* `in` returns the ends `h + (l ∓ w)`, `w` a little less than half a unit, where they are
  neighbours (`Mathri.F64.NbrS`), else a program of enclosures.
-/
module

public import Mathri.Pi.F64.RowKernel
public import Mathri.Pi.F64.RowShell
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- What the programs ask of a kernel: `h + l` within `B·2^-69` of `v = sin(a + πt)`, `l` small. -/
def RowOK (k : BitVec 32 → Binary64 → Binary64 × Binary64) (B : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {t : Binary64} {v : ℝ}, (i.toNat : ℤ) % 256 = K % 256 → Fin64 t →
    |val t| ≤ 1 / 256 → (∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) →
    v = Real.sin (K * Real.pi / 128 + val t * Real.pi) → 1 / 2 ^ 61 ≤ |v| →
    Fin64 (k i t).1 ∧ Fin64 (k i t).2 ∧ |val (k i t).1 + val (k i t).2 - v| ≤ B / 2 ^ 69 * |v| ∧
      |val (k i t).2| ≤ 1 / 4000 * |v|

theorem RowOK.mono {k : BitVec 32 → Binary64 → Binary64 × Binary64} {B B' : ℝ} (h : RowOK k B)
    (hB : B ≤ B') : RowOK k B' := fun hi ft ht hz hv hlow => by
  obtain ⟨f1, f2, e1, e2⟩ := h hi ft ht hz hv hlow
  exact ⟨f1, f2, e1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB (by norm_num)) (abs_nonneg _)), e2⟩

/-- The term `e`, in the context `[t, i]`, is the kernel `k`. -/
def RowIR (e : Exp [.f64, .u32] (.tup [.f64, .f64]))
    (k : BitVec 32 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ (i : BitVec 32) (t : Binary64), e.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons t (.cons i .nil)) = ((k i t).1, (k i t).2, ())

/-- The kernel with FMA. -/
theorem rowKer_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) : RowOK (rowKer W) 168 :=
  fun hi ft ht hz hv hlow => rowKer_rel hok hcr hW hi ft ht hz hv hlow

theorem rowKerIR_ok (W : List (BitVec 64)) : RowIR (rowKerIR W) (rowKer W) := rowKerIR_eval W

/-- `(l, h)` on top of `[i, t, kf, ax, ux, x]`, from the kernel `e` as the function `cname`. -/
def rowRestIR {τ : Ty} (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (r : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ :=
  unpack2 (.call (ps := [.u32, .f64]) (params := ["i", "t"]) cname .hot e
    (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil))) r

/-- `(h, l)` at the reduced `(i, t)`. -/
def rowHL (k : BitVec 32 → Binary64 → Binary64 × Binary64) (cos : Bool) (i : BitVec 32) (t : Binary64) :
    Binary64 × Binary64 := k (if cos then i + 64#32 else i) t

variable {e : Exp [.f64, .u32] (.tup [.f64, .f64])} {k : BitVec 32 → Binary64 → Binary64 × Binary64}


theorem rowRestIR_eval {τ : Ty} (he : RowIR e k) (cname : String) (cos : Bool)
    (r : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) (i : BitVec 32) (t kf : Binary64)
    (ax ux : BitVec 64) (x : Binary64) :
    (rowRestIR cname e cos r).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    r.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (rowHL k cos i t).2 (.cons (rowHL k cos i t).1
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))))) := by
  have h : (Exp.call (ps := [.u32, .f64]) (params := ["i", "t"]) cname .hot e
      (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil)) :
        Exp [.u32, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64])).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
      ((rowHL k cos i t).1, (rowHL k cos i t).2, ()) := by
    cases cos <;> exact he _ _
  simp only [rowRestIR, unpack2_eval, h]

/-! ## `p0` -/

/-- The faithful program. -/
def rowP0Fn (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (slow : Fn1D) (sname name : String) (hint : Inline := .cold) : Fn1D :=
  rowShellFn cos (rowRestIR cname e cos (.add64 (v# 1) (v# 0))) slow sname name hint

theorem rowP0Fn_spec (he : RowIR e k) (hk : RowOK k 168) (cname : String)
    (cos : Bool) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run (some 0)) (sname name : String)
    {hint : Inline} : PiSpec64 (ppFnOf cos) (rowP0Fn cname e cos slow sname name hint).run (some 0) := by
  refine rowFn_spec (R := fun _ i t => (rowHL k cos i t).1 + (rowHL k cos i t).2)
    (fun i t kf ax ux x => by rw [rowRestIR_eval he]; rfl) ?_ hs sname name
  intro x t i K v hx _ hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := hk hi ft ht hz hv hlow
  change Fin64 (rowHL k cos i t).1 at f1
  change Fin64 (rowHL k cos i t).2 at f2
  change |val (rowHL k cos i t).1 + val (rowHL k cos i t).2 - v| ≤ _ at e1
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  have ff : Fin64 ((rowHL k cos i t).1 + (rowHL k cos i t).2) := add_fin f1 f2 (fin_le (by
    have := abs_le_of_sub e1; linarith only [this, hv1]))
  refine ⟨ff, ?_⟩
  change |val _ - v| ≤ (2 : ℝ) ^ (0 : ℤ) * ulp v
  rw [add_val ff, zpow_zero, one_mul]
  refine faithful (e1.trans ?_)
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, abs_nonneg v]

/-! ## `cr` -/

/-- `2^-62`. -/
def wrE : Nat := 0x3c10000000000000

theorem wrE_val : Fin64 (ExecFloat.Binary.ofNatBits wrE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wrE : Binary64) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wrE) (q := 1 / 2 ^ 62) (by decide +kernel)
  push_cast at this; exact this

/-- The ends of the test, with FMA or (`nf`) without. -/
def rowLo (nf : Bool) (h l : Binary64) : Binary64 :=
  if nf then h + (l - h * ExecFloat.Binary.ofNatBits wrE) else qkLo (ExecFloat.Binary.ofNatBits wqE) h l
def rowHi (nf : Bool) (h l : Binary64) : Binary64 :=
  if nf then h + (l + h * ExecFloat.Binary.ofNatBits wrE) else qkHi (ExecFloat.Binary.ofNatBits wqE) h l

def rowLoIR (nf : Bool) {Γ : List Ty} (h l : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 h (.sub64 l (.mul64 h (.f64 wrE))) else .add64 h (.fma64 h (.neg64 (.f64 wqE)) l)
def rowHiIR (nf : Bool) {Γ : List Ty} (h l : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 h (.add64 l (.mul64 h (.f64 wrE))) else .add64 h (.fma64 h (.f64 wqE) l)

/-- The error a kernel may have for the test, in units of `2^-69`. -/
noncomputable def rowB (nf : Bool) : ℝ := if nf then 109 else 168

/-- `h·2^-m` is exact, so that the ends without FMA are those with. -/
theorem ends_nf {m : ℕ} (hm : 60 ≤ m ∧ m ≤ 64) {h l E : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (vE : val E = 1 / 2 ^ m) (h0 : 1 / 2 ^ 70 ≤ |val h|) (h1 : |val h| ≤ 2 ^ 63) (l1 : |val l| ≤ 2 ^ 60) :
    val (h + (l - h * E)) = val (qkLo E h l) ∧ val (h + (l + h * E)) = val (qkHi E h l) := by
  unfold qkLo qkHi
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 70 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have bE : |val E| ≤ 1 / 2 ^ 60 := by
    rw [vE, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hm.1)
  have hp : |val h * val E| ≤ 2 ^ 3 := (pm h1 bE).trans (by norm_num)
  have fp : Fin64 (h * E) := mul_fin fh fE (big (hp.trans (by norm_num)))
  have vp : val (h * E) = val h * val E := by
    refine mul_exact fp ?_
    obtain ⟨n, e, he, hn, -⟩ := onGrid_val fh
    by_cases hc : -1010 ≤ e
    · rw [he, vE, show (n : ℝ) * 2 ^ e * (1 / 2 ^ m) = n * 2 ^ (e - m) by
        rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring]
      exact onGrid_of_int n _ hn (by omega)
    · exfalso
      have a1 : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn.le
      have a2 : (2 : ℝ) ^ e ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have a3 := pm a1 (le_of_eq (abs_of_pos (two_zpow_pos e)))
      rw [← he] at a3
      have a4 : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by norm_num
      rw [a4] at a2
      linarith only [a2, a3, h0]
  have t1 : |val l - val h * val E| ≤ 2 ^ 61 := (abs_sub _ _).trans (by linarith only [l1, hp])
  have t2 : |val l + val h * val E| ≤ 2 ^ 61 := (abs_add_le _ _).trans (by linarith only [l1, hp])
  have f1 : Fin64 (l - h * E) := sub_fin fl fp (by rw [vp]; exact big (t1.trans (by norm_num)))
  have f2 : Fin64 (l + h * E) := add_fin fl fp (by rw [vp]; exact big (t2.trans (by norm_num)))
  have g1 : Fin64 (ExecFloat.Binary.fma h (-E) l) := fma_fin fh (neg_fin fE) fl (by
    rw [val_neg fE, show val h * -val E + val l = val l - val h * val E by ring]
    exact big (t1.trans (by norm_num)))
  have g2 : Fin64 (ExecFloat.Binary.fma h E l) := fma_fin fh fE fl (by
    rw [add_comm]; exact big (t2.trans (by norm_num)))
  have e1 : val (l - h * E) = val (ExecFloat.Binary.fma h (-E) l) := by
    rw [sub_val f1, fma_val g1, vp, val_neg fE]; congr 1; ring
  have e2 : val (l + h * E) = val (ExecFloat.Binary.fma h E l) := by
    rw [add_val f2, fma_val g2, vp]; congr 1; ring
  have b1 : |val (l - h * E)| ≤ 2 ^ 62 := by
    have := abs_le_of_sub (weaken_η (round_err (val l - val (h * E))))
    rw [← sub_val f1, vp] at this; linarith only [this, t1]
  have b2 : |val (l + h * E)| ≤ 2 ^ 62 := by
    have := abs_le_of_sub (weaken_η (round_err (val l + val (h * E))))
    rw [← add_val f2, vp] at this; linarith only [this, t2]
  constructor
  · rw [add_val (add_fin fh f1 (big ((abs_add_le _ _).trans (by linarith only [h1, b1])))),
      add_val (add_fin fh g1 (big ((abs_add_le _ _).trans (by rw [← e1]; linarith only [h1, b1])))), e1]
  · rw [add_val (add_fin fh f2 (big ((abs_add_le _ _).trans (by linarith only [h1, b2])))),
      add_val (add_fin fh g2 (big ((abs_add_le _ _).trans (by rw [← e2]; linarith only [h1, b2])))), e2]

/-- The result where the test passes, else the second stage's, in the context of `rowRestIR`. -/
def rowSelIR (nf : Bool) (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "\nRounding test on the first stage's h + l: lo and hi are h + l with the error bound") <|
  .note (.rem "taken off and added. If they agree, h + l is correctly rounded.") <|
  .let_ "v" (.add64 (v# 1) (v# 0))
  (.let_ "lo" (rowLoIR nf (v# 2) (v# 1))
  (.let_ "hi" (rowHiIR nf (v# 3) (v# 2))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 2) (qkSlow sname slow (v# 10)))))

/-- The correctly rounded program: `slow` where the test fails, `far` outside the range. -/
def rowCRFarFn (nf : Bool) (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (slow : Fn1D) (sname : String) (far : Fn1D) (fname name : String) (hint : Inline) : Fn1D :=
  rowShellFn cos (rowRestIR cname e cos (rowSelIR nf sname slow.body)) far fname name hint

/-- The same with one program for both. -/
def rowCRFn (nf : Bool) (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (slow : Fn1D) (sname name : String) : Fn1D := rowCRFarFn nf cname e cos slow sname slow sname name .cold

/-- Its value. -/
def rowSel (nf : Bool) (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rowLo nf h l)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rowHi nf h l)) then h + l
  else s

theorem rowCRFarFn_spec (nf : Bool) (he : RowIR e k) (hk : RowOK k (rowB nf)) (cname : String)
    (cos : Bool) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run none) (sname : String) {far : Fn1D}
    (hf : PiSpec64 (ppFnOf cos) far.run none) (fname name : String) (hint : Inline) :
    PiSpec64 (ppFnOf cos) (rowCRFarFn nf cname e cos slow sname far fname name hint).run none := by
  refine rowFn_spec (R := fun x i t => rowSel nf (rowHL k cos i t).1 (rowHL k cos i t).2 (slow.run x))
    (fun i t kf ax ux x => by
      rw [rowRestIR_eval he]
      cases nf <;> simp only [rowSelIR, rowLoIR, rowHiIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq] <;> rfl) ?_ hf fname name
  intro x t i K v hx hsp hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := hk hi ft ht hz hv hlow
  dsimp only
  change Fin64 (rowHL k cos i t).1 at f1
  change Fin64 (rowHL k cos i t).2 at f2
  change |val (rowHL k cos i t).1 + val (rowHL k cos i t).2 - v| ≤ _ at e1
  change |val (rowHL k cos i t).2| ≤ _ at e2
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  unfold rowSel
  split_ifs with h
  · cases nf
    · obtain ⟨fE, vE⟩ := wqE_val
      change |_| ≤ 168 / 2 ^ 69 * |v| at e1
      exact qk_test f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) e1 e2
        (le_trans (by norm_num) hlow) (hv1.trans (by norm_num)) (congrArg val (qk_eq_of_bits h))
    · obtain ⟨fE, vE⟩ := wrE_val
      change |_| ≤ 109 / 2 ^ 69 * |v| at e1
      generalize (rowHL k cos i t).1 = p at *
      generalize (rowHL k cos i t).2 = l at *
      have a1 := abs_sub_abs_le_abs_sub v (val p + val l)
      rw [abs_sub_comm] at a1
      have a2 := abs_add_le (val p) (val l)
      have a3 := abs_le_of_sub e1
      have a4 : |val p| ≤ |val p + val l| + |val l| := by
        have := abs_sub (val p + val l) (val l); rwa [add_sub_cancel_right] at this
      obtain ⟨q1, q2⟩ := ends_nf (m := 62) ⟨by norm_num, by norm_num⟩ f1 f2 fE vE (by linarith only [a1, a2, e1, e2, hlow])
        (by linarith only [a3, a4, e2, hv1]) (by linarith only [e2, hv1])
      exact qk_test f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) e1 e2
        (le_trans (by norm_num) hlow) (hv1.trans (by norm_num)) (by rw [← q1, ← q2]; exact congrArg val (qk_eq_of_bits h))
  · cases cos
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)

theorem rowCRFn_spec (nf : Bool) (he : RowIR e k) (hk : RowOK k (rowB nf)) (cname : String)
    (cos : Bool) {slow : Fn1D} (hs : PiSpec64 (ppFnOf cos) slow.run none) (sname name : String) :
    PiSpec64 (ppFnOf cos) (rowCRFn nf cname e cos slow sname name).run none :=
  rowCRFarFn_spec nf he hk cname cos hs sname hs sname name .cold

/-! ## `in` -/

/-- `53·2^52 + δ·2^53` for `δ = 3/512`. -/
def wNbrPi : BitVec 64 := 0x0350300000000000#64

/-- The program of strict enclosures: `slow` where the ends are no neighbours, `far` outside the range. -/
def rowInFarFn (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (slow : Fn1DI) (sname : String) (far : Fn1DI) (fname name : String) (hint : Inline) : Fn1DI :=
  rowFnI cos (rowRestIR cname e cos (nbrABIR wNbrPi (.succ .zero) (.succ .zero) .zero
    (rowSlowI slow sname (v# 10)))) far fname name hint

/-- The same with one program for both. -/
def rowInFn (cname : String) (e : Exp [.f64, .u32] (.tup [.f64, .f64])) (cos : Bool)
    (slow : Fn1DI) (sname name : String) : Fn1DI := rowInFarFn cname e cos slow sname slow sname name .cold

theorem rowInFarFn_spec (he : RowIR e k) (hk : RowOK k 168) (cname : String)
    (cos : Bool) {slow : Fn1DI} (hs : PiSpec64In (ppFnOf cos) slow.run) (sname : String) {far : Fn1DI}
    (hf : PiSpec64In (ppFnOf cos) far.run) (fname name : String) (hint : Inline) :
    PiSpec64In (ppFnOf cos) (rowInFarFn cname e cos slow sname far fname name hint).run := by
  refine rowFnI_spec (R := fun x i t =>
      nbrSelS (nbrAB wNbrPi (rowHL k cos i t).1 (rowHL k cos i t).1 (rowHL k cos i t).2) (slow.run x))
    (fun i t kf ax ux x => by
      rw [rowRestIR_eval he, nbrABIR_eval (z := slow.run x) wNbrPi _ _ _ _ (fun a b c => rfl)]; rfl)
    ?_ hf fname name
  intro x t i K v hx hsp hvd hi ft ht hz hv hlow
  obtain ⟨f1, f2, e1, e2⟩ := hk hi ft ht hz hv hlow
  dsimp only
  change Fin64 (rowHL k cos i t).1 at f1
  change Fin64 (rowHL k cos i t).2 at f2
  change |val (rowHL k cos i t).1 + val (rowHL k cos i t).2 - v| ≤ _ at e1
  change |val (rowHL k cos i t).2| ≤ _ at e2
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  generalize (rowHL k cos i t).1 = h at *
  generalize (rowHL k cos i t).2 = l at *
  have hv0 := abs_nonneg v
  have hlo : 9997 / 10000 * |v| ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub v (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, e1, e2, hv0]
  have hhi : |val h| ≤ 2 := by
    have a := abs_le_of_sub e1
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, e2, hv1]
  refine nbrSelS_enclX (fun h' => ?_) ?_
  · refine nbr_ab (D := 3 * 2 ^ 44) (ε := 16806 / 100 / 2 ^ 69) (κ := 1 / 3998) (by decide) (by norm_num)
      (by norm_num) f1 f1 f2 ?_ (by linarith only [abs_nonneg (val h)]) (hhi.trans ?_) (by norm_num) ?_ ?_ ?_ h'
    · have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine h1.trans ?_
      rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]
      linarith only [hlo, hlow]
    · rw [show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num]
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1001)
    · linarith only [e2, hlo, hv0]
    · linarith only [e1, hlo, hv0]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      norm_num
  · cases cos
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)
    · rw [hvd]; exact hs.1 x hx (by simpa using hsp)

theorem rowInFn_spec (he : RowIR e k) (hk : RowOK k 168) (cname : String)
    (cos : Bool) {slow : Fn1DI} (hs : PiSpec64In (ppFnOf cos) slow.run) (sname name : String) :
    PiSpec64In (ppFnOf cos) (rowInFn cname e cos slow sname name).run :=
  rowInFarFn_spec he hk cname cos hs sname hs sname name .cold

end Mathri.Pi
