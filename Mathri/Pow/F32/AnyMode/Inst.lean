/-
The programs of the caller's rounding mode for `mathri_powf_*` and `mathri_powrf_*`: the `TryMode`
of each `_pN` program (with FMA, or without in `NoFma`), and the `TryDir`s `powfDir`, `powrfDir` of
the correctly rounded ones.
-/
module

public import Mathri.Promise.TrySplit
public import Mathri.Pow.F32.AnyMode.Scalar
public import Mathri.Pow.Promise
public import Mathri.Pow.F32.AnyMode.Clamp
import Mathri.Pow.F32.AnyMode.ClampErr
public import Mathri.Log2.F64.Inst
public import Mathri.Pow.F32.ClampInst
public import Mathri.Pow.F32.P9.Inst
public import Mathri.Pow.F32.P9.NoFma
public import Mathri.Pow.F32.P14.Inst
public import Mathri.Pow.F32.P14.NoFma
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F64.ModeRound
import Mathri.F32.Class
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
    FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The table of `log2`. -/
def tab : List (BitVec 64) :=
  Fast.fkTab Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll

theorem tabOK :
    Log2.l64TabOK Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll = true :=
  Log2.F64.Inst.inst.tab

/-- The faithful program on the gate `g` (`powfCG` for `powf`, `powfG'` for `powrf`). -/
def pnFn (g : Exp [.f32, .f32] .bool) (nf : Bool) (name : String) : Fn2 :=
  ⟨name, powClampPnIR g nf tab⟩

/-- The correctly rounded program on the gate `g`. -/
def crFn (g : Exp [.f32, .f32] .bool) (nf : Bool) (name : String) : Fn2 :=
  ⟨name, powClampCrIR g nf tab⟩

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

private theorem pn_run {g} (G : GateOK g) (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    (pnFn g nf name).runM m x y = powCPnM nf m tab g x y := by
  change (powClampPnIR g nf tab).evalM m consts (.cons y (.cons x .nil)) = _
  unfold powClampPnIR powCPnM
  by_cases h : g.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right h, powClampIR_nan g nf m tab _ x y (by rwa [G.1])]
  rw [ite_eq_left h]
  obtain ⟨hg, fx, -⟩ := G.2 x y h
  obtain ⟨-, -, -, -, fy, -⟩ := powfG'_dom hg
  obtain ⟨l, p, q, w2, kt, w, j, u, ix, e⟩ :=
    powClampIR_evalM g nf m tab pnClampIR x y (by rwa [G.1]) fx fy
  rw [e, pnClampIR_evalM]

private theorem cr_run {g} (G : GateOK g) (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    (crFn g nf name).runM m x y = powCCrM nf m tab g x y := by
  change (powClampCrIR g nf tab).evalM m consts (.cons y (.cons x .nil)) = _
  unfold powClampCrIR powCCrM
  by_cases h : g.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right h, powClampIR_nan g nf m tab _ x y (by rwa [G.1])]
  rw [ite_eq_left h]
  obtain ⟨hg, fx, -⟩ := G.2 x y h
  obtain ⟨-, -, -, -, fy, -⟩ := powfG'_dom hg
  obtain ⟨l, p, q, w2, kt, w, j, u, ix, e⟩ :=
    powClampIR_evalM g nf m tab crClampIR x y (by rwa [G.1]) fx fy
  rw [e, crClampIR_evalM]

/-- What holds on a gate: the arguments, and `|x|^y` is `x^y`. -/
private theorem gate_facts {g} (G : GateOK g) {x y : Binary32}
    (h : g.evalP P0 (.cons y (.cons x .nil)) = true) :
    powfG'.evalP P0 (.cons y (.cons (ExecFloat.Binary.abs x) .nil)) = true ∧ F32.Fin32 x ∧
      F32.val x ≠ 0 ∧ F32.Fin32 y ∧ F32.val y ≠ 0 ∧ ExecFloat.Binary.toNatBits x ≠ pw32.one ∧
      (F32.val x < 0 → IsInt (F32.val y)) ∧
      powR (F32.val (ExecFloat.Binary.abs x)) (F32.val y) = powR (F32.val x) (F32.val y) := by
  obtain ⟨hg, fx, ev⟩ := G.2 x y h
  obtain ⟨-, x0, -, fy, -⟩ := powfG'_ends hg
  obtain ⟨-, -, one, -, -, y0⟩ := powfG'_dom hg
  have xne : F32.val x ≠ 0 := by
    intro c
    rw [F32.val_abs fx, c, abs_zero] at x0
    exact lt_irrefl _ x0
  refine ⟨hg, fx, xne, fy, y0, fun c => one ?_, fun c => ?_, ?_⟩
  · rw [F32.toNatBits_abs32, c]; rfl
  · obtain ⟨n, hn⟩ := ev c
    exact ⟨2 * n, hn⟩
  · rw [F32.val_abs fx]
    rcases lt_or_gt_of_ne xne with c | c
    · obtain ⟨n, hn⟩ := ev c
      rw [hn, powR_int, powR_int, (even_two_mul n).zpow_abs]
    · rw [abs_of_pos c]

/-- **The faithful program** is NaN or within `2^p` ulp, for every `p ≥ 0`, and NaN off its
gate. -/
private theorem pn_spec {g} (G : GateOK g) (nf : Bool) (name : String) (m : Mode) {p : ℤ}
    (hp : 0 ≤ p) {x y : Binary32}
    (h : ExecFloat.Binary.isNaN ((pnFn g nf name).runM m x y) = false) :
    g.evalP P0 (.cons y (.cons x .nil)) = true ∧
      Close32 ((pnFn g nf name).runM m x y) (powR (F32.val x) (F32.val y)) p := by
  rw [pn_run G] at h ⊢
  unfold powCPnM at h ⊢
  by_cases c : g.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right c, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left c]
  refine ⟨c, ?_⟩
  obtain ⟨hg, -, -, -, -, -, -, P⟩ := gate_facts G c
  obtain ⟨ft, et, -, -⟩ := powT_spec nf m tabOK hg
  have cl := pnC_spec m hp ft et
  rwa [two_X (powfG'_ends hg).2.1, P] at cl

/-- Use the short path only for the scalar function. -/
def choose (scalar : Bool) (g : Exp [.f32, .f32] .bool) (nf : Bool) (name : String) : Fn2 :=
  if scalar then ⟨name, Scalar.shortcut (powClampPnIR g nf tab)⟩ else pnFn g nf name

private theorem choose_spec {g} (G : GateOK g) (scalar nf : Bool) (name : String)
    (m : Mode) {p : ℤ} (hp : 0 ≤ p) {x y : Binary32}
    (h : ExecFloat.Binary.isNaN ((choose scalar g nf name).runM m x y) = false) :
    g.evalP P0 (.cons y (.cons x .nil)) = true ∧
      Close32 ((choose scalar g nf name).runM m x y) (powR (F32.val x) (F32.val y)) p := by
  cases scalar with
  | false => exact pn_spec G nf name m hp h
  | true =>
    have e : (choose true g nf name).runM m x y =
        if g.evalP P0 (.cons y (.cons x .nil)) = true ∧ ¬ Scalar.mid (F32.wordOf y)
        then Scalar.edge (F32.wordOf x) (F32.wordOf y)
        else (pnFn g nf name).runM m x y := by
      change (Scalar.shortcut (powClampPnIR g nf tab)).evalM m consts (.cons y (.cons x .nil)) = _
      unfold powClampPnIR powClampIR
      rw [Scalar.shortcut_evalM, G.1]
      rfl
    rw [e] at h ⊢
    split_ifs at h ⊢ with a
    swap
    · exact pn_spec G nf name m hp h
    refine ⟨a.1, ?_⟩
    obtain ⟨hg, fx, -, fy, -, -, -, P⟩ := gate_facts G a.1
    obtain ⟨x1, x2, -, x4, -⟩ := powfG'_dom hg
    obtain ⟨-, -, lo, hi⟩ := logM_spec nf m tabOK x1 x2 x4
    have x0 := (powfG'_ends hg).2.1
    rw [← P, ← two_X x0]
    rw [F32.val_abs fx] at lo hi x0 x4 ⊢
    exact Scalar.edge_spec hp fx fy x0 x4 lo hi a.2

/-- A `_pN` program of `powf` with the faithful program outside round-to-nearest. -/
def tryPowf (scalar : Bool) (c : CertifiedPowf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Pow.powf
  onRun f _ a := match a with
    | .cr => PowSpec32CR fun x y => f (x, y)
    | .p n => PowSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowf c
  alt := choose scalar powfCG nf name
  anyMode m _ := by
    change PowSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((choose scalar powfCG nf name).runM m x y) = false
      then (choose scalar powfCG nf name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, PowEnds.patchExact c.sound.2 nan_fin32 one_bits
      fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (choose_spec powfCG_ok scalar nf name m hp h.2).2
      · exact c.sound.1 x y hd
    · split_ifs with h
      · obtain ⟨-, fx, x0, fy, y0, one, ev, -⟩ :=
          gate_facts powfCG_ok (choose_spec powfCG_ok scalar nf name m le_rfl h.2).1
        exact .inr ⟨fx, x0, fy, ev, fun c => (c.elim y0 one).elim⟩
      · exact .inl rfl
  theorem_ := thm

/-- A `_pN` program of `powrf` with the faithful program outside round-to-nearest. -/
def tryPowrf (scalar : Bool) (c : CertifiedPowrf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TryMode where
  F := Pow.powrf
  onRun f _ a := match a with
    | .cr => PowrSpec32CR fun x y => f (x, y)
    | .p n => PowrSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowrf c
  alt := choose scalar powfG' nf name
  anyMode m _ := by
    change PowrSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((choose scalar powfG' nf name).runM m x y) = false
      then (choose scalar powfG' nf name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, powrEnds_patch c.sound.2 fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (choose_spec powrfCG_ok scalar nf name m hp h.2).2
      · exact c.sound.1 x y hd
    · split_ifs with h
      · exact .inr (choose_spec powrfCG_ok scalar nf name m le_rfl h.2).1
      · exact .inl rfl
  theorem_ := thm

/-- Use the exponent shortcut only in scalar `powf`. -/
def tryPowfSplit (c : CertifiedPowf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TrySplit :=
  ⟨tryPowf true c hp nf name thm, pnFn powfCG nf name, (tryPowf false c hp nf name thm).anyMode⟩

/-- Use the exponent shortcut only in scalar `powrf`. -/
def tryPowrfSplit (c : CertifiedPowrf) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) : TrySplit :=
  ⟨tryPowrf true c hp nf name thm, pnFn powfG' nf name, (tryPowrf false c hp nf name thm).anyMode⟩

/-! ## Correctly rounded -/

/-- `x^1` and `x^2` of the exact test, rounded in `m`. -/
private theorem fb_spec (m : Mode) {x y : Binary32} (hx : F32.Fin32 x) (x0 : 0 < F32.val x) :
    ExecFloat.Binary.isNaN (powFb m x y) = true ∨
      F32.IsRound m ((2 : ℝ) ^ (F32.val y * Real.logb 2 (F32.val x))) (powFb m x y) := by
  rw [two_X x0]
  unfold powR
  obtain ⟨fa, va⟩ := extM_spec m hx
  have xm : F32.val x ≤ F32.maxR := (le_abs_self _).trans (F32.abs_val_le_max hx)
  have word : ∀ w : ℕ, BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = BitVec.ofNat 32 w →
      w < 2 ^ 32 → y = ExecFloat.Binary.ofNatBits w := by
    intro w h hw
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
      Nat.mod_eq_of_lt hw] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits y, this]
  unfold powFb
  by_cases c1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x3f800000#32
  · rw [ite_eq_left c1]
    right
    have y1 : F32.val y = 1 := by
      rw [word _ c1 (by norm_num)]
      have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
      exact this.trans (by push_cast; rfl)
    rw [y1, Real.rpow_one, ← va]
    exact F64.rndM_isRound m fa (va ▸ x0) (va ▸ xm) (va ▸ x0) rfl
  rw [ite_eq_right c1]
  by_cases c2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) = 0x40000000#32
  swap
  · rw [ite_eq_right c2]; exact .inl nanF_isNaN
  rw [ite_eq_left c2]
  have y2 : F32.val y = 2 := by
    rw [word _ c2 (by norm_num)]
    have := (F32.of_decodes (w := 0x40000000) (q := 2) (by decide +kernel)).2
    exact this.trans (by push_cast; rfl)
  have g : OnGrid (val (extM m x) * val (extM m x)) := by
    obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
    have b : |n * n| < 2 ^ 53 := by
      have a : |n| ≤ 2 ^ 24 := by omega
      rw [abs_mul]
      exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans_lt (by norm_num)
    have := onGrid_of_int (n * n) (e + e) b (by omega)
    rw [va, hv]
    rwa [show (n : ℝ) * 2 ^ e * ((n : ℝ) * 2 ^ e) = ((n * n : ℤ) : ℝ) * 2 ^ (e + e) by
      rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  have sb : |val (extM m x) * val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    have a : |F32.val x| ≤ 2 ^ (128 : ℤ) := Mathri.Pow.abs_le_128 hx
    rw [va, abs_mul]
    exact (mul_le_mul a a (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fs, vs⟩ := mulM_exact m fa fa sb g
  by_cases c3 : mul64M m (extM m x) (extM m x) < f64w wTop
  swap
  · rw [ite_eq_right c3]; exact .inl nanF_isNaN
  rw [ite_eq_left c3]
  right
  have e2 : F32.val x ^ F32.val y = val (mul64M m (extM m x) (extM m x)) := by
    rw [y2, Real.rpow_two, sq]
    change _ = val (ExecFloat.Binary.mul (extM m x) (extM m x) m)
    rw [vs, va]
  have s0 : 0 < val (mul64M m (extM m x) (extM m x)) := by
    rw [← e2]; exact Real.rpow_pos_of_pos x0 _
  have sm : val (mul64M m (extM m x) (extM m x)) ≤ F32.maxR := by
    have t := (of_decodes (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel))
    have := (lt_iff fs t.1).1 c3
    change _ < val (f64w wTop) at this
    rw [show val (f64w wTop) = _ from t.2] at this
    refine this.le.trans ?_
    rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
  rw [e2]
  exact F64.rndM_isRound m fs s0 sm s0 rfl

/-- **The correctly rounded program** is NaN, or `x^y` rounded in the mode, on its gate. -/
private theorem cr_spec {g} (G : GateOK g) (nf : Bool) (name : String) (m : Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN ((crFn g nf name).runM m x y) = true ∨
      (g.evalP P0 (.cons y (.cons x .nil)) = true ∧
        F32.IsRound m (powR (F32.val x) (F32.val y)) ((crFn g nf name).runM m x y)) := by
  rw [cr_run G]
  unfold powCCrM
  by_cases c : g.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right c]; exact .inl nanF_isNaN
  rw [ite_eq_left c]
  obtain ⟨hg, fx, -, -, -, -, -, P⟩ := gate_facts G c
  have x0 : 0 < F32.val (ExecFloat.Binary.abs x) := (powfG'_ends hg).2.1
  obtain ⟨ft, et, X0, XB⟩ := powT_spec nf m tabOK hg
  have v1 : val (f64w wOne) = 1 := by
    have := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact this.2
  have fb := fb_spec m (y := y) (F32.abs_fin fx) x0
  rw [← one_mul ((2 : ℝ) ^ (F32.val y * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)))), ← v1] at fb
  unfold tab
  have tb : |val (powT nf m (fkTab Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll)
      (ExecFloat.Binary.abs x) y)| ≤ 2 ^ 150 := by
    have a := abs_sub_abs_le_abs_sub (val (powT nf m (fkTab Log2.F64.Data.W.R Log2.F64.Data.W.Lh
      Log2.F64.Data.W.Ll) (ExecFloat.Binary.abs x) y))
      (F32.val y * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)))
    have b := mul_le_mul_of_nonneg_left XB (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 45)
    have d : (1 : ℝ) / 2 ^ 45 * 2 ^ 140 + 2 ^ 140 ≤ 2 ^ 150 := by norm_num
    exact le_trans (by linarith only [a, b, XB, et]) d
  rcases crC_eq m (powFb m (ExecFloat.Binary.abs x) y) ft tb with n | e
  · exact .inl n
  rw [e]
  rcases crM_spec m ft (.inl rfl) X0 XB et fb with n | r
  · exact .inl n
  · rw [v1, one_mul, two_X x0, P] at r
    exact .inr ⟨c, r⟩

/-- `mathri_powf_cr` outside round-to-nearest: with FMA, or without (`nf`). -/
def powfTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "powf"
  F := .mk fun p : ℝ × ℝ => powR p.1 p.2
  dom p := p.1 ≠ 0 ∧ (0 < p.1 ∨ IsInt p.2)
  alt := crFn powfCG nf name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn powfCG nf name).runM m d.1 d.2) = true ∨ _
    refine (cr_spec powfCG_ok nf _ m d.1 d.2).imp_right fun ⟨c, r⟩ => ?_
    obtain ⟨-, fx, x0, fy, -, -, ev, -⟩ := gate_facts powfCG_ok c
    refine ⟨⟨fx, fy⟩, ⟨x0, ?_⟩, ?_⟩
    · exact (lt_or_gt_of_ne x0).elim (fun c => .inr (ev c)) .inl
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => powR p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((crFn powfCG nf name).runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := thm

/-- `mathri_powrf_cr` outside round-to-nearest, as `powfTryDir`. -/
def powrfTryDir (nf : Bool) (name thm : String) : TryDir where
  k := .f32x2
  func := "powrf"
  F := .mk fun p : ℝ × ℝ => powR p.1 p.2
  dom p := 0 < p.1
  alt := crFn powfG' nf name
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((crFn powfG' nf name).runM m d.1 d.2) = true ∨ _
    refine (cr_spec powrfCG_ok nf _ m d.1 d.2).imp_right fun ⟨c, r⟩ => ?_
    obtain ⟨fx, x0, -, fy, -⟩ := powfG'_ends c
    refine ⟨⟨fx, fy⟩, x0, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => powR p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((crFn powfG' nf name).runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := thm

def powfDir : TryDir := powfTryDir false "mathri_powf_cr_any" "Mathri.Pow.F32.Any.powfDir"

def powrfDir : TryDir := powrfTryDir false "mathri_powrf_cr_any" "Mathri.Pow.F32.Any.powrfDir"

/-! ## The instances -/

def powf_p0 : TrySplit := tryPowfSplit ClampInst.powf_p0_f64 (by decide) false "mathri_powf_p0_any"
  "Mathri.Pow.F32.Any.powf_p0"
def powf_p7 : TrySplit := tryPowfSplit ClampInst.powf_p7 (by decide) false "mathri_powf_p7_any"
  "Mathri.Pow.F32.Any.powf_p7"
def powf_p9 : TryMode := tryPowf false P9.Inst.powf_p9 (by decide) false "mathri_powf_p9_any"
  "Mathri.Pow.F32.Any.powf_p9"
def powf_p14 : TryMode := tryPowf false P14.Inst.powf_p14 (by decide) false "mathri_powf_p14_any"
  "Mathri.Pow.F32.Any.powf_p14"
def powf_p14_f64 : TrySplit := tryPowfSplit ClampInst.powf_p14_f64 (by decide) false
  "mathri_powf_p14_f64_any" "Mathri.Pow.F32.Any.powf_p14_f64"

def powrf_p0 : TrySplit := tryPowrfSplit ClampInst.powrf_p0_f64 (by decide) false "mathri_powrf_p0_any"
  "Mathri.Pow.F32.Any.powrf_p0"
def powrf_p7 : TrySplit := tryPowrfSplit ClampInst.powrf_p7 (by decide) false "mathri_powrf_p7_any"
  "Mathri.Pow.F32.Any.powrf_p7"
def powrf_p9 : TryMode := tryPowrf false P9.Inst.powrf_p9 (by decide) false "mathri_powrf_p9_any"
  "Mathri.Pow.F32.Any.powrf_p9"
def powrf_p14 : TryMode := tryPowrf false P14.Inst.powrf_p14 (by decide) false "mathri_powrf_p14_any"
  "Mathri.Pow.F32.Any.powrf_p14"
def powrf_p14_f64 : TrySplit := tryPowrfSplit ClampInst.powrf_p14_f64 (by decide) false
  "mathri_powrf_p14_f64_any" "Mathri.Pow.F32.Any.powrf_p14_f64"

namespace NoFma

def powf_p0 : TrySplit := tryPowfSplit ClampInst.NoFma.powf_p0_f64 (by decide) true
  "mathri_powf_p0_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p0"
def powf_p7 : TrySplit := tryPowfSplit ClampInst.NoFma.powf_p7 (by decide) true
  "mathri_powf_p7_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p7"
def powf_p9 : TryMode := tryPowf false P9.NoFma.powf_p9 (by decide) true
  "mathri_powf_p9_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p9"
def powf_p14 : TryMode := tryPowf false P14.NoFma.powf_p14 (by decide) true
  "mathri_powf_p14_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p14"
def powf_p14_f64 : TrySplit := tryPowfSplit ClampInst.NoFma.powf_p14_f64 (by decide) true
  "mathri_powf_p14_f64_nofma_any" "Mathri.Pow.F32.Any.NoFma.powf_p14_f64"

def powrf_p0 : TrySplit := tryPowrfSplit ClampInst.NoFma.powrf_p0_f64 (by decide) true
  "mathri_powrf_p0_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p0"
def powrf_p7 : TrySplit := tryPowrfSplit ClampInst.NoFma.powrf_p7 (by decide) true
  "mathri_powrf_p7_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p7"
def powrf_p9 : TryMode := tryPowrf false P9.NoFma.powrf_p9 (by decide) true
  "mathri_powrf_p9_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p9"
def powrf_p14 : TryMode := tryPowrf false P14.NoFma.powrf_p14 (by decide) true
  "mathri_powrf_p14_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p14"
def powrf_p14_f64 : TrySplit := tryPowrfSplit ClampInst.NoFma.powrf_p14_f64 (by decide) true
  "mathri_powrf_p14_f64_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrf_p14_f64"

def powfDir : TryDir :=
  powfTryDir true "mathri_powf_cr_nofma_any" "Mathri.Pow.F32.Any.NoFma.powfDir"

def powrfDir : TryDir :=
  powrfTryDir true "mathri_powrf_cr_nofma_any" "Mathri.Pow.F32.Any.NoFma.powrfDir"

end NoFma

end Mathri.Pow.F32.Any
