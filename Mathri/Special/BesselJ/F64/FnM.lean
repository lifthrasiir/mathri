/-
The binary64 `j0`, `j1` below 44 in the directed rounding modes, in the caller's mode, with FMA (docs/besselj.md): the row of the
table nearest to `|x|`, by a number that a rounding in any mode leaves right or next to a boundary (`ixM`), the kernel of
`KerM.lean`, and `Mathri.F64.fixDD`. `jDM` is the model and `jDFn` the program.
-/
module

public import Mathri.Special.BesselJ.F64.TabM
public import Mathri.Special.BesselJ.F64.Parts
public import Mathri.Special.BesselJ.F64.RowIR
public import Mathri.F64.ModeOut
import Mathri.Special.BesselIn.F64.Range
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.Special.Jincpi.Real
import Mathri.F64.Near
import Mathri.F64.Abs
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `2^10 + 1/2`. -/
def wK10 : ℕ := 0x4090020000000000

/-- The multiple of `π/8` nearest to `a`, in every mode, or its neighbour next to a boundary. -/
def ixM (m : Mode) (a : Binary64) : BitVec 32 := BitVec.setWidth 32 (bw (fma64M m a (d64 wEOP) (d64 wK10)) >>> 42) &&& 0x3ff#32

/-- `j0`, `j1` for `|x| < 44`. -/
noncomputable def jDM (m : Mode) (n : ℕ) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let v := rowVM m T ((ixM m (ofW u)).toNat % 128) (ofW u)
  if n = 0 then v else if u.toNat < w60.toNat then mul64M m x (d64 0x3fe0000000000000) else ofW (bw v ^^^ (bw x &&& wSgn))

/-! ## The program -/

section
variable {Γ : List Ty}

def ixMIR (a : Exp Γ .f64) : Exp Γ .u32 := .and (.trunc (.shr (.bits64 (.fma64 a (.f64 wEOP) (.f64 wK10))) 42)) (.word 0x3ff#32)

/-- `|a|`, on its word. -/
def magIR (a : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- The environment of `rowEMIR`. -/
abbrev ctxE (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: Γ

/-- The end of a row, on `[e, s, sm, lg, h0, p, c1h, z, j, r, a, …]`. -/
def rowEMIR (nT : String) (T : List (BitVec 64)) : Exp (ctxE Γ) .f64 :=
  .let_ "l" (lCall true nT T (v# 8) (v# 7) (.fma64 (v# 7) (v# 6) (.neg64 (v# 5))) (v# 0)) <|
  .let_ "h" (v# 2) <|
  .let_ "lo" (v# 1) fixDDIR

/-- The larger and the smaller of `h0` and `p`, and their sum; on `[p, c1h, z, j, r, a, …]`. -/
def rowMIR (nT : String) (T : List (BitVec 64)) : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: Γ) .f64 :=
  .let_ "h0" (wdIR nT T (v# 3) 1) <|
  .let_ "lg" (.ite (.lt64 (magIR (v# 0)) (magIR (v# 1))) (v# 1) (v# 0)) <|
  .let_ "sm" (.ite (.lt64 (magIR (v# 1)) (magIR (v# 2))) (v# 1) (v# 2)) <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) <|
  rowEMIR nT T

/-- The row, on `[r, a, …]`. -/
def rowDIR (nT : String) (T : List (BitVec 64)) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "The function near the center c of the row r: h0 + h1 + z*(c1h + c1l) + z^2*(k2 + z*(k3 + ...)), z = a - c, as s + l.") <|
  .let_ "j" (.shl (v# 0) 4) <|
  .let_ "z" (.sub64 (v# 2) (wdIR nT T (v# 0) 0)) <|
  .let_ "c1h" (wdIR nT T (v# 1) 3) <|
  .let_ "p" (.mul64 (v# 1) (v# 0)) (rowMIR nT T)

end

/-- The program. -/
def jDFn (n : ℕ) (nT : String) (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "a" (.ofBits64 (v# 0)) <|
  .note (.rem "The row of the multiple of pi/8 nearest to |x|, |x| < 44.") <|
  .let_ "r" (ixMIR (v# 0)) <|
  if n = 0 then rowDIR nT T else
    .let_ "v" (rowDIR nT T) <|
    .note (.rem "The sign of x; x/2 for |x| < 2^-60.") <|
    -- [v, r, a, u, x]
    .let_ "s" (.ofBits64 (.xor (.bits64 (v# 0)) (.and (.bits64 (v# 4)) (.word wSgn)))) <|
    .let_ "t" (.mul64 (v# 5) (.f64 0x3fe0000000000000)) <|
    .ite (.ult (v# 5) (.word w60)) (v# 0) (v# 1)⟩

/-! ## They are the same -/

section
variable {Γ : List Ty} (m : Mode)

theorem let_evM {nm : String} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalM m rw32 ρ = b.evalM m rw32 (.cons (e.evalM m rw32 ρ) ρ) := rfl

theorem note_evM {n : Note} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) : (Exp.note n e).evalM m rw32 ρ = e.evalM m rw32 ρ := rfl

theorem call_evM {ps : List Ty} {t : Ty} (n : String) (h : Inline) (e : Exp (ps.reverseAux []) t) (a : Exp Γ (.tup ps)) (p : List String) (ρ : Env Γ) :
    (Exp.call n h e a p).evalM m rw32 ρ = e.evalM m rw32 (Env.nil.pushT (a.evalM m rw32 ρ)) := rfl

theorem wdIR_evalM (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (j : Exp Γ .u32) {k : ℕ} (hk : k < 16) (ρ : Env Γ) (r : BitVec 32)
    (hj : j.evalM m rw32 ρ = r <<< 4) : (wdIR nT T j k).evalM m rw32 ρ = SL.word ((rowT16 T (r.toNat % 128)).getD k 0) := by
  have e : (r <<< 4 + BitVec.ofNat 32 k).toNat % T.length = 16 * (r.toNat % 128) + k := by
    rw [hT, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have l : 16 * (r.toNat % 128) + k < T.length := by omega
  have g : (rowT16 T (r.toNat % 128)).getD k 0 = (T.getD (16 * (r.toNat % 128) + k) 0).toNat := by
    unfold rowT16
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_eq_getElem l]
    rfl
  rw [g, ← e, ← hj]
  rfl

theorem lBody_evalM (ρ : Env (SL.Ctx [] 16)) : (lBody true).evalM m rw32 ρ = (SL.runM m lOps (SL.vals 16 ρ)).getD 0 (SL.word 0) := by
  unfold lBody
  rw [ite_eq_left rfl, SL.compile_evalM]
  exact SL.varIR_runM m rw32 lOps 16 0 ρ

theorem lCall_evalM (nT : String) (T : List (BitVec 64)) (j : Exp Γ .u32) (z pe e : Exp Γ .f64) (ρ : Env Γ) (w : ℕ → Binary64)
    (hw : ∀ k < 15, (wdIR nT T j (k + 1)).evalM m rw32 ρ = w k) :
    (lCall true nT T j z pe e).evalM m rw32 ρ = lVM m w (z.evalM m rw32 ρ) (pe.evalM m rw32 ρ) (e.evalM m rw32 ρ) := by
  unfold lVM lIn
  rw [← hw 14 (by decide), ← hw 13 (by decide), ← hw 12 (by decide), ← hw 11 (by decide), ← hw 10 (by decide), ← hw 9 (by decide), ← hw 8 (by decide),
    ← hw 7 (by decide), ← hw 6 (by decide), ← hw 5 (by decide), ← hw 4 (by decide), ← hw 3 (by decide), ← hw 1 (by decide)]
  exact (call_evM m (ps := p16) _ _ _ _ _ ρ).trans (lBody_evalM m _)

private theorem iteP {c : Prop} [Decidable c] {t : Ty} (a b : t.denote) : (if decide c = true then a else b) = if c then a else b := by
  by_cases h : c <;> simp [h]

theorem rowEMIR_evalM (nT : String) (T : List (BitVec 64)) (e s sm lg h0 p c z a : Binary64) (j r : BitVec 32) (ρ : Env Γ) (w : ℕ → Binary64)
    (hw : ∀ k < 15, (wdIR nT T (Γ := ctxE Γ) (v# 8) (k + 1)).evalM m rw32
      (.cons e (.cons s (.cons sm (.cons lg (.cons h0 (.cons p (.cons c (.cons z (.cons (t := .u32) j (.cons (t := .u32) r (.cons a ρ))))))))))) = w k) :
    (rowEMIR nT T).evalM m rw32
      (.cons e (.cons s (.cons sm (.cons lg (.cons h0 (.cons p (.cons c (.cons z (.cons (t := .u32) j (.cons (t := .u32) r (.cons a ρ))))))))))) =
      fixDD m s (lVM m w z (fma64M m z c (-p)) e) := by
  have h := lCall_evalM m nT T (Γ := ctxE Γ) (v# 8) (v# 7) (.fma64 (v# 7) (v# 6) (.neg64 (v# 5))) (v# 0) _ w hw
  unfold rowEMIR
  rw [let_evM, h, let_evM, let_evM]
  rfl

private theorem srt_ite (h p : Binary64) :
    (if decide (Prim.fabs.sem (h, ()) < Prim.fabs.sem (p, ())) = true then p else h) = (srt h p).1 ∧
      (if decide (Prim.fabs.sem (h, ()) < Prim.fabs.sem (p, ())) = true then h else p) = (srt h p).2 := by
  unfold srt
  by_cases c : Prim.fabs.sem (h, ()) < Prim.fabs.sem (p, ()) <;> simp [c]

theorem rowDIR_evalM (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (r : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    (rowDIR nT T).evalM m rw32 (.cons (t := .u32) r (.cons a ρ)) = rowVM m T (r.toNat % 128) a := by
  have W : ∀ {Γ : List Ty} (j : Exp Γ .u32) (ρ : Env Γ), j.evalM m rw32 ρ = r <<< 4 → ∀ k < 15,
      (wdIR nT T j (k + 1)).evalM m rw32 ρ = wf (rowT16 T (r.toNat % 128)).tail k := fun j ρ h k hk => by
    rw [wdIR_evalM m nT hT j (by omega) ρ r h]
    unfold wf
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
  have W0 : ∀ {Γ : List Ty} (j : Exp Γ .u32) (ρ : Env Γ), j.evalM m rw32 ρ = r <<< 4 →
      (wdIR nT T j 0).evalM m rw32 ρ = SL.word ((rowT16 T (r.toNat % 128)).headD 0) := fun j ρ h => by
    rw [wdIR_evalM m nT hT j (by omega) ρ r h]
    cases rowT16 T (r.toNat % 128) <;> rfl
  unfold rowVM kerVM
  generalize wf (rowT16 T (r.toNat % 128)).tail = w at *
  generalize SL.word ((rowT16 T (r.toNat % 128)).headD 0) = c at *
  unfold rowDIR
  rw [note_evM, let_evM, let_evM]
  have z1 : (Exp.sub64 (v# 2) (wdIR nT T (Γ := .u32 :: .u32 :: .f64 :: Γ) (v# 0) 0)).evalM m rw32
      (.cons (t := .u32) (r <<< 4) (.cons (t := .u32) r (.cons a ρ))) = sub64M m a c :=
    congrArg (fun t => sub64M m a t) (W0 (Γ := .u32 :: .u32 :: .f64 :: Γ) (v# 0) (.cons (t := .u32) (r <<< 4) (.cons (t := .u32) r (.cons a ρ))) rfl)
  refine (congrArg (fun z => Exp.evalM m rw32 _ (Env.cons (t := .f64) z _)) z1).trans ?_
  generalize sub64M m a c = z
  rw [let_evM, W _ _ rfl 2 (by decide), let_evM]
  unfold rowMIR
  rw [let_evM, W _ _ rfl 0 (by decide), let_evM, let_evM, let_evM, let_evM]
  refine (rowEMIR_evalM m nT T _ _ _ _ _ _ _ _ _ _ _ _ w fun k hk => W _ _ rfl k hk).trans ?_
  obtain ⟨S1, S2⟩ := srt_ite (w 0) (mul64M m z (w 2))
  have E : ∀ t : Binary64 × Binary64, t = srt (w 0) (mul64M m z (w 2)) →
      fixDD m (add64M m t.1 t.2) (lVM m w z (fma64M m z (w 2) (-mul64M m z (w 2))) (sub64M m t.2 (sub64M m (add64M m t.1 t.2) t.1))) =
        fixDD m (kerVM m w z).1 (kerVM m w z).2 := fun t h => by rw [h]; rfl
  exact E (_, _) (Prod.ext S1 S2)

end

theorem jDFn_runM (m : Mode) (n : ℕ) (nT : String) {T : List (BitVec 64)} (hT : T.length = 2048) (name : String) (x : Binary64) :
    (jDFn n nT T name).runM m x = jDM m n T x := by
  show (jDFn n nT T name).body.evalM m rw32 (.cons x .nil) = _
  unfold jDFn jDM
  dsimp only
  rw [let_evM, let_evM, note_evM, let_evM]
  by_cases h : n = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact rowDIR_evalM m nT hT _ _ _
  · rw [ite_eq_right h, ite_eq_right h, let_evM, rowDIR_evalM m nT hT, note_evM, let_evM, let_evM]
    exact iteP _ _

/-! ## The number of the row -/

private theorem word_arith {w t : ℕ} (h : w % 4503599627370496 = t) : w / 4398046511104 % 4294967296 % 1024 = t / 4398046511104 := by
  omega

private theorem int_arith {n : ℤ} {N : ℕ} (hN : N ≤ 1000) (b0 : 4503599627370496 ≤ n)
    (b1 : n < 4503599627370496 + (N + 1) * 4398046511104) :
    ∃ t : ℕ, n = 4503599627370496 + t ∧ t / 4398046511104 ≤ N ∧ n < 9007199254740992 := by
  refine ⟨(n - 4503599627370496).toNat, ?_, ?_, ?_⟩ <;> omega

private theorem kEM : Fin64 (d64 wEOP) ∧ val (d64 wEOP) = 5734161139222659 / 2 ^ 51 ∧ Fin64 (d64 wK10) ∧ val (d64 wK10) = 2049 / 2 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wEOP) (q := 5734161139222659 / 2 ^ 51) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wK10) (q := 2049 / 2) (by decide +kernel)
  push_cast at v1 v2
  exact ⟨f1, v1, f2, v2⟩

/-- A number next to `X + 2^10 + 1/2` has the integer nearest to `X` in its top bits. -/
private theorem nrK {k : Binary64} (fk : Fin64 k) {X : ℝ} (near : |val k - (X + 2049 / 2)| ≤ 1 / 2 ^ 41) (h0 : 0 ≤ X) {N : ℕ} (hN : N ≤ 1000)
    (h1 : X ≤ N + 1 / 2 - 1 / 2 ^ 40) :
    ∃ j ≤ N, (BitVec.setWidth 32 (bw k >>> 42) &&& 0x3ff#32).toNat = j ∧ (j : ℝ) - 1 / 2 - 1 / 2 ^ 41 ≤ X ∧ X ≤ j + 1 / 2 + 1 / 2 ^ 41 := by
  have hNR : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  obtain ⟨n1, n2⟩ := abs_le.1 near
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 10 (by
    rw [abs_of_nonneg (by norm_num at n1; linarith only [n1, h0])]; norm_num at n1 ⊢; linarith only [n1, h0])
  norm_num at hn
  have hn' : val k * 2 ^ 42 = n := by rw [hn]; ring
  have b0 : (4503599627370496 : ℤ) ≤ n := by
    have : ((4503599627370496 : ℤ) : ℝ) ≤ n := by rw [← hn']; push_cast; norm_num at n1 ⊢; linarith only [n1, h0]
    exact_mod_cast this
  have b1 : n < 4503599627370496 + (N + 1) * 4398046511104 := by
    have : (n : ℝ) < ((4503599627370496 + (N + 1) * 4398046511104 : ℤ) : ℝ) := by
      rw [← hn']; push_cast; norm_num at n2 h1 ⊢; linarith only [n2, h1]
    exact_mod_cast this
  obtain ⟨t, ht, tN, b2⟩ := int_arith hN b0 b1
  have hw := toNatBits_mod_normal k fk n (-42) (by rw [hn]; norm_num) b0 b2 (by norm_num)
  have hb := (ExecFloat.Binary.toModel k).toNatBits_lt_two_pow
  change ExecFloat.Binary.toNatBits k < 2 ^ 64 at hb
  have hw' : ExecFloat.Binary.toNatBits k % 4503599627370496 = t := by
    rw [ht, add_sub_cancel_left] at hw; exact_mod_cast hw
  have e : (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k)) >>> 42).setWidth 32 &&& 0x3ff#32).toNat = t / 4398046511104 := by
    rw [BitVec.toNat_and, show (0x3ff#32).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb]
    exact word_arith hw'
  refine ⟨t / 4398046511104, tN, e, ?_, ?_⟩
  · have a1 : ((t / 4398046511104 : ℕ) : ℝ) * (4398046511104 : ℕ) ≤ t := by exact_mod_cast Nat.div_mul_le_self t 4398046511104
    rw [ht] at hn'; push_cast at hn' a1
    norm_num at n2 hn' ⊢; linarith only [n2, hn', a1]
  · have a1 : (t : ℝ) ≤ (((t / 4398046511104 : ℕ) : ℝ) + 1) * (4398046511104 : ℕ) := by
      exact_mod_cast (Nat.lt_div_mul_add (a := t) (b := 4398046511104) (by norm_num)).le.trans (by rw [Nat.add_mul, one_mul])
    rw [ht] at hn'; push_cast at hn' a1
    norm_num at n1 hn' ⊢; linarith only [n1, hn', a1]

/-- **The row.** -/
theorem ixM_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 44) :
    ∃ i < 113, (ixM m a).toNat = i ∧ ((bJ i).1 : ℝ) ≤ val a ∧ val a ≤ (bJ i).2 := by
  obtain ⟨fE, vE, fK, vK⟩ := kEM
  have p0 : 0 ≤ val a * val (d64 wEOP) := mul_nonneg h0 (by rw [vE]; positivity)
  have p1 : val a * val (d64 wEOP) ≤ 1121 / 10 := by
    rw [vE]; refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_; norm_num
  have s0 : |val a * val (d64 wEOP) + val (d64 wK10)| ≤ 2030 := by
    rw [vK, abs_of_nonneg (by linarith only [p0])]; linarith only [p1]
  obtain ⟨fk, vk⟩ := fmaM_val m fa fE fK (s0.trans (by norm_num))
  have ek := roundAtM_err m (val a * val (d64 wEOP) + val (d64 wK10))
  rw [← vk, u_val] at ek
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have near : |val (fma64M m a (d64 wEOP) (d64 wK10)) - (val a * val (d64 wEOP) + 2049 / 2)| ≤ 1 / 2 ^ 41 := by
    rw [vK] at s0 ek
    change |val (fma64M m a (d64 wEOP) (d64 wK10)) - _| ≤ _ at ek
    norm_num at s0 ek hη ⊢; linarith only [s0, ek, hη]
  obtain ⟨j, hj, ej, l, r⟩ := nrK (show Fin64 (fma64M m a (d64 wEOP) (d64 wK10)) from fk) near p0 (N := 112) (by norm_num) (by push_cast; norm_num; linarith only [p1])
  refine ⟨j, by omega, ej, ?_, ?_⟩
  · unfold bJ piQ
    rw [vE] at l
    push_cast
    norm_num at l ⊢
    have : (j : ℝ) ≤ 112 := by exact_mod_cast hj
    linarith only [l, this]
  · unfold bJ piQ
    rw [vE] at r
    push_cast
    norm_num at r ⊢
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith only [r, this]

/-! ## `x/2` for tiny `x` -/

private theorem tsHalf {A : ℝ} (hA : OnGrid A) (h : 2 ^ (-1021 : ℤ) ≤ |A|) : OnGrid (A / 2) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hA
  rcases eq_or_lt_of_le he with rfl | he'
  · exfalso
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-1074 : ℤ) by positivity)] at h
    have e2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e2] at h
    have := le_of_mul_le_mul_right h (by positivity)
    rw [← Int.cast_abs] at this
    have : (2 : ℤ) ^ 53 ≤ |m| := by exact_mod_cast this
    omega
  · refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [zpow_sub_one₀ (by norm_num)]; ring

/-- Half a grid point rounded in any mode. -/
private theorem rndM_half (m : Mode) {A : ℝ} (hA : OnGrid A) : |Model.roundAt fmt (A / 2) m - A / 2| ≤ 2 ^ (-1075 : ℤ) := by
  obtain ⟨n, e, rfl, hn, he⟩ := hA
  have T : (0 : ℝ) < 2 ^ (-1075 : ℤ) := by positivity
  have t : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; ring
  rcases eq_or_lt_of_le he with rfl | he'
  · have g : ∀ k : ℤ, |k| ≤ 2 ^ 53 → OnGrid ((k : ℝ) * 2 ^ (-1074 : ℤ)) := fun k hk => onGrid_of_int_le k _ hk le_rfl
    rw [abs_lt] at hn
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show (((2 * k : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) / 2 = k * 2 ^ (-1074 : ℤ) by push_cast; ring,
        roundAtM_of_onGrid m (g k (by rw [abs_le]; omega)), sub_self, abs_zero]
      exact T.le
    · rw [show (((2 * k + 1 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) / 2 = (2 * k + 1) * 2 ^ (-1075 : ℤ) by rw [t]; push_cast; ring]
      obtain ⟨r1, r2⟩ := roundAtM_between m (g k (by rw [abs_le]; omega)) (g (k + 1) (by rw [abs_le]; omega))
        (z := (2 * k + 1) * 2 ^ (-1075 : ℤ)) (by rw [t]; linarith only [T]) (by rw [t]; push_cast; linarith only [T])
      rw [t] at r1 r2
      push_cast at r2
      rw [abs_le]; constructor <;> linarith only [r1, r2]
  · rw [show (n : ℝ) * 2 ^ e / 2 = n * 2 ^ (e - 1) by rw [zpow_sub_one₀ (by norm_num)]; ring, roundAtM_of_onGrid m ⟨n, e - 1, rfl, hn, by omega⟩, sub_self, abs_zero]
    exact T.le

theorem half_specM (m : Mode) {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 60) : Ok (mul64M m x (d64 0x3fe0000000000000)) (jR 1 (val x)) := by
  obtain ⟨fH, vH⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vH
  have vH : val (d64 0x3fe0000000000000) = 1 / 2 := vH
  have x1 : |val x| ≤ 1 := h.trans (by norm_num)
  obtain ⟨f, v⟩ := mulM_spec m fx fH (by rw [vH, abs_mul]; norm_num; linarith only [x1])
  refine ⟨f, ?_⟩
  change val (mul64M m x (d64 0x3fe0000000000000)) = _ at v
  -- `J₁` next to `x/2`
  have hJ : |jR 1 (val x) - val x / 2| ≤ |val x| / 2 ^ 56 := by
    have e : ∀ t : ℝ, jR 1 t = t / 2 * E (ic 1) (-(|t| ^ 2 / 4)) := fun t => by rw [sq_abs]; exact jR_one t
    rcases eq_or_ne (val x) 0 with z | z
    · rw [e, z]; norm_num
    · have p := abs_pos.2 z
      have g := Mathri.Special.Jincpi.jinc_one p (h.trans (by norm_num))
      rw [Mathri.Special.Jincpi.jR_div p] at g
      rw [e, show val x / 2 * E (ic 1) (-(|val x| ^ 2 / 4)) - val x / 2 = val x / 2 * (E (ic 1) (-(|val x| ^ 2 / 4)) - 1) by ring, abs_mul]
      refine (mul_le_mul_of_nonneg_left g (abs_nonneg _)).trans (le_of_eq ?_)
      rw [abs_div, abs_two]; ring
  rw [vH, show val x * (1 / 2) = val x / 2 by ring] at v
  by_cases hs : |val x| < 2 ^ (-1021 : ℤ)
  · have r := rndM_half m (onGrid_val fx)
    rw [← v] at r
    refine le_trans ?_ (ulp64_ge_min _)
    have k : |val x| / 2 ^ 56 ≤ 2 ^ (-1075 : ℤ) := by
      rw [div_le_iff₀ (by positivity)]
      refine hs.le.trans ?_
      rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have t : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) := by rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; ring
    rw [t, show val (mul64M m x (d64 0x3fe0000000000000)) - jR 1 (val x) = (val (mul64M m x (d64 0x3fe0000000000000)) - val x / 2) - (jR 1 (val x) - val x / 2) by ring]
    exact (abs_sub _ _).trans (add_le_add r (hJ.trans k))
  · rw [v, roundAtM_of_onGrid m (tsHalf (onGrid_val fx) (not_lt.1 hs)), abs_sub_comm]
    refine hJ.trans (le_trans ?_ (ulp_ge _))
    have a := abs_sub_abs_le_abs_sub (val x / 2) (jR 1 (val x))
    rw [abs_sub_comm (val x / 2), abs_div, abs_two] at a
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_cast]
    have p := abs_nonneg (val x)
    norm_num at hJ a ⊢
    linarith only [hJ, a, p]

end Mathri.Special.BesselJ.F64
