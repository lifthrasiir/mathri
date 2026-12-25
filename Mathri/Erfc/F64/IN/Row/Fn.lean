/-
The binary64 `erfc_in` with FMA with a fast path (docs/erfc.md): the rows of `erfc_cr`'s first stage
and the neighbour test (`Mathri.Erf.rowNbr`).

    if 2^-60 ≤ |x| and -95.5/16 < x < 32.5/16
      s, l                                        s + l near erfc x (`Mathri.Erfc.erfcRow_val`)
      lo = s + (l - w);  hi = s + (l + w)         w a little less than half a unit of s
      [lo, hi] if they are adjacent in one binade, else slow(x)
    if 0 < |x| < 2^-55, 27.25 ≤ x or x ≤ -95/16, finite: the ends next to 1, 0 or 2 (`erfcInTail`)
    else slow(x)

`slow` is a whole `erfc_in`, a function of its own that the SPMD versions run on all lanes. The fast
path needs no axiom.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erfc.F64.Row.Spec
public import Mathri.Erf.F64.Row.Nbr
public import Mathri.Erfc.F64.Row.Tail
public import Mathri.Erfc.Spec
import Mathri.Erfc.F64.IN.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Numerics (erfc erfc_pos)

/-- The word of the constant of the row's test. -/
def rcC (T : List (BitVec 64)) (x : Binary64) : BitVec 64 :=
  T.getD ((rcR x (rwJ (f64w (absW x).toNat) <<< 4) + 12#32).toNat % T.length) 0

/-- The word of `2^-55`. -/
def riLo : ℕ := 0x3c80000000000000

/-- The words of the neighbours of `1` and the one below `2`. -/
def rtB1 : ℕ := 0x3fefffffffffffff
def rtA1 : ℕ := 0x3ff0000000000001
def rtB2 : ℕ := 0x3fffffffffffffff

/-- The ends of `erfc x` next to `1`, `0` and `2`, elsewhere `g`'s. -/
def erfcInTail (g : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - 1#64).toNat < riLo - 1 then
    if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then (f64w rtB1, f64w wOne64)
    else (f64w wOne64, f64w rtA1)
  else if (bits64 x - BitVec.ofNat 64 wZero).toNat < 0x7ff0000000000000 - wZero then (f64w 0, f64w 1)
  else if (bits64 x - BitVec.ofNat 64 rtM).toNat < 0xfff0000000000000 - rtM then (f64w rtB2, f64w wTwo)
  else g x

/-- The same on `[m, ax, ux, x]`. -/
def erfcInTailIR (g : Fn1DI) (slow : String) : Exp [.u64, .u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem
      "0 < |x| < 2^-55, finite x >= 27.25, finite x <= -95/16: the numbers next to 1, 0 or 2.") <|
  .ite (.ult (.isub (v# 1) (.word 1#64)) (.word (BitVec.ofNat 64 (riLo - 1))))
    (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.tcons (.f64 rtB1) (.tcons (.f64 wOne64) .tnil))
      (.tcons (.f64 wOne64) (.tcons (.f64 rtA1) .tnil))) <|
  .ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 wZero))) (.word (BitVec.ofNat 64 (0x7ff0000000000000 - wZero))))
    (.tcons (.f64 0) (.tcons (.f64 1) .tnil)) <|
  .ite (.ult (.isub (v# 2) (.word (BitVec.ofNat 64 rtM))) (.word (BitVec.ofNat 64 (0xfff0000000000000 - rtM))))
    (.tcons (.f64 rtB2) (.tcons (.f64 wTwo) .tnil)) (dirCallDI g slow (v# 3))

/-- A pair as the tuple of a program. -/
def tup2 (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

theorem erfcInTailIR_eval (g : Fn1DI) (slow : String) (x : Binary64) :
    (erfcInTailIR g slow).evalP rwPool (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      tup2 (erfcInTail g.run x) := by
  unfold erfcInTailIR erfcInTail
  have hs : (Exp.ult (.var (Var.succ (.succ .zero))) (.word 0x8000000000000000#64) :
      Exp [.u64, .u64, .u64, .f64] .bool).evalP rwPool
        (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) =
      decide (ExecFloat.Binary.toNatBits x < 0x8000000000000000) := by
    show decide ((bits64 x).toNat < _) = _
    rw [sp64_bits]; rfl
  rw [note_eval]
  simp only [apply_ite tup2]
  exact ite_eval rfl (ite_eval hs rfl rfl) (ite_eval rfl rfl (ite_eval rfl rfl rfl))

private theorem tiny55 {x : Binary64} (hx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < riLo) :
    |val x| < 1 / 2 ^ 55 := by
  refine ((word_cmp hx (c := riLo) (by unfold riLo; norm_num)).1 h).trans_eq ?_
  unfold wordAbs riLo; norm_num

private theorem ends_b1 : cellEndsE 0#64 (BitVec.ofNat 64 nBelow1) = (f64w rtB1, f64w wOne64) := by
  decide +kernel
private theorem ends_a1 : cellEndsE 0#64 (BitVec.ofNat 64 nAbove1) = (f64w wOne64, f64w rtA1) := by
  decide +kernel
private theorem ends_b2 : cellEndsE 0#64 (BitVec.ofNat 64 nBelow2) = (f64w rtB2, f64w wTwo) := by
  decide +kernel
private theorem ends_0 : cellEndsE 0#64 (BitVec.ofNat 64 0) = (f64w 0, f64w 1) := by decide +kernel

/-- The constant ends keep the promise. -/
theorem erfcInTail_spec {g : Binary64 → Binary64 × Binary64} (hS : ErfcSpec64In g) :
    ErfcSpec64In (erfcInTail g) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have cs : ∀ x, erfcInTail g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧
      EnclX (erfcInTail g x).1 (erfcInTail g x).2 (erfc (val x))) := by
    intro x
    have hw := sp64_absW x
    have hb := toNatBits_lt64 x
    unfold erfcInTail
    split_ifs with h1 hs h2 h3
    · rw [BitVec.toNat_sub, hw] at h1
      have h1' : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < riLo := by
        unfold riLo at *; norm_num at h1; omega
      have hx : Fin64 x := (fin_iff_word64 x).2 (by unfold riLo at h1'; omega)
      have h0 := (val_word_sign x hx).2.2.1 h1'.1
      have ht := tiny55 hx h1'.2
      have hp := lt_of_le_of_ne ((val_word_sign x hx).1 (by omega)) h0.symm
      rw [abs_of_pos hp] at ht
      obtain ⟨c1, c2⟩ := erfc_cell_pos hp ht
      refine .inr ⟨hx, h0, ?_⟩
      rw [← ends_b1]; exact cellE_encl (by unfold nBelow1; norm_num) c1 c2 (erfc_pos _)
    · rw [BitVec.toNat_sub, hw] at h1
      have h1' : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < riLo := by
        unfold riLo at *; norm_num at h1; omega
      have hx : Fin64 x := (fin_iff_word64 x).2 (by unfold riLo at h1'; omega)
      have h0 := (val_word_sign x hx).2.2.1 h1'.1
      have ht := tiny55 hx h1'.2
      have hn := lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
      rw [abs_of_neg hn] at ht
      obtain ⟨c1, c2⟩ := erfc_cell_neg hn (by linarith only [ht])
      refine .inr ⟨hx, h0, ?_⟩
      rw [← ends_a1]; exact cellE_encl (by unfold nAbove1; norm_num) c1 c2 (erfc_pos _)
    · have h2' := h2
      rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h2'
      have hx : Fin64 x := (fin_iff_word64 x).2 (by unfold wZero at h2'; omega)
      have hz := tail_zero hx (by unfold wZero at h2'; omega) (by unfold wZero at *; omega)
      obtain ⟨c1, c2⟩ := erfc_cell_zero hz
      refine .inr ⟨hx, fun e => by rw [e] at hz; norm_num at hz, ?_⟩
      rw [← ends_0]; exact cellE_encl (by norm_num) c1 c2 (erfc_pos _)
    · have h3' := h3
      rw [BitVec.toNat_sub, sp64_bits, BitVec.toNat_ofNat] at h3'
      have hx : Fin64 x := (fin_iff_word64 x).2 (by unfold rtM at h3'; omega)
      have hz := tail_two hx (by unfold rtM at h3'; omega) (by unfold rtM at h3'; unfold wBig64; omega)
      obtain ⟨c1, c2⟩ := erfc_cell_two hz
      refine .inr ⟨hx, fun e => by rw [e] at hz; norm_num at hz, ?_⟩
      rw [← ends_b2]; exact cellE_encl (by unfold nBelow2; norm_num) c1 c2 (erfc_pos _)
    · exact .inl rfl
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e
    · rw [e]; exact g1 x hx
    · exact e.2.2
  · exact (cs _).elim (·.trans g2) fun e => absurd e.1 (by decide +kernel)
  · exact (cs _).elim (·.trans g3) fun e => absurd e.1 (by decide +kernel)
  · rcases cs x with e | e
    · rw [e]; exact g4 x hx
    · exact absurd e.1 (nan_not_fin hx)
  · exact (cs x).elim (·.trans (g5 x hx h0)) fun e => absurd h0 e.2.1

/-- The Lean model. -/
def erfcRowInF (f : Bool) (T : List (BitVec 64)) (g : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    nbrSelS (rowNbr (erfcRowK f T x (f64w (absW x).toNat)) (rcC T x)) (g x)
  else erfcInTail g x

/-- The remark on the neighbour test. -/
def erfcNbrRem : String :=
  "\nw is a little less than half a unit of s. erfc(x) lies between the roundings of s \
          + (l - w) and s + (l + w): the ends if they are neighbours in one binade, else the \
          slow program."

/-- The program. -/
def erfcRowInFn (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, erfcHeadIR f rcLo rcP T
    -- [l, s, zs, z, r', …], then [wc, l, s, …], [w, wc, l, s, …], [lo, w, …], [hi, lo, w, …, x]
    (.note (.rem erfcNbrRem) <| .let_ "wc" (.table "" T (.iadd (v# 4) (.word 12#32))) <|
     .let_ "w" (rowNwIR (v# 2) .zero) <|
     .let_ "lo" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
     .let_ "hi" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
     nbrEndSIR (dirCallDI slow slowName (v# 15)))
    (erfcInTailIR slow slowName)⟩

theorem erfcRowInFn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String)
    (x : Binary64) : (erfcRowInFn f T slow slowName name).run x = erfcRowInF f T slow.run x := by
  have h := erfcHeadIR_eval f rcLo rcP T (x := x)
    (body := .note (.rem erfcNbrRem) <| .let_ "wc" (.table "" T (.iadd (v# 4) (.word 12#32))) <|
      .let_ "w" (rowNwIR (v# 2) .zero) <|
      .let_ "lo" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
      .let_ "hi" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
      nbrEndSIR (dirCallDI slow slowName (v# 15)))
    (out := erfcInTailIR slow slowName)
    (A := ((nbrSelS (rowNbr (erfcRowK f T x (f64w (absW x).toNat)) (rcC T x)) (slow.run x)).1,
      (nbrSelS (rowNbr (erfcRowK f T x (f64w (absW x).toNat)) (rcC T x)) (slow.run x)).2, ()))
    (B := tup2 (erfcInTail slow.run x)) ?_ (erfcInTailIR_eval slow slowName x)
  · refine (congrArg (fun r : Ty.denoteL [.f64, .f64] => ((r.1, r.2.1) : Binary64 × Binary64)) h).trans ?_
    unfold erfcRowInF
    split_ifs <;> rfl
  · rw [note_eval, let_eval, let_eval, let_eval, let_eval]
    exact nbrEndSIR_eval _ _ _ (z := slow.run x) rfl

/-- **`erfc_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem erfcRowInFn_spec (f : Bool) {T : List (BitVec 64)} (hT : ErfcRowOK T) {slow : Fn1DI}
    (hS : ErfcSpec64In slow.run) (slowName name : String) :
    ErfcSpec64In (erfcRowInFn f T slow slowName name).run := by
  rw [show (erfcRowInFn f T slow slowName name).run = erfcRowInF f T slow.run from
    funext (erfcRowInFn_run f T slow slowName name)]
  have g0 := hS.1
  obtain ⟨g1, g2, g3, g4, g5⟩ := erfcInTail_spec hS
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfcRowInF f T slow.run x = erfcInTail slow.run x :=
    fun x hx => ite_eq_right fun hr => hx ⟨(erfcRow_val f hT hr).1, (erfcRow_val f hT hr).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold erfcRowInF
    split_ifs with hr
    · exact nbrSelS_enclX (erfcRow_val f hT hr).2.2.nbr (g0 x hx)
    · exact g1 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g2
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
