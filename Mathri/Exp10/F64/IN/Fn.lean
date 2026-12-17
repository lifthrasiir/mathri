/-
The binary64 `exp10_in` as a MathriIR program, and its Lean model: the shell and the main path of
`mathri_exp2_in` (`Mathri.Exp2.F64.IN.Fn`) on `x·log2 10`, around the kernel of `mathri_exp10_cr`
(`Mathri.Exp10.F64.Fn`) and an accurate path, with the exact cases in front.

    ux = bits(x), ax = ux without its sign
    x not finite              → [+∞, +∞] for +∞, [+0, +0] for -∞, [NaN, NaN] for NaN
    x ≥ 0x1.34413509f79ffp8   → [MAX, +∞]      (the least binary64 above 1024·log10 2)
    x < -0x1.434e6420f4373p8  → [+0, 2^-1074]  (the greatest binary64 up to 1074·log10 2)
    |x| < 2^-56               → endsF(1, ux): 10^x - 1 has the sign of x
    1 ≤ x ≤ 22                → [10^x, 10^x] at the integers (`e10Ex64`, one test and one load of
                                `e10ExTab`), the accurate path
                                otherwise: one unsigned comparison on the hot path
    otherwise                 → endsF(c, e) from the main path of `exp2_in`, with its fast path
                                from `x·log2 10 ≥ -1021` up
-/
module

public import Mathri.Exp10.F64.Fn
public import Mathri.Exp2.F64.IN.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word after that of `0x1.434e6420f4373p8`, the greatest binary64 up to `1074·log10 2`,
negated: a negative finite `x` has `x·log2 10 ≥ -1074` iff its word is below it. -/
def wLoInT : BitVec 64 := 0xc07434e6420f4374#64
/-- The word after that of `0x1.335a042230263p8`, the greatest binary64 up to `1021·log10 2`,
negated: below it, `x·log2 10 ≥ -1021` (or `x` is nonnegative). -/
def wSubInT : BitVec 64 := 0xc07335a042230264#64
/-- The word of `1`. -/
def wEx1 : BitVec 64 := 0x3ff0000000000000#64
/-- The words from that of `1` to that of `22`, as an unsigned difference from `wEx1`. -/
def wExSpan : BitVec 64 := 0x46000000000001#64

/-- The exact cases: `n`, the word of `n` and that of `10^n`. -/
def e10Ex64 : List (ℕ × ℕ × ℕ) :=
  [(1, 0x3ff0000000000000, 0x4024000000000000), (2, 0x4000000000000000, 0x4059000000000000),
    (3, 0x4008000000000000, 0x408f400000000000), (4, 0x4010000000000000, 0x40c3880000000000),
    (5, 0x4014000000000000, 0x40f86a0000000000), (6, 0x4018000000000000, 0x412e848000000000),
    (7, 0x401c000000000000, 0x416312d000000000), (8, 0x4020000000000000, 0x4197d78400000000),
    (9, 0x4022000000000000, 0x41cdcd6500000000), (10, 0x4024000000000000, 0x4202a05f20000000),
    (11, 0x4026000000000000, 0x42374876e8000000), (12, 0x4028000000000000, 0x426d1a94a2000000),
    (13, 0x402a000000000000, 0x42a2309ce5400000), (14, 0x402c000000000000, 0x42d6bcc41e900000),
    (15, 0x402e000000000000, 0x430c6bf526340000), (16, 0x4030000000000000, 0x4341c37937e08000),
    (17, 0x4031000000000000, 0x4376345785d8a000), (18, 0x4032000000000000, 0x43abc16d674ec800),
    (19, 0x4033000000000000, 0x43e158e460913d00), (20, 0x4034000000000000, 0x4415af1d78b58c40),
    (21, 0x4035000000000000, 0x444b1ae4d6e2ef50), (22, 0x4036000000000000, 0x4480f0cf064dd592)]

/-! ## The Lean model -/

/-- The exact cases on the word `u`: `(10^n, 0)` at the word of `n`, `r` elsewhere. -/
def exactM : List (ℕ × ℕ × ℕ) → BitVec 64 → Binary64 × BitVec 64 → Binary64 × BitVec 64
  | [], _, r => r
  | (_, a, b) :: t, u, r => if u = BitVec.ofNat 64 a then (d64 b, 0#64) else exactM t u r

/-- The main path: the exact cases and the accurate path from `1` to `22`, `exp2_in`'s main path
elsewhere. -/
def e10InMain (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wEx1).toNat < wExSpan.toNat then
    exactM e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
      (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
  else e64InMainG wSubInT ker acc x

/-- The enclosure around a kernel and an accurate path. -/
def e10InF (ker : Ker64) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  e64InShellG wHiT64 wLoInT (e10InMain ker acc)

/-! ## The program -/

/-- The exact cases as a table on `j = (ux - wEx1) >>> 48`, the integer part and the top four
fraction bits of `x` from `1` up: at `j` the word of `10^n` if `wEx1 + j·2^48` is the word of an
integer `n` (`e10Ex64`), the sign bit (no exact case) elsewhere. -/
def e10ExTab : List (BitVec 64) :=
  (List.range 128).map fun j =>
    match e10Ex64.find? (fun p => p.2.1 = 0x3ff0000000000000 + j * 2 ^ 48) with
    | some p => BitVec.ofNat 64 p.2.2
    | none => 0x8000000000000000#64

/-- The entry of the word `u`. -/
def e10ExAt (u : BitVec 64) : BitVec 64 :=
  e10ExTab.getD ((((u - wEx1) >>> 48).setWidth 32).toNat % e10ExTab.length) 0

/-- `10^n` for the word of an entry `n`, `none` for any other word. -/
def exactL (u : BitVec 64) : Option ℕ :=
  (e10Ex64.find? fun p => decide (u = BitVec.ofNat 64 p.2.1)).map (·.2.2)

/-- The table's test: the bits of `u` below the top four fraction bits are zero, and the entry has
no sign bit. -/
def exactSel (u : BitVec 64) : Option ℕ :=
  if (u <<< 16 ||| e10ExAt u >>> 63) = 0#64 then some (e10ExAt u).toNat else none

private theorem exactM_find (l : List (ℕ × ℕ × ℕ)) (u : BitVec 64) (r : Binary64 × BitVec 64) :
    exactM l u r = match (l.find? fun p => decide (u = BitVec.ofNat 64 p.2.1)).map (·.2.2) with
      | some b => (d64 b, 0#64)
      | none => r := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨n, a, b⟩ := p
    by_cases h : u = BitVec.ofNat 64 a
    · simp only [exactM, h, ite_true, List.find?_cons, decide_true, Option.map_some]
    · simp only [exactM, h, ite_false, List.find?_cons, decide_false]
      exact ih

private theorem exactSel_grid : ∀ j : Fin 71,
    exactSel (BitVec.ofNat 64 (0x3ff0000000000000 + j.val * 2 ^ 48)) =
      exactL (BitVec.ofNat 64 (0x3ff0000000000000 + j.val * 2 ^ 48)) := by
  decide +kernel

private theorem ex_low : ∀ p ∈ e10Ex64, p.2.1 % 2 ^ 48 = 0 ∧ p.2.1 < 2 ^ 64 := by decide

/-- On the range of the exact cases, the word is on the grid `wEx1 + j·2^48` iff its low 48 bits
are zero. -/
private theorem grid_of {u : Nat} (hu : u < 2 ^ 64)
    (hR : (2 ^ 64 - 0x3ff0000000000000 + u) % 2 ^ 64 < 0x46000000000001) (h0 : u % 2 ^ 48 = 0) :
    ∃ j < 71, u = 0x3ff0000000000000 + j * 2 ^ 48 := by
  refine ⟨(u - 0x3ff0000000000000) / 2 ^ 48, ?_, ?_⟩ <;> omega

private theorem shl16_eq_zero (u : BitVec 64) : u <<< 16 = 0#64 ↔ u.toNat % 2 ^ 48 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_zero]
  have := u.isLt
  omega

/-- **The table's test picks the exact cases**, on the range from `1` to `22`. -/
private theorem exactSel_eq (u : BitVec 64) (hR : (u - wEx1).toNat < wExSpan.toNat) :
    exactSel u = exactL u := by
  have hu := u.isLt
  rw [BitVec.toNat_sub, show wEx1.toNat = 0x3ff0000000000000 from rfl,
    show wExSpan.toNat = 0x46000000000001 from rfl] at hR
  by_cases h0 : u.toNat % 2 ^ 48 = 0
  · obtain ⟨j, hj, he⟩ := grid_of hu (by simpa [Nat.add_comm] using hR) h0
    have : u = BitVec.ofNat 64 (0x3ff0000000000000 + j * 2 ^ 48) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    subst this
    exact exactSel_grid ⟨j, hj⟩
  · have hs : ¬ (u <<< 16 ||| e10ExAt u >>> 63) = 0#64 := by
      intro h
      exact h0 ((shl16_eq_zero u).1 (BitVec.or_eq_zero_iff.1 h).1)
    have hn : exactL u = none := by
      rw [exactL, Option.map_eq_none_iff, List.find?_eq_none]
      intro p hp hpu
      obtain ⟨hl, hlt⟩ := ex_low p hp
      apply h0
      rw [of_decide_eq_true hpu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact hl
    simp only [exactSel, hs, hn, ite_false]

/-- The exact cases, on the word `ux` of the context `[x, ax, ux, x]`, before `r`: one test and
one load of the table `e10ExTab`. -/
def exactIR (r : Exp MainCtx (.tup [.f64, .u64])) : Exp MainCtx (.tup [.f64, .u64]) :=
  .ite (.eq (.or (.shl (v# 2) 16)
      (.shr (.table e10ExTab (.trunc (.shr (.isub (v# 2) (.word wEx1)) 48))) 63)) (.word 0#64))
    (.tcons (.ofBits64 (.table e10ExTab (.trunc (.shr (.isub (v# 2) (.word wEx1)) 48))))
      (.tcons (.word 0#64) .tnil))
    r

private theorem exactIR_eval (r : Exp MainCtx (.tup [.f64, .u64]))
    (rF : Binary64 × BitVec 64) (x : Binary64) (ax : BitVec 64)
    (hR : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wEx1).toNat < wExSpan.toNat)
    (hr : r.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      (rF.1, rF.2, ())) :
    (exactIR r).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((exactM e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) rF).1,
        (exactM e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) rF).2, ()) := by
  have hs := exactSel_eq _ hR
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = u at hs hr ⊢
  simp only [exactIR, Exp.evalP, Env.get]
  rw [exactM_find, ← exactL, ← hs]
  unfold exactSel e10ExAt
  by_cases h : (u <<< 16 ||| e10ExTab.getD ((BitVec.setWidth 32 ((u - wEx1) >>> 48)).toNat %
    e10ExTab.length) 0 >>> 63) = 0#64
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]
    exact hr

/-- The split of an accurate result, as `Mathri.Exp2.accSplitIR`. -/
private theorem accSplitIR_eval' {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (accSplitIR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((accSplit (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (accSplit (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := by
  simp only [accSplitIR, accSplit, absF, Exp.evalP, Env.get]

/-- The main path, in the context `[x, ax, ux, x]`. -/
def e10InMainIR (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp MainCtx (.tup [.f64, .u64]) :=
  .ite (.ult (.isub (v# 2) (.word wEx1)) (.word wExSpan))
    (exactIR (accSplitIR (.let_ (v# 2) (acc _))))
    (e64InMainIRG wSubInT kerIR acc)

private theorem e10InMainIR_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF)
    (x : Binary64) (ax : BitVec 64) :
    (e10InMainIR kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((e10InMain ker accF x).1, (e10InMain ker accF x).2, ()) := by
  simp only [e10InMainIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold e10InMain
  split
  · next hR =>
    refine exactIR_eval _ _ x ax hR ?_
    rw [accSplitIR_eval']
    simp only [Exp.evalP, Env.get]
    rw [hacc]
  · exact e64InMainIRG_eval wSubInT hk hacc x ax

/-- The function of a kernel program and an accurate path program. -/
def e10InFn (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, e64InShellIRG wHiT64 wLoInT (e10InMainIR kerIR acc)⟩

theorem e10InFn_run {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF)
    (name : String) (x : Binary64) :
    (e10InFn kerIR acc name).run x = e10InF ker accF x := by
  rw [Fn1DI.run, show (e10InFn kerIR acc name).body = e64InShellIRG wHiT64 wLoInT
    (e10InMainIR kerIR acc) from rfl,
    e64InShellIRG_eval wHiT64 wLoInT (fun x ax => e10InMainIR_eval hk hacc x ax) x]
  rfl

end Mathri.Exp10
