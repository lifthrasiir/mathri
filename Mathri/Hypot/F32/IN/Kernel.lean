/-
The binary64 kernel of `hypotf_in`: from `X = |x|` and `Y = |y|` (binary32 values, exact in
binary64), the enclosure `[lo, hi]` of `h = √(X² + Y²)` (in every rounding mode,
`Mathri.Hypot.F32.IN.AnyKer`).

    P = X·X, Q = Y·Y                 exact: 24-bit factors
    s = P + Q, r = √s                r within 1.5·2^-53·h of h (`Mathri.Hypot.F32.Err`)
    c = RN32(r), w = bits(c)
    c = +∞                           → [w - 1, c] = [largest finite, +∞]
    otherwise, the sign of X² + Y² - c², exactly (as the slow path of `mathri_hypotf_cr` reads
    that of X² + Y² - m², `Mathri.Hypot.F32.CR.Kernel`):
      zero                           → [c, c]
      positive (h > c)               → [c, w + 1]
      negative (h < c)               → [w - 1, c]

`r` is near enough to `h` that no binary32 lies strictly between `h` and `c`
(`Mathri.F32.rn_above`, `rn_below`), so the word plus or minus one is the other end. The kernel uses
no FMA and does not branch on rare cases: every input takes the exact test, and the ends are
the word of `c` plus a step computed from its sign, without a branch.
-/
module

public import Mathri.Hypot.F32.CR.Kernel
import Mathri.F32.Cmp
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- The ends around `c`, of word `wc`, from the word `we` of `RN(X² + Y² - c²)`. -/
def ikEnds (c : Binary32) (wc : BitVec 32) (we : BitVec 64) : Binary32 × Binary32 × Unit :=
  if (we &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then (c, c, ())
  else if we.toNat < (0x8000000000000000#64).toNat then
    (c, ExecFloat.Binary.ofNatBits (wc + 1#32).toNat, ())
  else (ExecFloat.Binary.ofNatBits (wc - 1#32).toNat, c, ())

/-- The kernel. -/
def ikF (X Y : Binary64) : Binary32 × Binary32 × Unit :=
  let P := X * X
  let Q := Y * Y
  let s := P + Q
  let c := rndF (ExecFloat.Binary.sqrt s)
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  if wc.toNat < (0x7f800000#32).toNat then
    let m := extF c
    let d := m * m - s
    let cc := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits P)).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Q)).toNat)
    let sl := (if cc = true then P else Q) - (s - (if cc = true then Q else P))
    ikEnds c wc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sl - d)))
  else (ExecFloat.Binary.ofNatBits (wc - 1#32).toNat, c, ())

/-! ## The program -/

/-- The kernel, of the parameters `[X, Y]`. -/
def ikIR : Exp [.f64, .f64] (.tup [.f32, .f32]) :=
  -- [Y, X]; P: [P, Y, X]
  .note (.rem "Enclosure [lo, hi] of h = sqrt(X^2 + Y^2): c = sqrt(RN(P + Q)) rounded to") <|
  .note (.rem "float; no float lies strictly between h and c.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  -- Q: [Q, P, Y, X]
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  -- s: [s, Q, P, Y, X]
  (.let_ "s" (.add64 (v# 1) (v# 0))
  -- c: [c, s, Q, P, Y, X]
  (.let_ "c" (.rnd (.sqrt64 (v# 0)))
  -- wc: [wc, c, s, Q, P, Y, X]
  (.let_ "wc" (.bits (v# 0))
    (.note (.rem "c = +inf: [largest float, +inf].") <|
     .ite (.ult (v# 0) (.word 0x7f800000#32))
      -- d: [d, wc, c, s, Q, P, Y, X]
      (.note (.rem "Sign of X^2 + Y^2 - c^2 = sl - d, exact: sl = X^2 + Y^2 - s (Fast2Sum),") <|
       .note (.rem "d = c^2 - s.") <|
       .let_ "d" (.sub64 (.mul64 (.ext (v# 1)) (.ext (v# 1))) (v# 2))
      -- cc: [cc, d, wc, c, s, Q, P, Y, X]
      (.let_ "cc" (.ult (.bits64 (v# 5)) (.bits64 (v# 4)))
      -- sl: [sl, cc, d, wc, c, s, Q, P, Y, X]
      (.let_ "sl" (.sub64 (.ite (v# 0) (v# 6) (v# 5)) (.sub64 (v# 4) (.ite (v# 0) (v# 5) (v# 6))))
      -- we: [we, sl, cc, d, wc, c, s, Q, P, Y, X]
      (.let_ "we" (.bits64 (.sub64 (v# 0) (v# 2)))
      -- no branch on the sign of e, which is as random as the inputs (`ikEnds_arith`)
      -- nz (e ≠ ±0): [nz, we, sl, cc, d, wc, c, s, Q, P, Y, X]
      (.let_ "nz" (.shr (.iadd (.and (v# 0) (.word 0x7fffffffffffffff#64))
          (.word 0x7fffffffffffffff#64)) 63)
      -- dn (e < -0): [dn, nz, we, sl, cc, d, wc, c, s, Q, P, Y, X]
      (.let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 1) 63)) 1)
        (.tcons (.ofBits (.isub (v# 6) (.trunc (v# 0))))
          (.tcons (.ofBits (.iadd (v# 6) (.trunc (.isub (v# 1) (v# 0))))) .tnil))))))))
      (.tcons (.ofBits (.isub (v# 0) (.word 1#32))) (.tcons (v# 1) .tnil)))))))

/-- The kernel as a call, on two binary64 expressions. -/
def ikCall {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f64, .f64]) (params := ["X", "Y"]) "hypotf_in_ker" .hot ikIR
    (.tcons X (.tcons Y .tnil))

/-- The steps of the ends from `e`'s word `we` and `a = we &&& M` (`we` modulo `2^63`):
`nz = 1` for a nonzero `e` (`a + M` carries into the sign bit), `sg` its sign bit,
`dn = (nz + sg) >>> 1` is 1 for a negative `e` (lower by one), `nz - dn` 1 for a positive one
(higher by one). -/
private theorem ends_bits (we a : BitVec 64) (ha : a.toNat = we.toNat % 2 ^ 63) :
    let nz := (a + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (we >>> 63)) >>> 1
    (a = 0 → dn.setWidth 32 = 0 ∧ (nz - dn).setWidth 32 = 0) ∧
    (a ≠ 0 → we < 0x8000000000000000#64 →
      dn.setWidth 32 = 0 ∧ (nz - dn).setWidth 32 = 1) ∧
    (a ≠ 0 → ¬ we < 0x8000000000000000#64 →
      dn.setWidth 32 = 1 ∧ (nz - dn).setWidth 32 = 0) := by
  intro nz dn
  refine ⟨fun h => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩⟩ <;>
    simp only [nz, dn] at * <;> bv_omega

private theorem and_mask (we : BitVec 64) :
    (we &&& 0x7fffffffffffffff#64).toNat = we.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- `ikEnds` as the program computes it: each end is the word of `c` plus a step, no branch. -/
private theorem ikEnds_arith (c : Binary32) (we : BitVec 64) :
    ikEnds c (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) we =
      let nz := ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
      let dn := (nz + (we >>> 63)) >>> 1
      (ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - dn.setWidth 32).toNat,
        ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (nz - dn).setWidth 32).toNat, ()) := by
  obtain ⟨h0, hp, hn⟩ := ends_bits we _ (and_mask we)
  have hc : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat : Binary32) = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F32.bits32_lt c), ExecFloat.Binary.ofNatBits_toNatBits]
  unfold ikEnds
  dsimp only
  split_ifs with h1 h2
  · have h1' : we &&& 0x7fffffffffffffff#64 = 0 := by
      bv_omega
    obtain ⟨a, b⟩ := h0 h1'
    rw [a, b, sub_zero, add_zero, hc]
  · have h1' : we &&& 0x7fffffffffffffff#64 ≠ 0 := by
      intro h; apply h1; rw [h]; decide
    obtain ⟨a, b⟩ := hp h1' (BitVec.lt_def.2 h2)
    rw [a, b, sub_zero, hc]; rfl
  · have h1' : we &&& 0x7fffffffffffffff#64 ≠ 0 := by
      intro h; apply h1; rw [h]; decide
    obtain ⟨a, b⟩ := hn h1' (fun h => h2 (BitVec.lt_def.1 h))
    rw [a, b, add_zero, hc]; rfl

private theorem ikIR_eval (X Y : Binary64) :
    ikIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X .nil)) = ikF X Y := by
  simp only [ikIR, ikF, ikEnds_arith, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem ikCall_eval {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (ikCall X Y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ikF (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [ikCall, Exp.evalP, Env.pushT]
  exact ikIR_eval _ _

end Mathri.Hypot.F32
