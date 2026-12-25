/-
The correctly rounded binary64 `tan` without FMA: the program of `Mathri.Tan.tanCRFn` with a fast
path that has no FMA. It reduces by Payne–Hanek without FMA (`nfPH_spec`, from `2^-26` up; below,
the fast path fails), evaluates the pair kernel at `k` and `k + 64` without FMA (`c64FKPN true`,
within `51·2^-69` relative: `nfFKP_ok`), forms the quotient with the residues by Dekker's product
(`tanQN true`, still within `2^-61·|tan x|`: `tq_specN`), and keeps Ziv's test at `2^-60`.
Below 64 it reduces by Cody–Waite without FMA instead (`nfTanFastC`, `nfCW_oks`).
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.CR.Fn
public import Mathri.Sin.F64.CR.NoFma.Pair
public import Mathri.Sin.F64.CR.NoFma.PairIR
public import Mathri.Sin.F64.NoFma.FnIR
public import Mathri.Sin.F64.NoFma.FnCW
import Mathri.Sin.F64.NoFma.PHR
import Mathri.Tan.F64.CR.Acc
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient of a pair kernel at `i` and `i + 64` without FMA, before its test. -/
def nfTanPairZ (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 × Binary64 :=
  tanQN true (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2

/-- The quotient kernel without FMA, with Ziv's test (`wE112 = 7·2^-65 = 112·2^-69`). -/
def nfTanKerZ (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  tanZivG wE112 (nfTanPairZ kp i rh rl).1 (nfTanPairZ kp i rh rl).2

/-- **A `tan` kernel's promise without FMA**: on the reduction `nfPH_spec` gives, a non-finite
value (the test failed) or a value `R`-related to `tan x`. -/
def TanNfKerG (R : Binary64 → ℝ → Prop) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ R (ker i rh rl) (Real.tan x)

/-- **A correctly rounded `tan` kernel's promise without FMA**: as `TanKerCROK`, on the reduction
`nfPH_spec` gives. -/
def TanNfKerCROK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  TanNfKerG (fun y t => Fin64 y ∧ val y = Model.roundAt fmt t) ker

set_option maxRecDepth 10000 in
/-- **The quotient of the pair kernel without FMA is within `103·2^-69·|tan x|`** with
`|ql| ≤ 2^-48·|tan x|`. -/
theorem nfTanPairZ_spec {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64NfKerPOK kp) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (nfTanPairZ kp i rh rl).1 ∧ Fin64 (nfTanPairZ kp i rh rl).2 ∧
      |val (nfTanPairZ kp i rh rl).1 + val (nfTanPairZ kp i rh rl).2 - Real.tan x| ≤
        103 / 2 ^ 69 * |Real.tan x| ∧
      |val (nfTanPairZ kp i rh rl).2| ≤ 1 / 2 ^ 48 * |Real.tan x| := by
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  have hq := tq_specN true fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x)
    es ls ec lc
  rwa [← Real.tan_eq_sin_div_cos] at hq

set_option maxRecDepth 10000 in
/-- **The kernel without FMA with its test (`wE112`) is correctly rounded or not finite.** -/
theorem nfTanKerZ_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64NfKerPOK kp) : TanNfKerCROK (nfTanKerZ kp) := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := nfTanPairZ_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fE, vE⟩ := wE112_val
  exact tanZivG_ok (e := 7 / 2 ^ 65) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hrel hlr hS hC

/-! ## The fast path -/

/-- The fast path without FMA: NaN below `2^-26` (the accurate path takes over), else Payne–Hanek
without FMA on `|x|` and the kernel. -/
def nfTanFastG (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e50000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
    ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
  else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2

set_option maxRecDepth 10000 in
/-- **The fast path without FMA keeps its kernel's promise**, for a promise that negation keeps. -/
theorem nfTanFastG_ok {R : Binary64 → ℝ → Prop}
    (hR : ∀ {y : Binary64} {t : ℝ}, Fin64 y → R y t → R (-y) (-t))
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : TanNfKerG R ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    ¬ Fin64 (nfTanFastG ker x) ∨ R (nfTanFastG ker x) (Real.tan (val x)) := by
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hS := sin_lower27 hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold nfTanFastG
  rw [F64.word64_abs_toNat, c2, hux, c4]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
  · simp only [ht, ↓reduceIte]
    left; unfold Fin64; decide
  simp only [ht, ↓reduceIte]
  obtain ⟨hlo26, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) (by omega)
  rw [e26] at hlo26
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo26
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hS
    · rw [Real.sin_neg, abs_neg]; exact hS
  have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
  have hres := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.tan_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    by_cases hf : Fin64 (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2)
    · rcases hres with h | h
      · exact absurd hf h
      · right
        have := hR hf h
        rwa [neg_neg] at this
    · left; rwa [hfn]

/-- **The fast path without FMA is correctly rounded or not finite.** -/
theorem nfTanFast_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : TanNfKerCROK ker) :
    TanFastOK (nfTanFastG ker) :=
  fun hx hlo => nfTanFastG_ok (R := fun y t => Fin64 y ∧ val y = Model.roundAt fmt t)
    (fun hf h => ⟨neg_fin hf, by rw [val_neg hf, h.2, Model.roundAt_neg_nearest]⟩) hk hx hlo

/-- The fast path with Cody–Waite without FMA below 64. -/
def nfTanFastC (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e50000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4050000000000000#64).toNat then
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfCWF x).1)).setWidth 32) (nfCWF x).2.1
      (nfCWF x).2.2
  else nfTanFastG ker x

set_option maxRecDepth 10000 in
/-- **The fast path with Cody–Waite is correctly rounded or not finite.** -/
theorem nfTanFastC_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : TanNfKerCROK ker) :
    TanFastOK (nfTanFastC ker) := by
  intro x hx hlo
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  unfold nfTanFastC
  rw [F64.word64_abs_toNat, c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
  · simp only [ht, ↓reduceIte]
    left; unfold Fin64; decide
  simp only [ht, ↓reduceIte]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · -- Cody–Waite
    have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
    rw [c3]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 by norm_num] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfCW_oks hx hlo hhi
    simp only [hc, ↓reduceIte]
    exact hk (cw_idx hidx) frh frl hh hl hrh0 (x := val x) hr hred (sin_lower27 hx hlo)
      (d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  · have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
    rw [c3]
    simp only [hc, ↓reduceIte]
    exact nfTanFast_ok hk hx hlo

/-! ## The program -/

/-- The table-dependent half of `c64FKSN true` in a context with
`[cl, ch, sl, sh, rr, st, pcs, n, ze, z, rl, rh, …]` on top. -/
def nfTabPartIR {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
      (.tup [.f64, .f64]) :=
  .note (.rem
      "\nsin(a + r) as double-double: table row (sh, sl, ch, cl) and terms in r.") <|
  .let_ "p" (.mul64 (v# 1) (v# 11))
  (.let_ "pe" (dkPCall (v# 2) (v# 12) (v# 0))
  (.let_ "s0" (.add64 (v# 5) (v# 1))
  (.let_ "se" (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))
  (.let_ "hs" (.mul64 (.f64 wNH) (v# 7))
  (.let_ "w" (.mul64 (v# 0) (v# 14))
  (.let_ "we" (dkPCall (v# 1) (v# 15) (v# 0))
  (.let_ "v" (.mul64 (v# 8) (v# 14))
  (.let_ "ve" (dkPCall (v# 9) (v# 15) (v# 0))
  (.note (.rem
       "Leading terms sh + ch*rh - sh*z/2 + ch*n summed with their errors (Fast2Sum).") <|
   .let_ "h1" (.add64 (v# 6) (v# 3))
  (.let_ "l1" (.add64 (.sub64 (v# 7) (v# 0)) (v# 4))
  (.let_ "h2" (.add64 (v# 1) (v# 3))
  (.let_ "l2" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  (.note (.rem "Tail: the higher cos and sin terms and the product errors.") <|
   .let_ "tc" (.add64 (.mul64 (v# 16) (v# 19)) (.add64 (.mul64 (v# 8) (v# 21))
      (.add64 (.mul64 (.neg64 (v# 16)) (v# 17)) (.add64 (.mul64 (.mul64 (.f64 wNH) (v# 15)) (v# 22)) (v# 6)))))
  (.let_ "ts" (.add64 (.mul64 (v# 15) (v# 19)) (.add64 (.mul64 (v# 14) (v# 21)) (v# 5)))
  (.let_ "t0" (.add64 (.add64 (.add64 (v# 17) (v# 11)) (.add64 (.mul64 (v# 15) (v# 26)) (v# 13)))
      (.mul64 (v# 16) (v# 25)))
    (.tcons (v# 4) (.tcons (.add64 (.add64 (v# 5) (v# 3))
      (.add64 (v# 0) (.add64 (v# 2) (v# 1)))) .tnil)))))))))))))))))

/-- The shared `(sin, cos)` pair and one-division quotient `(q, ql)` without FMA
(`nfTanPairZ (c64FKPN true ws)`), in the context `[rl, rh, i, …]`. -/
def nfTanPairIR (ws : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem
      "sin, cos of a + r (a = i*pi/128) without FMA (Dekker products), then q + ql.") <|
  .let_ "z" (.mul64 (v# 1) (v# 1))
  (.let_ "ze" (dkPCall (v# 2) (v# 2) (v# 0))
  (.let_ "m" (.mul64 (v# 3) (v# 1))
  (.let_ "me" (dkPCall (v# 4) (v# 2) (v# 0))
  (.let_ "n" (.mul64 (v# 1) (.f64 wS1))
  (.let_ "ne" (dkPCall (v# 2) (.f64 wS1) (v# 0))
  (.let_ "pcs" (.mul64 (.mul64 (v# 5) (v# 5))
      (.add64 (.mul64 (v# 5) (.add64 (.mul64 (v# 5) (.f64 wC4)) (.f64 wC3))) (.f64 wC2)))
  (.let_ "st" (.add64 (.add64
      (.mul64 (v# 4) (.mul64 (v# 6) (.add64 (.mul64 (v# 6) (.add64 (.mul64 (v# 6) (.f64 wS4)) (.f64 wS3))) (.f64 wS2))))
      (.add64 (.mul64 (.add64 (v# 3) (.mul64 (v# 8) (v# 5))) (.f64 wS1)) (.add64 (.mul64 (v# 4) (.f64 wS1l)) (v# 1))))
      (.mul64 (.mul64 (.f64 wNH) (v# 6)) (v# 7)))
  (.let_ "rr" (.mul64 (v# 9) (v# 8))
  (.note (.rem "\nsin(a + r): the table row of i.") <|
   .let_ "idx" (.shl (v# 11) 2)
  (.unpack (names := ["sh", "sl"])
    (.let_ "rh" (v# 11) (.let_ "rl" (v# 11) (.let_ "z" (v# 11) (.let_ "ze" (v# 11) (.let_ "n" (v# 9)
    (.let_ "pcs" (v# 8) (.let_ "st" (v# 8) (.let_ "rr" (v# 8)
      (.let_ "sh" (.ofBits64 (.table "" ws (v# 8)))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 9) (.word (1#32)))))
      (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 10) (.word (2#32)))))
      (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (3#32)))))
        nfTabPartIR))))))))))))
  (.note (.rem
       "\ncos(a + r): entry i + 64, read from row i as (ch, cl, -sh, -sl).") <|
   .let_ "idx2" (.shl (.iadd (v# 14) (.word 64#32)) 2)
  (.unpack (names := ["ch", "cl"])
    (.let_ "rh" (v# 14) (.let_ "rl" (v# 14) (.let_ "z" (v# 14) (.let_ "ze" (v# 14) (.let_ "n" (v# 12)
    (.let_ "pcs" (v# 11) (.let_ "st" (v# 11) (.let_ "rr" (v# 11)
      (.let_ "sh" (.ofBits64 (.table "" ws (.iadd (v# 11) (.word (2#32)))))
      (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 12) (.word (3#32)))))
      (.let_ "ch" (.ofBits64 (.xor (.table "" ws (v# 13)) (.word 0x8000000000000000#64)))
      (.let_ "cl" (.ofBits64
        (.xor (.table "" ws (.iadd (v# 14) (.word (1#32)))) (.word 0x8000000000000000#64)))
        nfTabPartIR))))))))))))
  (.note (.rem
       "\nFast2Sum both, divide once: q = shp*inv, then correct by the remainder.") <|
   .let_ "shp" (.add64 (v# 4) (v# 3))
  (.let_ "slp" (.add64 (.sub64 (v# 5) (v# 0)) (v# 4))
  (.let_ "chp" (.add64 (v# 3) (v# 2))
  (.let_ "clp" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
  (.let_ "inv" (.div64 (.f64 wTanOne) (v# 1))
  (.let_ "q" (.mul64 (v# 4) (v# 0))
  (.let_ "t" (resNIR true (v# 0) (v# 3) (v# 5))
  (.let_ "t2" (fnmaNIR true (v# 1) (v# 3) (.add64 (v# 0) (v# 5)))
    (.tcons (v# 2) (.tcons (.mul64 (v# 0) (v# 3)) .tnil))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem nfTanPairIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) {Γ : List Ty}
    (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ) :
    (nfTanPairIR ws (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons rl (.cons rh (.cons i ρ))) =
        ((nfTanPairZ (c64FKPN true ws) i rh rl).1, (nfTanPairZ (c64FKPN true ws) i rh rl).2, ()) := by
  obtain ⟨h0, h1, h2, h3⟩ := tabRot_get hw i
  simp only [nfTanPairIR, nfTabPartIR, Exp.evalP, resNIR, fnmaNIR, ↓reduceIte, Env.pushT,
    List.reverseAux, Env.get, dkPCall_eval, nfTanPairZ, tanQN, resN, fnmaN, c64FKPN, c64FKSN,
    fmsN, fmaN, h0, h1, h2, h3]

/-- The kernel without FMA with its test as a program, in the context `[rl, rh, i, …]`: shared
`(sin, cos)` pair and one-division quotient without FMA, then Ziv's test (`wE112`). -/
def nfTanKerZIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .unpack (names := ["q", "ql"]) (nfTanPairIR ws)
    (.call (ps := [.f64, .f64]) "tan_cr_nf_ziv" .hot (tanZivGIR wE112)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) (params := ["q", "ql"]))

set_option maxRecDepth 100000 in
theorem nfTanKerZIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    D1KerIR (nfTanKerZIR ws) (nfTanKerZ (c64FKPN true ws)) := by
  intro Γ i rh rl ρ
  simp only [nfTanKerZIR, Exp.evalP, nfTanPairIR_eval hw, Env.pushT, List.reverseAux]
  refine (tanZivGIR_eval' wE112 _).trans ?_
  simp only [Env.get, nfTanKerZ]

/-- The fast path program without FMA, on `[ax, ux, x]`. -/
def nfTanFastIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem
      "Below 2^-26: NaN, the accurate path takes over. Else Payne-Hanek.") <|
  .ite (.ult (v# 0) (.word (0x3e50000000000000#64))) (.ofBits64 (.word (0x7ff8000000000000#64)))
    (nfPHIR kerIR)

theorem nfTanFastIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    TanFastIR (nfTanFastIR kerIR) (nfTanFastG ker) := by
  intro x
  unfold nfTanFastIR nfTanFastG
  simp only [Exp.evalP, Env.get, nfPHIR_eval hk, decide_eq_true_eq]

/-- The fast path with Cody–Waite as a program on `[ax, ux, x]`. -/
def nfTanFastCIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem
      "Below 2^-26 NaN (accurate path), below 64 Cody-Waite, else Payne-Hanek; all without FMA.") <|
  .ite (.ult (v# 0) (.word (0x3e50000000000000#64))) (.ofBits64 (.word (0x7ff8000000000000#64)))
    (.ite (.ult (v# 0) (.word (0x4050000000000000#64))) (nfCWIR kerIR) (nfTanFastIR kerIR))

theorem nfTanFastCIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    TanFastIR (nfTanFastCIR kerIR) (nfTanFastC ker) := by
  intro x
  have h := nfTanFastIR_eval hk x
  unfold nfTanFastCIR nfTanFastC
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [nfCWIR_eval hk, h]

set_option compiler.extract_closed false in
/-- The function without FMA, on the faithful family's table. -/
def nfTanCRFn (name : String) : Fn1D :=
  tanCRFnG name (nfTanFastCIR (kerCall "tan_cr_nf_kernel" (nfTanKerZIR Mathri.Sin.F64.TableData.T.ws)))
    (accCallT _)

/-- **The correctly rounded binary64 `tan` without FMA** (axiom `Mathri.TMD.tan_tmd`). -/
theorem nfTanCRFn_spec (name : String) : TanSpec64CR (nfTanCRFn name).run :=
  tanCRFnG_spec (nfTanFastCIR_eval (kerCall_eval _ (nfTanKerZIR_eval T_rot)))
    (nfTanFastC_ok (nfTanKerZ_ok (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)))
    (fun ρ _ hw hx hlo => accCallT_eval _ ρ hw hx hlo) name

end Mathri.Tan
