/-
The two-stage shell of the correctly rounded binary64 `sin` and `cos`: on `lo ≤ |x| < 2^30` the short
reduction (`qkRed`), the kernel with a plain binary64 tail (`qkKer`) at the row `K + off`, and
`y = h + l`, returned when

* the ends `RN(h + RN(l ∓ 1.5·2^-62·h))` agree (`qk_test`: then `y = RN(f(x))`), and
* `|x|` is below about `2^37·|y|` (`qk_gate`: the short reduction is precise enough);

every other input takes the second stage `slow`, a whole program of its own, by a cold call. The
test is not on the path of the result: it only feeds two predicted branches.
-/
module

public import Mathri.Sin.F64.CR.QuickRed
public import Mathri.Sin.F64.FnIR
import Mathri.Sin.F64.Table
import Mathri.F64.Word
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The kernel on the table -/

/-- The kernel at the table's row `i mod 256`: `(h, l)`. -/
def qkKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl r : Binary64) : Binary64 × Binary64 :=
  qkSide (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh
    (qkPoly r rl).1 (qkPoly r rl).2

/-- **The rows of the table**, as `qkSide_spec` asks. -/
theorem qk_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) :
    ∃ sh sl ch cl : Binary64,
      (ExecFloat.Binary.ofNatBits (T.ws.getD ((i <<< 2).toNat % T.ws.length) 0).toNat = sh ∧
        ExecFloat.Binary.ofNatBits (T.ws.getD (((i <<< 2) + 1#32).toNat % T.ws.length) 0).toNat = sl ∧
        ExecFloat.Binary.ofNatBits (T.ws.getD (((i <<< 2) + 2#32).toNat % T.ws.length) 0).toNat = ch ∧
        ExecFloat.Binary.ofNatBits (T.ws.getD (((i <<< 2) + 3#32).toNat % T.ws.length) 0).toNat = cl) ∧
      (Fin64 sh ∧ Fin64 sl ∧ Fin64 ch ∧ Fin64 cl) ∧
      SinOK (val sh) (val sl) (Real.sin (K * Real.pi / 128)) ∧
      CosOK (val ch) (val cl) (Real.cos (K * Real.pi / 128)) ∧
      |val sh + val sl - Real.sin (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      |val ch + val cl - Real.cos (K * Real.pi / 128)| ≤ 1 / 2 ^ 100 := by
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hf, hS, hC⟩ := d1Tab_spec hok hj
  obtain ⟨tS, tC⟩ := D1Tab.entriesCR hok hcr hj
  obtain ⟨-, v0⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 0) (by omega)
  obtain ⟨-, v1⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 1) (by omega)
  obtain ⟨-, v2⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 2) (by omega)
  obtain ⟨-, v3⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 3) (by omega)
  simp only [add_zero] at v0
  rw [← v0, ← v1] at tS
  rw [← v2, ← v3] at tC
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS tS; rw [← hcK] at hC tC
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  simp only [add_zero] at hf hS
  refine ⟨_, _, _, _, ⟨?_, ?_, ?_, ?_⟩, hf, hS, hC, tS, tC⟩
  · rw [hlen, e0]
  · rw [hlen, e1]
  · rw [hlen, e2]
  · rw [hlen, e3]

/-- **The kernel at a row**: the error `qkSide_spec` gives, with `S = sin(Kπ/128)`. -/
theorem qkKer_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    {rh rl r : Binary64} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl)
    (fr : Fin64 r) (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ1 : |val rh + val rl| ≤ 1 / 81) (hl : |val rl| ≤ 1 / 2)
    (hr : |val r - (val rh + val rl)| ≤
      3 / 2 * (1 / 9007199254740992) * |val rh + val rl| + 1 / 2 ^ 190) :
    Fin64 (qkKer T.ws i rh rl r).1 ∧ Fin64 (qkKer T.ws i rh rl r).2 ∧
      |val (qkKer T.ws i rh rl r).1 + val (qkKer T.ws i rh rl r).2 -
          (Real.sin (K * Real.pi / 128) * Real.cos (val rh + val rl) +
            Real.cos (K * Real.pi / 128) * Real.sin (val rh + val rl))| ≤
        1 / 9007199254740992 * (563 / 100 * (|Real.sin (K * Real.pi / 128)| *
          ((val rh + val rl) * (val rh + val rl))) +
          221 / 100 * (|val rh + val rl| * ((val rh + val rl) * (val rh + val rl))) +
          41 / 10 * |val rl|) + 1 / 2 ^ 97 * (|Real.sin (K * Real.pi / 128)| + |val rh + val rl|) +
          1 / 2 ^ 170 ∧
      |val (qkKer T.ws i rh rl r).2| ≤ 502 / 1000 * (|Real.sin (K * Real.pi / 128)| *
          ((val rh + val rl) * (val rh + val rl))) +
        168 / 1000 * (|val rh + val rl| * ((val rh + val rl) * (val rh + val rl))) +
        101 / 100 * |val rl| +
        1 / 2 ^ 47 * (|Real.sin (K * Real.pi / 128)| + |val rh + val rl|) + 1 / 2 ^ 170 := by
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩,
    ⟨hCH, hCL, hch0, -⟩, tS, tC⟩ := qk_row hok hcr hi
  obtain ⟨fv, fc, c1, c2, v1, v2⟩ := qkPoly_spec fr frl hρ1 (hl.trans (by norm_num)) hr
  unfold qkKer
  rw [w0, w1, w2, w3]
  exact qkSide_spec f0 f1 f2 f3 frh fv fc (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH
    hSL hCL tS tC hch0 hsh0 hh hrh0 rfl hρ1 hl c1 c2 v1 v2

/-! ## The first stage -/

def wqE : Nat := 0x3c18000000000000

theorem wqE_val : Fin64 (ExecFloat.Binary.ofNatBits wqE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wqE : Binary64) = 192 / 2 ^ 69 := by
  have := of_decodes (w := wqE) (q := 192 / 2 ^ 69) (by decide +kernel)
  push_cast at this; exact this

/-- `(h, l)` of the first stage at the row `K + off`. -/
def qkHL (ws : List (BitVec 64)) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  qkKer ws ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32 + off)
    (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2

/-- Equal words are equal values. -/
theorem qk_eq_of_bits {a b : Binary64} (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) : a = b := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, h1, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The gate on the words is `|x| ≤ 2^38·|y|`. -/
theorem qk_gate_word {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      ExecFloat.Binary.toNatBits y % 2 ^ 63 + 37 * 2 ^ 52) : |val x| ≤ 2 ^ 38 * |val y| := by
  have wx := toNatBits_lt64 x
  have wy := toNatBits_lt64 y
  have hex : 996 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    by_contra hc
    have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at this
    linarith only [this, hlo]
  obtain ⟨E, hE⟩ : ∃ E, E = ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by omega
  have h1 := (le_abs_of_word hy (T := E) hE1 hE.le).1
  have h2 := abs_lt_of_word hx (T := E + 38) (by omega) (by omega)
  have e : (2 : ℝ) ^ (((E + 38 : ℕ) : ℤ) - 1023) = 2 ^ 38 * 2 ^ ((E : ℤ) - 1023) := by
    rw [show (((E + 38 : ℕ) : ℤ) - 1023) = 38 + ((E : ℤ) - 1023) by push_cast; ring,
      zpow_add₀ (by norm_num)]
    norm_cast
  rw [e] at h2
  exact h2.le.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- **The first stage's error where the gate passes**: `(h, l)` with `h + l` within `168·2^-69` of the result,
relatively. -/
theorem qk_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {off : BitVec 32}
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ 30)
    (hgate : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      ExecFloat.Binary.toNatBits ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) % 2 ^ 63 + 37 * 2 ^ 52) :
    Fin64 (qkHL T.ws off x).1 ∧ Fin64 (qkHL T.ws off x).2 ∧
      Fin64 ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) ∧
      |val (qkHL T.ws off x).1 + val (qkHL T.ws off x).2 - Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        168 / 2 ^ 69 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      |val (qkHL T.ws off x).2| ≤ 1 / 4000 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)| := by
  obtain ⟨K, hidx, frh, frl, fr, hr, hh, hrh0, hρ1, hrr, hL, hred⟩ := qkRed_spec hx hlo hhi
  have hi : ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32 + off).toNat : ℕ) : ℤ)
      % 256 = (K + off.toNat) % 256 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (qkRed x).1
    omega
  have hL1 : |val (qkRed x).2.2.1| ≤ 1 / 2 := by linarith only [hL, hhi]
  obtain ⟨fh, fl, hv, hlb⟩ := qkKer_spec hok hcr hi frh frl fr hh hrh0 hρ1 hL1 hrr
  change Fin64 (qkHL T.ws off x).1 at fh
  change Fin64 (qkHL T.ws off x).2 at fl
  change |val (qkHL T.ws off x).1 + val (qkHL T.ws off x).2 - _| ≤ _ at hv
  change |val (qkHL T.ws off x).2| ≤ _ at hlb
  generalize qkHL T.ws off x = hl at *
  obtain ⟨h, l⟩ := hl
  dsimp only at *
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  generalize val x + off.toNat * Real.pi / 128 = X at *
  -- `h + l` is finite
  have hρX : (val (qkRed x).2.1 + val (qkRed x).2.2.1) * (val (qkRed x).2.1 + val (qkRed x).2.2.1) ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsa := Real.abs_sin_le_one (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128)
  have hca := Real.abs_cos_le_one (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128)
  have hbig : |val h + val l| ≤ 4 := by
    have q1 := mul_le_mul hsa hρX (mul_self_nonneg _) (by norm_num)
    have q2 := mul_le_mul hρ1 hρX (mul_self_nonneg _) (by norm_num)
    have t1 := pm hsa (Real.abs_cos_le_one (val (qkRed x).2.1 + val (qkRed x).2.2.1))
    have t2 := pm hca (Real.abs_sin_le_one (val (qkRed x).2.1 + val (qkRed x).2.2.1))
    have t3 := abs_le_of_sub hv
    have t4 := (abs_add_le _ _).trans (add_le_add t1 t2)
    linarith only [q1, q2, t3, t4, hsa, hρ1, hL1]
  have fy : Fin64 (h + l) := add_fin fh fl (fin_le (hbig.trans (by norm_num)))
  have ey : |val (h + l) - (val h + val l)| ≤
      1 / 9007199254740992 * |val h + val l| + 1 / 2 ^ 200 := by
    rw [add_val fy]; exact weaken_η (roundAt_err _)
  obtain ⟨g1, g2, g3⟩ := qk_gate hv hX hr hρ1 hred hL hlo ey (qk_gate_word hx fy hlo hgate)
  obtain ⟨r1, r2⟩ := qk_rel hv hlb hX hr hρ1 g1 g2 g3
  exact ⟨fh, fl, fy, r1, r2, g3⟩

/-- **The first stage is correct where its tests pass.** -/
theorem qk_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {off : BitVec 32}
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ 30)
    (htest : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (qkLo (ExecFloat.Binary.ofNatBits wqE) (qkHL T.ws off x).1 (qkHL T.ws off x).2)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (qkHi (ExecFloat.Binary.ofNatBits wqE) (qkHL T.ws off x).1 (qkHL T.ws off x).2)))
    (hgate : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      ExecFloat.Binary.toNatBits ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) % 2 ^ 63 + 37 * 2 ^ 52) :
    Fin64 ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) ∧
      val ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) =
        Model.roundAt fmt (Real.sin (val x + off.toNat * Real.pi / 128)) := by
  obtain ⟨fh, fl, -, r1, r2, g3⟩ := qk_near hok hcr hx hlo hhi hgate
  obtain ⟨fE, vE⟩ := wqE_val
  exact qk_test fh fl fE vE (by norm_num) (by norm_num) (by norm_num) r1 r2 g3
    ((Real.abs_sin_le_one _).trans (by norm_num)) (by rw [qk_eq_of_bits htest])

end Mathri.Sin
