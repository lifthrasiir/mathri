/-
The promises of the programs of `Mathri.Pi.F64.AnyMode.RowFn` outside round-to-nearest: within `2^p` ulps, `p ≥ 2`,
by `h + l` and one product for a tiny argument (`sinpiRowSum_alt64`, `cospiRowSum_alt64`), and faithful, by
`Mathri.F64.fixDD` and a product truncated from above (`sinpiRowFix_alt64`, `cospiRowFix_alt64`).
-/
module

public import Mathri.Pi.F64.AnyMode.RowSpec
public import Mathri.Pi.F64.AnyMode.NoFma.Prom
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The ends -/

private theorem and_ones (w : BitVec 64) : w &&& 0xffffffffffffffff#64 = w := by
  rw [show 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

private theorem word_back (x : Binary64) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat : Binary64) = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]

/-- `π` times a zero is that zero, in every mode. -/
private theorem pi_zero (m : Mode) : ∀ w : ℕ, w = 0 ∨ w = 2 ^ 63 →
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits w : Binary64)
      (ExecFloat.Binary.ofNatBits wAnPIh) m) = w := by
  rintro w (rfl | rfl) <;> cases m <;> decide +kernel

private theorem sign_cases (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat = zeroOf64 x ∧
      (zeroOf64 x = 0 ∨ zeroOf64 x = 2 ^ 63) := by
  refine ⟨pnf_zeroW x, ?_⟩
  unfold zeroOf64
  have := toNatBits_lt64 x
  omega

/-- The zero of `x`'s sign, at a zero and from `2^53` on. -/
theorem rowTinyF_zero (m : Mode) {x : Binary64} (hx : Fin64 x) (h : val x = 0 ∨ ¬alt64Cond wAnPiTiny x) :
    ExecFloat.Binary.toNatBits (rowTinyF m x) = zeroOf64 x := by
  obtain ⟨e, hz⟩ := sign_cases x
  unfold rowTinyF
  split_ifs with ht
  · have h0 := h.resolve_right (not_not.2 ht)
    have hw : ExecFloat.Binary.toNatBits x = zeroOf64 x := by
      have h1 := an_word_of_val_zero hx h0
      have := toNatBits_lt64 x
      unfold zeroOf64; omega
    rw [and_ones, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), hw]
    exact pi_zero m _ hz
  · rw [e]; exact pi_zero m _ hz

/-- Below `2^-60`, `x·RN(π)`. -/
theorem rowTinyF_tiny (m : Mode) {x : Binary64} (h : alt64Cond wAnPiTiny x) :
    rowTinyF m x = ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wAnPIh) m := by
  unfold rowTinyF; rw [ite_eq_left h, and_ones, word_back]

/-- `πx` rounded once, within `2^2` ulps of `sin(πx)` in every mode. -/
theorem rowTinyF_acc (m : Mode) {x : Binary64} (hx : Fin64 x) (h : alt64Cond wAnPiTiny x) :
    Fin64 (rowTinyF m x) ∧ |val (rowTinyF m x) - Real.sin (Real.pi * val x)| ≤
      2 ^ (2 : ℤ) * ulp (Real.sin (Real.pi * val x)) := by
  have hs := (piTiny_cond hx).1 h
  rw [rowTinyF_tiny m h]
  have hP := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  push_cast at hP
  have h1 := pi_split
  have h2 : |Real.pi - 884279719003555 / 2 ^ 48| ≤ 1 / 2 ^ 52 := by
    have := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have t := tiny_sin hs
  generalize hXv : val x = X at *
  generalize Real.sin (Real.pi * X) = v at *
  generalize (884279719003555 / 2 ^ 48 : ℝ) = P at *
  have X0 := abs_nonneg X
  have hpX : |Real.pi * X| = Real.pi * |X| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hX3 : 3 * |X| ≤ |Real.pi * X| := by rw [hpX]; exact mul_le_mul_of_nonneg_right hp3.le X0
  have d1 : |X * P - Real.pi * X| ≤ 1 / 2 ^ 52 * |X| := by
    rw [show X * P - Real.pi * X = -((Real.pi - P) * X) by ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_right h2 X0
  have b1 : |X * P| ≤ 1 := by
    have := abs_le_of_sub d1
    have h4 : Real.pi * |X| ≤ 4 * |X| := mul_le_mul_of_nonneg_right hp4.le X0
    linarith only [this, h4, hpX, hs]
  obtain ⟨f, er⟩ := mulM_err m hx hP.1 (by
    rw [hP.2, hXv]; exact b1.trans (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  rw [hP.2, hXv] at er
  refine ⟨f, ?_⟩
  have lv : |Real.pi * X| ≤ (1 + 1 / 2 ^ 100) * |v| := by
    have := abs_sub_abs_le_abs_sub (Real.pi * X) v
    rw [abs_sub_comm] at this
    have v0 := abs_nonneg v
    have p0 := abs_nonneg (Real.pi * X)
    linarith only [this, t, v0, p0]
  have g1 := ulp_ge v
  have g2 := ulp64_ge_min v
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by
    unfold η; rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g1
  rw [hη, u_eq] at er
  have b2 := abs_le_of_sub d1
  have s1 := abs_sub_le (val (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wAnPIh) m)) (X * P) v
  have s2 := abs_sub_le (X * P) (Real.pi * X) v
  rw [abs_sub_comm (Real.pi * X) v] at s2
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have v0 := abs_nonneg v
  generalize (2 : ℝ) ^ (-1074 : ℤ) = tn at *
  linarith only [s1, s2, d1, t, er, b2, lv, g1, g2, hX3, v0, X0]

/-! ## The last steps -/

/-- `h + l`, rounded once in any mode, is within two ulps. -/
private theorem sum_acc (m : Mode) {h l : Binary64} {v : ℝ} (H : RowNear h l v) :
    Fin64 (ExecFloat.Binary.add h l m) ∧ |val (ExecFloat.Binary.add h l m) - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have b := abs_le_of_sub H.err
  have hi := H.hi
  have lo := H.lo
  obtain ⟨f, e⟩ := addM_err m H.fh H.fl (by
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (1 : ℤ) ≤ 1023 by norm_num)
    linarith only [b, hi, this])
  refine ⟨f, ?_⟩
  have e' := weakenM e
  have g1 := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g1
  have s := abs_sub_le (val (ExecFloat.Binary.add h l m)) (val h + val l) v
  have er := H.err
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [s, er, e', b, g1, lo]

private theorem exact_acc {p : ℤ} {y : Binary64} {v w : ℝ} (fy : Fin64 y) (h : val y = w) (e : v = w) :
    Acc64 (some p) y v := by
  refine ⟨fy, ?_⟩
  rw [h, e, sub_self, abs_zero]
  exact mul_nonneg (two_zpow_pos p).le ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge w))

private theorem weaken_acc {p q : ℤ} (hp : q ≤ p) {y : Binary64} {v : ℝ}
    (h : Fin64 y ∧ |val y - v| ≤ 2 ^ q * ulp v) : Acc64 (some p) y v := by
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
  exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge v)

/-! ## The promises -/

/-- A last step within `2^p` ulps. -/
private def LastAcc (Z : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {h l : Binary64} {v : ℝ}, RowNear h l v → Acc64 (some p) (Z h l) v

private theorem sin_alt {f : Fn1D} {p : ℤ} (hf : SinPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true)
    {last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64} {ends : Exp [.f64] .f64}
    {m : Mode} (hm : m.InC) {Z : Binary64 → Binary64 → Binary64} {En : Binary64 → Binary64}
    (hZ : LastIR last m Z) (hE : ∀ x, ends.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = En x)
    (za : (m = .down ∨ m = .up ∨ m = .towardZero) → LastAcc Z p)
    (ea : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x → alt64Cond wAnPiTiny x → val x ≠ 0 →
      Acc64 (some p) (En x) (Real.sin (Real.pi * val x)))
    (ez : ∀ {x : Binary64}, Fin64 x → (val x = 0 ∨ ¬alt64Cond wPiNfAll x) →
      ExecFloat.Binary.toNatBits (En x) = zeroOf64 x) (name : String) :
    SinPiSpec64 (f.runAlt64 (sinpiRowFn W last ends name) wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pnf_key (f := f) (g := sinpiRowFn W last ends name)
    (F := fun _ x => (sinpiRowFn W last ends name).runM m x) hm (fun _ => rfl)
  have main : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x →
      ((∀ n : ℤ, val x ≠ n) → Acc64 (some p) ((sinpiRowFn W last ends name).runM m x) (Real.sin (Real.pi * val x))) ∧
      ∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits ((sinpiRowFn W last ends name).runM m x) = zeroOf64 x := by
    intro hd x hx
    rw [sinpiRowFn_runM W hZ, hE]
    by_cases hc : ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x
    · rw [ite_eq_left hc]
      rcases sinRow_out hok hcr hW m Z hx ((piTiny_cond hx).2 hc.1) rfl with
        ⟨n, hn, e⟩ | ⟨hn, fr, n, e, ev⟩ | ⟨hn, h, l, e, H⟩
      · refine ⟨fun h => absurd hn (h n), fun _ _ => ?_⟩
        rw [e, toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW]
      · exact ⟨fun _ => exact_acc fr e ev, fun N hN => absurd hN (hn N)⟩
      · exact ⟨fun _ => by rw [e]; exact za hd H, fun N hN => absurd hN (hn N)⟩
    · rw [ite_eq_right hc]
      by_cases ht : alt64Cond wAnPiTiny x
      · refine ⟨fun hn => ea hd hx ht fun h0 => hn 0 (by rw [h0]; simp), fun n hn => ez hx (.inl ?_)⟩
        exact (pi_int_zero ((piTiny_cond hx).1 ht) hn).2
      · have hg : ¬alt64Cond wPiNfAll x := fun h => hc ⟨ht, h⟩
        obtain ⟨j, hj⟩ := pnf_even hx hg
        exact ⟨fun hn => absurd (by rw [hj]; push_cast; ring) (hn (2 * j)), fun _ _ => ez hx (.inr hg)⟩
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact (main hd hx).1 hn
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (main hd hx).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (anInf_cond hc) hx

private theorem cos_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CosPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true)
    {last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64}
    {m : Mode} (hm : m.InC) {Z : Binary64 → Binary64 → Binary64} (hZ : LastIR last m Z)
    (za : (m = .down ∨ m = .up ∨ m = .towardZero) → LastAcc Z p) (name : String) :
    CosPiSpec64 (f.runAlt64 (cospiRowFn W last (.f64 wAnOne) name) wAnInf m) (some p) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key := pnf_key (f := f) (g := cospiRowFn W last (.f64 wAnOne) name)
    (F := fun _ x => (cospiRowFn W last (.f64 wAnOne) name).runM m x) hm (fun _ => rfl)
  have main : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x →
      ((∀ n : ℤ, val x ≠ n + 1 / 2) →
        Acc64 (some p) ((cospiRowFn W last (.f64 wAnOne) name).runM m x) (Real.cos (Real.pi * val x))) ∧
      ∀ n : ℤ, val x = n + 1 / 2 →
        ExecFloat.Binary.toNatBits ((cospiRowFn W last (.f64 wAnOne) name).runM m x) = 0 := by
    intro hd x hx
    rw [cospiRowFn_runM W hZ]
    by_cases hc : ¬alt64Cond wAnCosTiny x ∧ alt64Cond wPiNfAll x
    · rw [ite_eq_left hc]
      rcases cosRow_out hok hcr hW m Z hx (le_trans (by norm_num) ((piCos_cond hx).2 hc.1)) rfl with
        ⟨n, hn, e⟩ | ⟨hn, fr, n, e, ev⟩ | ⟨hn, h, l, e, H⟩
      · refine ⟨fun h => absurd hn (h n), fun _ _ => ?_⟩
        rw [e]; exact toNatBits_ofNatBits64 0 (by norm_num)
      · exact ⟨fun _ => exact_acc fr e ev, fun N hN => absurd hN (hn N)⟩
      · exact ⟨fun _ => by rw [e]; exact za hd H, fun N hN => absurd hN (hn N)⟩
    · rw [ite_eq_right hc]
      change (_ → Acc64 (some p) (ExecFloat.Binary.ofNatBits wAnOne) _) ∧
        ∀ n : ℤ, _ → ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wAnOne : Binary64) = 0
      by_cases ht : alt64Cond wAnCosTiny x
      · have hs := (piCos_cond hx).1 ht
        refine ⟨fun _ => pnf_acc hp ⟨pi_one.1, ?_⟩, fun n hn => ?_⟩
        · obtain ⟨c1, c2, -⟩ := pi_cos_tiny hs
          rw [pi_one.2]
          have u := ulp_ge (Real.cos (Real.pi * val x))
          rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
            abs_of_nonneg (by linarith only [c1] : 0 ≤ Real.cos (Real.pi * val x))] at u
          rw [abs_of_nonneg (by linarith only [c2])]
          linarith only [u, c1]
        · exfalso
          have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
            have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
            rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith only [hs]
          have : |2 * n + 1| < 1 := by exact_mod_cast h1
          have := Int.abs_lt_one_iff.1 this
          omega
      · have hg : ¬alt64Cond wPiNfAll x := fun h => hc ⟨ht, h⟩
        obtain ⟨j, hj⟩ := pnf_even hx hg
        refine ⟨fun _ => exact_acc pi_one.1 pi_one.2 ?_, fun n hn => absurd hn (pnf_not_half hj n)⟩
        rw [hj, show Real.pi * (2 * (j : ℝ)) = 0 + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hn
    · exact (main hd hx).1 hn
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h2 x hx n hn
    · exact (main hd hx).2 n hn
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd (anInf_cond hc) hx

private theorem fix_acc {m : Mode} (hd : m = .down ∨ m = .up ∨ m = .towardZero) : LastAcc (fixDD m) 0 := fun H => by
  refine weaken_acc le_rfl ?_
  rw [zpow_zero, one_mul]
  exact pi_fix hd H.fh H.fl (H.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) H.hl H.lo
    (H.hi.trans (by norm_num))

/-- **`sinpi` within `2^p` ulps, `p ≥ 2`**, outside round-to-nearest by `h + l`. -/
theorem sinpiRowSum_alt64 {f : Fn1D} {p : ℤ} (hp : 2 ≤ p) (hf : SinPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name : String) (m : Mode) (hm : m.InC) :
    SinPiSpec64 (f.runAlt64 (sinpiRowFn W rowSumIR rowTinyIR name) wAnInf m) (some p) :=
  sin_alt hf hok hcr hW hm (rowSumIR_last m) (rowTinyIR_evalM m _) (fun _ _ _ _ H => weaken_acc hp (sum_acc m H))
    (fun _ _ hx ht _ => weaken_acc hp (rowTinyF_acc m hx ht))
    (fun hx h => rowTinyF_zero m hx (h.imp_right fun h ht => h (lt_trans ht (by decide +kernel)))) name

/-- **`cospi` within `2^p` ulps, `p ≥ 2`**, outside round-to-nearest by `h + l`. -/
theorem cospiRowSum_alt64 {f : Fn1D} {p : ℤ} (hp : 2 ≤ p) (hf : CosPiSpec64 f.run (some p))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name : String) (m : Mode) (hm : m.InC) :
    CosPiSpec64 (f.runAlt64 (cospiRowFn W rowSumIR (.f64 wAnOne) name) wAnInf m) (some p) :=
  cos_alt (le_trans (by norm_num) hp) hf hok hcr hW hm (rowSumIR_last m)
    (fun _ _ _ _ H => weaken_acc hp (sum_acc m H)) name

/-- **`sinpi` within an ulp** outside round-to-nearest. -/
theorem sinpiRowFix_alt64 {f : Fn1D} (hf : SinPiSpec64 f.run (some 0))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name : String) (m : Mode) (hm : m.InC) :
    SinPiSpec64 (f.runAlt64 (sinpiRowFn W fixDDIR piNfOddEnds name) wAnInf m) (some 0) :=
  sin_alt hf hok hcr hW hm (Z := fixDD m) (fun pool h l ρ => fixDDIR_evalM m pool h l ρ) (piNfOddEnds_evalM m _)
    (fun hd => fix_acc hd)
    (fun hd x hx ht h0 => by
      rw [ite_eq_left ht]
      exact pnf_acc le_rfl (piNfSmall_spec Real.sin_neg tiny_sin118 hd hx h0 ((piTiny_cond hx).1 ht)))
    (fun {x} hx h => by
      by_cases ht : alt64Cond wAnPiTiny x
      · rw [ite_eq_left ht]
        exact piNfSmall_zero hx (h.resolve_right (not_not.2 (lt_trans ht (by decide +kernel)))) m
      · rw [ite_eq_right ht, toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW]) name

/-- **`cospi` within an ulp** outside round-to-nearest. -/
theorem cospiRowFix_alt64 {f : Fn1D} (hf : CosPiSpec64 f.run (some 0))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name : String) (m : Mode) (hm : m.InC) :
    CosPiSpec64 (f.runAlt64 (cospiRowFn W fixDDIR (.f64 wAnOne) name) wAnInf m) (some 0) :=
  cos_alt le_rfl hf hok hcr hW hm (Z := fixDD m) (fun pool h l ρ => fixDDIR_evalM m pool h l ρ)
    (fun hd => fix_acc hd) name

end Mathri.Pi
