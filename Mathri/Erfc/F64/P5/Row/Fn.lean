/-
The binary64 `erfc` within `2^5` ulp, with FMA or without (docs/erfc.md): the cells of `mathri_erfcf_cr`
(`Mathri.Erf.estIR`) on a binary64 argument, within `2^-49` of `erfc x`, relative, by the certificates of
the binary32 function.

    2^-30 ≤ |x|, -125/32 < x < 191/64:   s = x + 1.5·2^47,  i = word(s) - (word(1.5·2^47) - 125)
                                         h = x - (s - 1.5·2^47),  Σ T[8i + n]·hⁿ, n = 0 … 7
    elsewhere                            `Mathri.Erfc.erfcTail5`

No axiom.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.Erfc.F32.CR.Estrin.Spec
public import Mathri.Erfc.F64.P5.Row.MagicRed
public import Mathri.Erfc.F64.Row.Tail
public import Mathri.Erfc.Spec
import Mathri.Erfc.F64.Row.Spec
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats FloatLib.Numerics

/-- The kernel. -/
def est64Ker (W : EstW) (x : Binary64) : Binary64 :=
  Tr.est8.fltF W.f (x - mag64T W.k x) (rowOf W.T ((mag64I W.k W.J x).setWidth 32))

/-- The cells. -/
abbrev p5W (f : Bool) (T : List (BitVec 64)) : EstW := ⟨5, 125, 221, T, f⟩

/-- The word of `191/64` less that of `2^-30`; and that of `125/32` less that of `191/64`. -/
def r5P : ℕ := 0x4007e00000000000 - 0x3e10000000000000
def r5D : ℕ := 0x400f400000000000 - 0x4007e00000000000

/-- The model. -/
noncomputable def erfcP5F (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rtLo).toNat < (BitVec.ofNat 64 r5P + (rcM x &&& BitVec.ofNat 64 r5D)).toNat then
    est64Ker (p5W f T) x
  else erfcTail5 x

/-- The program. -/
def erfcP5Fn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name,
    .note (.rem "ux = bits of x, ax = bits of |x|, m = all ones for x < 0. The cells hold 2^-30 <= \
          |x|, -125/32 < x < 191/64.") <|
    .let_ "ux" (.bits64 (v# 0)) <|
    .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    .let_ "m" (.isub (.word 0#64) (.shr (v# 1) 63)) <|
    -- [m, ax, ux, x]
    .ite (.expect (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 rtLo)))
        (.iadd (.word (BitVec.ofNat 64 r5P)) (.and (v# 0) (.word (BitVec.ofNat 64 r5D))))) true)
      (.note (.rem "s = x + 1.5*2^47 holds 32*x, rounded, in its low bits: the cell i; h = x - center, exact.") <|
       .let_ "s" (.add64 (v# 3) (.f64 (mag64W 5))) <|
       .let_ "i" (.trunc (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 (mag64W 5 - 125))))) <|
       .let_ "h" (.sub64 (v# 5) (.sub64 (v# 1) (.f64 (mag64W 5)))) (estIR f T))
      erfcTail5IR⟩

theorem erfcP5Fn_run (f : Bool) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfcP5Fn f T name).run x = erfcP5F f T x := by
  change (Exp.note _ (Exp.let_ _ _ _)).evalP rwPool (Env.cons (t := .f64) x .nil) = _
  rw [note_eval, let_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 rtLo).toNat <
    (BitVec.ofNat 64 r5P + (rcM x &&& BitVec.ofNat 64 r5D)).toNat) rfl ?_ (erfcTail5IR_eval x)
  rw [note_eval, let_eval, let_eval, let_eval]
  exact estIR_evalP f T rwPool _ _ _

/-- The range, on the word. -/
private theorem range5 (x : Binary64) :
    ((absW x - BitVec.ofNat 64 rtLo).toNat < (BitVec.ofNat 64 r5P + (rcM x &&& BitVec.ofNat 64 r5D)).toNat) =
      (rtLo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x4007e00000000000 else 0x400f400000000000) := by
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  apply propext
  rw [BitVec.toNat_sub, sp64_absW, BitVec.toNat_ofNat]
  rcases ec_sign x with ⟨hs, hm, -⟩ | ⟨hs, hm, -⟩ <;> rw [hm]
  · rw [show (BitVec.ofNat 64 r5P + (0#64 &&& BitVec.ofNat 64 r5D)).toNat = r5P by decide, ite_eq_left hs]
    unfold rtLo r5P; omega
  · rw [show (BitVec.ofNat 64 r5P + (0xffffffffffffffff#64 &&& BitVec.ofNat 64 r5D)).toNat = r5P + r5D by decide,
      ite_eq_right (not_lt.2 hs)]
    unfold rtLo r5P r5D; omega

/-- An input in the range lies in a cell. -/
private theorem in_cell {x : Binary64}
    (h : rtLo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x4007e00000000000 else 0x400f400000000000) :
    val x ≠ 0 ∧ (mag64I 5 125 x).toNat < 221 := by
  obtain ⟨h1, h2⟩ := h
  have hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x400f400000000000 := by
    split_ifs at h2 <;> omega
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hsg := val_word_sign x hx
  refine ⟨hsg.2.2.1 (by unfold rtLo at h1; omega), ?_⟩
  split_ifs at h2 with hs
  · have h3 := (word_cmp hx (c := 0x4007e00000000000) (by norm_num)).1 h2
    rw [show wordAbs 0x4007e00000000000 = 191 / 64 by unfold wordAbs; norm_num,
      abs_of_nonneg (hsg.1 hs)] at h3
    exact magic_lt64 hx (by linarith only [hsg.1 hs]) h3
  · have h3 := (word_cmp hx (c := 0x400f400000000000) (by norm_num)).1 h2
    rw [show wordAbs 0x400f400000000000 = 125 / 32 by unfold wordAbs; norm_num,
      abs_of_nonpos (hsg.2.1 (by omega))] at h3
    exact magic_lt64 hx (by linarith only [h3]) (by linarith only [hsg.2.1 (by omega)])

/-- **The kernel** in a cell: relative accuracy `2^-49`. -/
theorem est64Erfc_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1} (h : EstErfcOK f T near g)
    {x : Binary64} (hi : (mag64I 5 125 x).toNat < 221) :
    Fin64 x ∧ Fin64 (est64Ker ⟨5, 125, 221, T, f⟩ x) ∧
      |val (est64Ker ⟨5, 125, 221, T, f⟩ x) - erfc (val x)| ≤ 1 / 2 ^ 49 * |erfc (val x)| := by
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red64 (k := 5) (J := 125) (N := 221) (Or.inr rfl)
    (by norm_num) (by norm_num) hi
  set i := (mag64I 5 125 x).toNat with hid
  have hib : (mag64I 5 125 x).setWidth 32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hc : (((i : ℤ) - (125 : ℕ) : ℤ) : ℝ) / 2 ^ 5 = (estC i : ℝ) := by
    unfold estC; push_cast; norm_num
  rw [hc] at hd hrv
  have hd' : |val (x - mag64T 5 x)| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [hrv]; push_cast; exact hd.trans (by norm_num)
  refine ⟨hx, ?_⟩
  unfold est64Ker
  dsimp only
  rw [hib]
  obtain ⟨C, hS⟩ := h.cells i hi
  obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
  obtain ⟨yf, a, b, -, hb, hy⟩ := cellOK_spec f hS1 hS2 hrf hd'
  have e : (estC i : ℝ) + val (x - mag64T 5 x) = val x := by rw [hrv]; ring
  have hl : (erfcLow (estC i) a b : ℝ) ≤ erfc (val x) := by
    have h1 := ((Enclosure.converges_erf (estC i + b)).contains 90).2
    have h2 : erf (val x) ≤ erf ((estC i + b : ℚ) : ℝ) :=
      strictMono_erf.monotone (by push_cast; rw [← e]; linarith only [hb])
    unfold erfcLow erfc; push_cast; linarith only [h1, h2]
  rw [e] at hy
  refine ⟨yf, ?_⟩
  have hB : (erfcB : ℝ) = 1 / 2 ^ 49 := by unfold erfcB; push_cast; ring
  rw [hB] at hy
  have h3 := mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
  have h4 : ((1 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * erf (val x) = erfc (val x) := by
    unfold erfc; push_cast; ring
  rw [h4] at hy
  exact hy.trans h3

/-- **The program** keeps `2^5` ulp. -/
theorem erfcP5Fn_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g₀ : Fn1} (h : EstErfcOK f T near g₀)
    (name : String) : ErfcSpec64 (erfcP5Fn f T name).run 5 := by
  rw [show (erfcP5Fn f T name).run = erfcP5F f T from funext (erfcP5Fn_run f T name)]
  refine erfcSpec64_tail (p := 5) erfcTail5_ends (fun x => ?_) fun x hx => ?_
  · by_cases hr : (absW x - BitVec.ofNat 64 rtLo).toNat <
        (BitVec.ofNat 64 r5P + (rcM x &&& BitVec.ofNat 64 r5D)).toNat
    · rw [range5] at hr
      obtain ⟨h0, hi⟩ := in_cell hr
      exact .inr ⟨(est64Erfc_spec h hi).1, h0⟩
    · exact .inl (ite_eq_right hr)
  · unfold erfcP5F
    by_cases hc : (absW x - BitVec.ofNat 64 rtLo).toNat <
        (BitVec.ofNat 64 r5P + (rcM x &&& BitVec.ofNat 64 r5D)).toNat <;>
      (first | rw [ite_eq_left hc] | rw [ite_eq_right hc]) <;> rw [range5] at hc
    · have hr := hc
      obtain ⟨-, yf, ye⟩ := est64Erfc_spec h (in_cell hr).2
      exact ⟨yf, to_ulp64 (p := 5) (by norm_num) (by norm_num) ye⟩
    · have hr := hc
      obtain ⟨k1, k2⟩ := erfcTail5_fin hx (by
        by_contra hc
        push Not at hc
        refine hr ⟨hc.1, ?_⟩
        have := hc.2
        unfold w716 at this
        split_ifs <;> omega)
      refine ⟨k1, k2.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
      exact le_trans (by positivity) (ulp_ge _)

end Mathri.Erfc
