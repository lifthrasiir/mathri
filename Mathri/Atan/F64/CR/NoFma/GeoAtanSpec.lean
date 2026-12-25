/-
**The correctly rounded binary64 `atan` on cells of `x²` without FMA** (`Mathri.Atan.Geo.crFnN` with `asn`
false), given a correctly rounded slow path and a table whose rows pass (`rowOK9nT`): as with FMA
(`Mathri.Atan.F64.CR.GeoAtanSpec`), from the halves of `x`. The error of `t` that is not relative to
`T = x² - w` is `2^-74·x²` (`t_split8`); it stays small beside `c_0`, as the check asks that `|q|·x²` be at
most `2·c_0`. No axiom of its own.
-/
module

public import Mathri.Atan.F64.CR.GeoAtanSpec
public import Mathri.Atan.F64.CR.NoFma.GeoSpec
import Mathri.Atan.F64.CR.NoFma.GeoErr
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.ArcGeo Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- `2^256·x²` is at most this. -/
def xx (T w : ℕ) : ℕ := (num 64 w).natAbs * 2 ^ 192 + T

/-- The error of `t` from the halves of `x`, times `2^256`. -/
def eTT (T w : ℕ) : ℕ := (3 * T) >>> 53 + xx T w >>> 74 + 2

/-- `xh·c_0`, exact, and `(x - xh)·c_0`, for `|x| ≤ 2^8`; the word is `num 256 c_0`. -/
def avPT (c : ℕ) : List SL.AV :=
  [{ m := (c >>> 25 + 1) * 2 ^ 8, l := 0, e := (c >>> 77 + 1) * 2 ^ 8, p := 1, g := 1074 },
    { m := c * 2 ^ 8, l := 0, e := 0, p := 1, g := 1074 }]

/-- `c_0` is a number of 26 bits, between `2^-8` and `2`. -/
def c0OKT (c0 : ℕ) : Bool :=
  decide (c0 % 2 ^ 27 = 0) && decide (2 ^ 248 ≤ num 256 c0) && decide (num 256 c0 ≤ 2 ^ 257)

/-- What `atan` asks of a row. -/
def rowOK9nT (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OKT c0 &&
    decide ((rowBF A p w (c0 :: cs) : ℤ) * (5 * 2 ^ 58) ≤ num 256 c0) &&
    Poly.forceN (tM A p (num 64 w)) fun T =>
      (match runN (2 ^ 256) 8 T (eTT T w) (avPT (num 256 c0).toNat) mid9n ws with
      | some (L :: _ :: _ :: q :: _) => qOKn q && decide (L.p = 1) &&
          decide (((L.m : ℤ) + L.e) * 8 ≤ num 256 c0 * 2 ^ 8) &&
          decide ((q.m : ℤ) * xx T w ≤ 2 * num 256 c0 * 2 ^ 256)
      | _ => false)
  | _ => false

/-- What `t_split8` gives, as starting bounds. -/
theorem t9T {w c0 : ℕ} {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 2 ^ 8) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (fw : Fin64 (SL.word w)) (vw : val (SL.word w) = num 64 w / 2 ^ 64) (hwb : |val (SL.word w)| ≤ 65536)
    (hn : numOK 256 c0 = true) (hc : c0OKT c0 = true)
    {T : ℕ} (hT : |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ T) :
    let xh := hi x 27
    let c := SL.word c0
    let t := (xh * xh - SL.word w) + (x - xh) * (x + xh)
    let ρ := |val x| / 2 ^ 8
    (Fin64 t ∧ |val t - (val x ^ 2 - val (SL.word w))| ≤
      21 / 10 / 9007199254740992 * |val x ^ 2 - val (SL.word w)| + 1 / 2 ^ 74 * val x ^ 2) ∧
    val x ^ 2 * 2 ^ 256 ≤ xx T w ∧
    |val t - (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eTT T w ∧
    (Fin64 (xh * c) ∧ |val (xh * c)| ≤ val c * |val x|) ∧
    (Fin64 ((x - xh) * c) ∧ |val x * val c - val (xh * c)| ≤ 1 / 2 ^ 25 * (val c * |val x|) ∧
      |val ((x - xh) * c) - (val x * val c - val (xh * c))| ≤ 1 / 2 ^ 77 * (val c * |val x|)) ∧
    (1 / 2 ^ 8 ≤ val c ∧ val c * 2 ^ 256 = num 256 c0) ∧
    ∀ {b : SL.AV} {y : Binary64} {Y : ℝ}, b.Good ρ y Y →
      SL.Goods ρ (avPT (num 256 c0).toNat ++ [b]) ([(x - xh) * c, xh * c] ++ [y])
        ([val x * val c - val (xh * c), val (xh * c)] ++ [Y]) := by
  intro xh c t ρ
  obtain ⟨fc, vc⟩ := num_val hn
  simp only [c0OKT, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c27, c1⟩, c2⟩ := hc
  have hw64 : c0 < 2 ^ 64 := by simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1.1.1
  have hcb : ExecFloat.Binary.toNatBits (SL.word c0) = c0 := toNatBits_ofNatBits_lt _ hw64
  have hhi : hi (SL.word c0) 27 = SL.word c0 := by
    unfold NoFma.hi
    rw [hiWord_eq _ _ (by norm_num), hcb, c27, Nat.sub_zero]
  have hcn : val c * 2 ^ 256 = num 256 c0 := by change val (SL.word c0) * _ = _; rw [vc]; field_simp
  have hc0 : 1 / 2 ^ 8 ≤ val c := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    rw [hcn]
    have : (2 : ℝ) ^ 248 ≤ (num 256 c0 : ℝ) := by exact_mod_cast c1
    exact le_trans (by norm_num) this
  have hc2 : val c ≤ 2 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    rw [hcn]
    have : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast c2
    exact this.trans (by norm_num)
  obtain ⟨⟨ft, et⟩, ⟨fp, bp⟩, ⟨fl, bl, el⟩⟩ := t_split8 fx h1 h0 fw hwb fc hhi hc0 hc2
  have hN : (((num 256 c0).toNat : ℕ) : ℝ) = val c * 2 ^ 256 := by
    rw [hcn]
    have : ((num 256 c0).toNat : ℤ) = num 256 c0 := Int.toNat_of_nonneg ((by norm_num : (0 : ℤ) ≤ 2 ^ 248).trans c1)
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hx0 := abs_nonneg (val x)
  have hρ : ρ * 2 ^ 8 = |val x| := by simp only [ρ]; field_simp
  have hX : val x ^ 2 * 2 ^ 256 ≤ xx T w := by
    have k := abs_add_le (val x ^ 2 - val (SL.word w)) (val (SL.word w))
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg (val x))] at k
    have k2 : |val (SL.word w)| * 2 ^ 256 = ((num 64 w).natAbs : ℝ) * 2 ^ 192 := by
      rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), Nat.cast_natAbs, Int.cast_abs]
      field_simp
    have k3 := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    unfold xx; push_cast
    linarith only [k3, k2, hT]
  refine ⟨⟨ft, et⟩, hX, ?_, ⟨fp, bp⟩, ⟨fl, bl, el⟩, ⟨hc0, hcn⟩, fun hb =>
    ⟨⟨fl, ⟨?_, ?_, ?_, fun h => absurd h (by simp)⟩⟩, ⟨fp, ⟨?_, ?_, ?_, fun h => absurd h (by simp)⟩⟩, hb, trivial⟩⟩
  · have hs := shr_ge (3 * T) 53
    have hs2 := shr_ge (xx T w) 74
    unfold eTT
    push_cast at hs hs2 ⊢
    have k := mul_le_mul_of_nonneg_right et (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at k hs hs2 hT hX ⊢
    linarith only [k, hs, hs2, hT, hX, Nat.cast_nonneg (α := ℝ) T]
  · simp only [pow_one]; rw [SL.S_eq, Nat.cast_mul, Nat.cast_add]
    have hs := shr_ge (num 256 c0).toNat 25
    rw [hN] at hs
    have k := mul_le_mul_of_nonneg_right hs hx0
    have k2 := mul_le_mul_of_nonneg_right bl (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [← hρ] at k k2
    push_cast at k ⊢
    refine k2.trans ?_
    linarith only [k]
  · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp only [pow_one]; rw [SL.S_eq, Nat.cast_mul, Nat.cast_add]
    have hs := shr_ge (num 256 c0).toNat 77
    rw [hN] at hs
    have k := mul_le_mul_of_nonneg_right hs hx0
    have k2 := mul_le_mul_of_nonneg_right el (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [← hρ] at k k2
    push_cast at k ⊢
    refine k2.trans ?_
    linarith only [k]
  · simp only [pow_one]; rw [SL.S_eq, Nat.cast_mul, hN]
    have k2 := mul_le_mul_of_nonneg_right bp (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [← hρ] at k2
    refine k2.trans (le_of_eq ?_); push_cast; ring
  · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp

/-! ## The kernel -/

/-- **The kernel of `atan`.** -/
theorem ker9nT {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : Fine A)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9nT A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 2 ^ 8) (h0 : 1 / 2 ^ 27 ≤ |val x|) (hx : val x ^ 2 ≤ xMax false) :
    let vs := SL.run ops9n (inputsN false (cols9 T U) x)
    let s := vs.getD 22 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧ 1 / 2 ^ 70 ≤ |val s| ∧
      |val s + val L - Real.arctan (val x)| ≤
        85 / 10 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 60 * |val s| := by
  obtain ⟨p, hp, hW, hr⟩ := red_specN hS fx (by rw [ha]; exact hx)
  obtain ⟨w, ws, hlen, hrow, hi, hws, fw, hwb, a1, a2⟩ := row_factsT hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9nT] at h
      | _ :: _ => simp only [rowOK9nT, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) hp hW hr
  rw [ha] at hi
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2, hws =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  simp only [rowOK9nT, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨-, hc⟩, hB⟩, hrow⟩ := hrow
  simp only [wsOK, Bool.and_eq_true] at hws
  have hn : numOK 256 c0 = true := List.all_eq_true.1 hws.2 c0 (by simp)
  have h60 : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) h0
  obtain ⟨⟨ft, et⟩, hX, et2, ⟨fp, bp⟩, ⟨fl, bl, el⟩, ⟨hc0, hcn⟩, hz⟩ :=
    t9T fx h1 h60 fw (num_val hws.1.1.2).2 hwb hn hc a1
  obtain ⟨r1, r2, r3, r4, r5⟩ := run9n w c0 cs x (NoFma.hi x 27) hl9
  dsimp only
  rw [show inputsN false (cols9 T U) x = _ ++ [NoFma.hi x 27, x] from congrArg (· ++ [NoFma.hi x 27, x]) hi, r1, r2]
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hq, hLp⟩, hL⟩, hqx⟩ := hrow
  have hρ1 : |val x| / 2 ^ 8 ≤ 1 := (div_le_one (by norm_num)).2 h1
  have G := runN_good hrun fx ft h1 (by rw [le_div_iff₀ (by norm_num)]; exact le_trans (by norm_num) h0)
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact mul_le_of_le_one_left (by positivity) hρ1) a1 et2 hz
  have G3 := goods_at G (i := 3) rfl
  obtain ⟨fL, HL⟩ := goods_at G (i := 0) rfl
  obtain ⟨g1, -⟩ := goods_at G (i := 1) rfl
  obtain ⟨g2, -⟩ := goods_at G (i := 2) rfl
  rw [ideal9n _ _ _ _ _ _ _ _ _ hl9] at G3
  obtain ⟨fq, eq, bQ⟩ := q_specN hq G3
  have mQ := G3.2.m
  have hqp : aq.p = 0 := by simp only [qOKn, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1
  rw [hqp, pow_zero, mul_one, SL.S_eq] at mQ
  have eL0 := HL.e
  have mL0 := HL.m
  rw [hLp, pow_one, SL.S_eq] at eL0 mL0
  generalize (SL.irun mid9n _ _).getD 0 0 = Li at eL0 mL0
  set c := val (SL.word c0)
  set P := NoFma.hi x 27 * SL.word c0
  set pl := (x - NoFma.hi x 27) * SL.word c0
  set t := NoFma.hi x 27 * NoFma.hi x 27 - SL.word w + (x - NoFma.hi x 27) * (x + NoFma.hi x 27)
  set l := SL.run mid9n (startN (w :: c0 :: cs) t [pl, P] x)
  set L := l.getD 0 (SL.word 0)
  set r := l.getD 1 (SL.word 0)
  set q := l.getD 3 (SL.word 0)
  rw [r5] at g2
  have hx0 := abs_nonneg (val x)
  have hcx : 1 / 2 ^ 8 * |val x| ≤ c * |val x| := mul_le_mul_of_nonneg_right hc0 hx0
  have hB' : |val x * c + val x * ((val x ^ 2 - val (SL.word w)) * pv (cs.map fun c => val (SL.word c))
      (val x ^ 2 - val (SL.word w))) - Real.arctan (val x)| ≤ 8 / 10 / 2 ^ 60 * (c * |val x|) := by
    rw [List.map_cons, pv, mul_add] at a2
    have h2 : (rowBF A p w (c0 :: cs) : ℝ) * (5 * 2 ^ 58) ≤ c * 2 ^ 256 := by rw [hcn]; exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h3 ⊢; linarith only [a2, h3]
  have hLb : |val L| ≤ c * |val x| / 8 := by
    have h2 : ((aL.m : ℝ) + aL.e) * 8 ≤ c * 2 ^ 256 * 2 ^ 8 := by rw [hcn]; exact_mod_cast hL
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    have k := mul_le_mul_of_nonneg_right (abs_le_of_sub (le_refl |val L - Li|))
      (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at eL0 mL0 h3 k ⊢; linarith only [eL0, mL0, h3, k]
  have em : |val (x * t) - val x * val t| ≤ u * |val x * val t| + η := by
    rw [mul_val g2]; exact roundAt_err _
  have er : |val r - val (x * t) * val q| ≤ u * |val (x * t) * val q| + η := by
    rw [r4] at g1 ⊢; rw [mul_val g1]; exact roundAt_err _
  have eL : |val L - (val pl + val r)| ≤ u * |val pl + val r| + η := by
    rw [r3] at fL ⊢; rw [add_val fL]; exact roundAt_err _
  set Q := pv (cs.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set Tv := val x ^ 2 - val (SL.word w)
  have hx2 : 1 / 2 ^ 54 ≤ val x ^ 2 := by
    have := mul_self_le_mul_self (by norm_num) h0
    rw [← sq_abs, sq]; exact le_trans (by norm_num) this
  have hκ : 1 / 2 ^ 74 * val x ^ 2 * |Q| ≤ 1 / 2 ^ 73 * c := by
    have k1 := mul_le_mul mQ hX (by positivity) (Nat.cast_nonneg _)
    have k2 : (aq.m : ℝ) * xx (tM A p (num 64 w)) w ≤ 2 * (c * 2 ^ 256) * 2 ^ 256 := by
      rw [hcn]; exact_mod_cast hqx
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256 * 2 ^ 256)
    linarith only [k1, k2]
  have E := geo_realN_of h60 (by linarith only [hx2]) hκ (by linarith only [hc0]) et (weak300 em) eq (weak300 er)
  rw [show 2 * (1 / 2 ^ 73 * c) * |val x| = 2 * (1 / 2 ^ 73) * (c * |val x|) by ring] at E
  have hs1 : (1 - 1 / 2 ^ 25) * (c * |val x|) ≤ |val P| := by
    have := abs_add_le (val P) (val x * c - val P)
    rw [add_sub_cancel, abs_mul, abs_of_pos (by linarith only [hc0] : 0 < c)] at this
    linarith only [this, bl]
  have main := sum_realN (weak300 eL) E bl el hB' hs1 (by linarith only [hcx, h0]) le_rfl
    (by linarith only [hcx, h0])
  have hcx3 : c * |val x| ≤ 3 := by
    have k1 := abs_sub (val P + val L) (val L)
    rw [add_sub_cancel_right] at k1
    have k2 := abs_le_of_sub main
    linarith only [k1, k2, hLb, hs1, bp, abs_arctan_le (val x)]
  exact ⟨fp, fL, by linarith only [bp, hcx3], by linarith only [hLb, hcx3], by linarith only [hs1, hcx, h0], main⟩

/-- **`atan`**, given a correctly rounded slow path. -/
theorem crAtanN_spec {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : Fine A)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9nT A) (cols9 T U)) {slow : Fn1D}
    (hs : AtanSpec64CR slow.run) (cold name : String) :
    AtanSpec64CR (crFnN false wLoT wHiT T U slow cold name false).run :=
  cr_shellT (fun x => crFnN_run false wLoT wHiT T U slow cold name x false) (fun x fx h1 h0 hx => by
    obtain ⟨f1, f2, b1, b2, b3, e⟩ := ker9nT hS ha hA hT fx h1 h0 hx
    exact tryN_spec false f1 f2 b1 b2 (.inr b3) (e.trans (by
      simp only [iSn, Bool.false_eq_true, ↓reduceIte]
      linarith only [abs_nonneg (val ((SL.run ops9n (inputsN false (cols9 T U) x)).getD 0 (SL.word 0)))]))
      (hs.1 x fx)) hs

end Mathri.Atan.Geo
