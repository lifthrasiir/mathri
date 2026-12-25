/-
**The correctly rounded binary64 `atan` on cells of `x²`** (`Mathri.Atan.Geo.crFn` with `asn` false), given a
correctly rounded slow path and a table whose rows pass (`rowOK9T`): the proof of `asin`
(`Mathri.Atan.F64.CR.GeoSpec`) on `2^-27 ≤ |x| < 255`. There `c_0` falls to about `2^-7.4`, so the rows are
compared with certified polynomials within `2^-71` (`Fine`), not `2^-65`. No axiom of its own.
-/
module

public import Mathri.Atan.F64.CR.GeoSpec
import Mathri.Atan.F64.CR.GeoErr
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- The certified polynomials pass a finer check: they are within `2^-71` of `S`. -/
def Fine (A : Anch) : Prop := ∀ p < A.N, A.okE (2 ^ 36) (2 ^ 26) p = true

/-- The bound of the polynomial of a row. -/
def rowBF (A : Anch) (p w : ℕ) (cs : List ℕ) : ℕ := apxB A p (num 64 w) (cs.map (num 256)) + 2 ^ 185

/-- What `atan` asks of a row. -/
def rowOK9T (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && decide (2 ^ 248 ≤ num 256 c0) &&
    decide ((rowBF A p w (c0 :: cs) : ℤ) * (5 * 2 ^ 58) ≤ num 256 c0) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (2 ^ 256) 8 T mid9 ws with
      | some (L :: pl :: _ :: _ :: q :: _) => qOK q && decide (L.p = 1) &&
          decide (((L.m : ℤ) + L.e) * 8 ≤ num 256 c0 * 2 ^ 8) &&
          decide (pl.e = 0) && decide (pl.p = 1) && decide ((pl.m : ℤ) * 2 ^ 51 ≤ num 256 c0 * 2 ^ 8)
      | _ => false)
  | _ => false

private theorem fine_close {A : Anch} (ha : A.asn = false) (hA : Fine A) (hN : A.N ≤ 256) {p : ℕ}
    (hp : p < A.N) (z : ℝ) (hz : 0 ≤ z) (hW : A.In p (z ^ 2)) :
    |z * (A.Qv p (z ^ 2) / 2 ^ 110) - F A.asn z| ≤ ((2 ^ 185 : ℕ) : ℝ) / 2 ^ 256 * z :=
  (Anch.close_of hA hN hp hz hW).trans (mul_le_mul_of_nonneg_right (by rw [ha]; norm_num) hz)

/-- The row `J` of an `x` in the cell `p`, and what holds there. -/
theorem row_factsT {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : Fine A)
    {ok : ℕ → List ℕ → Bool} {cs : List Col} (hT : TabOKc A ok cs)
    (hok : ∀ p w ws, ok p (w :: ws) = true → wsOK A w ws = true) (hl : 1 ≤ cs.length)
    {x : ℝ} {p : ℕ} (hp : p < A.N) (hW : A.In p (x ^ 2)) {J : BitVec 32} (hr : J.toNat = rowOf A.asn p) :
    ∃ w ws, (w :: ws).length = cs.length ∧ ok p (w :: ws) = true ∧
      (cs.map (·.at J)).reverse = (w :: ws).reverse.map SL.word ∧ wsOK A w ws = true ∧
      Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536 ∧
      |x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
      |x * pv (ws.map fun c => val (SL.word c)) (x ^ 2 - val (SL.word w)) - Real.arctan x| * 2 ^ 256 ≤
        rowBF A p w ws * |x| := by
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn (hS.N ▸ hp)
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  have hlen : (rowWs cs (rowOf A.asn p)).length = cs.length := by simp [rowWs]
  have hi : (cs.map (·.at J)).reverse = (rowWs cs (rowOf A.asn p)).reverse.map SL.word := by
    unfold rowWs
    rw [← List.map_reverse, ← List.map_reverse, List.map_map]
    refine List.map_congr_left fun c hc' => ?_
    have := List.all_eq_true.1 hT.1 c (List.mem_reverse.1 hc')
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [col_at (by unfold nR; split_ifs <;> norm_num) this.1.1 this.1.2 this.2 (by rw [hr]; exact r1), hr]
    rfl
  generalize rowWs cs (rowOf A.asn p) = ws at hrow hlen hi
  match ws, hlen, hrow, hi with
  | [], h, _, _ => simp at h; omega
  | w :: cw, hlen, hrow, hi =>
    have hws := hok _ _ _ hrow
    obtain ⟨⟨fw, hwb⟩, -, a1, a2⟩ := ws_spec_of (H0_pos (hA p hp)) (fine_close ha hA hS.le hp) hws hW
    simp only [F, ha, Bool.false_eq_true, ↓reduceIte] at a2
    exact ⟨w, cw, hlen, hrow, hi, hws, fw, hwb, a1, a2⟩

theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ 2 := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_le_four]

/-! ## The kernel -/

/-- **The kernel of `atan`.** -/
theorem ker9T {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : Fine A)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9T A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 2 ^ 8) (h0 : 1 / 2 ^ 27 ≤ |val x|) (hx : val x ^ 2 ≤ xMax false) :
    let vs := SL.run ops9 (inputs false (cols9 T U) x)
    let s := vs.getD 2 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧ 1 / 2 ^ 70 ≤ |val s| ∧
      |val s + val L - Real.arctan (val x)| ≤
        611 / 100 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 60 * |val s| := by
  obtain ⟨p, hp, hW, hr⟩ := red_spec hS fx (by rw [ha]; exact hx)
  obtain ⟨w, ws, hlen, hrow, hi, hws, fw, hwb, a1, a2⟩ := row_factsT hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9T] at h
      | _ :: _ => simp only [rowOK9T, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) hp hW hr
  rw [ha] at hi
  obtain ⟨ft, et⟩ := red_t fx (hx.trans (by simp only [xMax, Bool.false_eq_true, ↓reduceIte]; norm_num)) fw hwb
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2, hws =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  obtain ⟨r1, r2, r3⟩ := run9 w c0 cs x hl9
  dsimp only at r1 r2 r3 ft et a1 a2 ⊢
  rw [show inputs false (cols9 T U) x = _ ++ [x] from congrArg (· ++ [x]) hi, r1]
  set t := ExecFloat.Binary.fma x x (-SL.word w)
  set Tv := val x ^ 2 - val (SL.word w)
  simp only [rowOK9T, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨-, hc0⟩, hB⟩, hrow⟩ := hrow
  have hv : val (SL.word c0) = (num 256 c0 : ℝ) / 2 ^ 256 := by
    simp only [wsOK, Bool.and_eq_true] at hws
    exact (num_val (List.all_eq_true.1 hws.2 c0 (by simp))).2
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL apl _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨hq, hLp⟩, hL⟩, hpe⟩, hpp⟩, hpm⟩ := hrow
  have hρ1 : |val x| / 2 ^ 8 ≤ 1 := (div_le_one (by norm_num)).2 h1
  have G := runAV_good hrun fx ft h1 (by rw [le_div_iff₀ (by norm_num)]; exact le_trans (by norm_num) h0)
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact mul_le_of_le_one_left (by positivity) hρ1) a1 et
  obtain ⟨i4, -, i1⟩ := ideal9 w c0 cs x t Tv hl9
  have G4 := goods_at G (i := 4) rfl
  have G1 := goods_at G (i := 1) rfl
  obtain ⟨fL, HL⟩ := goods_at G (i := 0) rfl
  obtain ⟨G3, -⟩ := goods_at G (i := 3) rfl
  obtain ⟨fs, -⟩ := goods_at G (i := 2) rfl
  rw [i4] at G4
  rw [i1] at G1
  set l := SL.run mid9 (start (w :: c0 :: cs) t x)
  have hx0 := abs_nonneg (val x)
  obtain ⟨fq, eq, bQ⟩ := q_spec hq G4
  obtain ⟨fpl, Hpl⟩ := G1
  have epl := Hpl.e
  have mpl := Hpl.m
  have eL0 := HL.e
  have mL0 := HL.m
  rw [hpe, Nat.cast_zero, zero_mul, SL.S_eq] at epl
  rw [hpp, pow_one, SL.S_eq] at mpl
  rw [hLp, pow_one, SL.S_eq] at eL0 mL0
  set Li := (SL.irun mid9 (start (w :: c0 :: cs) t x) (startI (w :: c0 :: cs) Tv (val x))).getD 0 0
  set s := l.getD 2 (SL.word 0)
  set L := l.getD 0 (SL.word 0)
  set pl := l.getD 1 (SL.word 0)
  set q := l.getD 4 (SL.word 0)
  rw [r3] at G3
  set c := val (SL.word c0)
  have hc : (num 256 c0 : ℝ) = c * 2 ^ 256 := by rw [hv]; field_simp
  have hc1 : 1 / 2 ^ 8 ≤ c := by
    rw [hv, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 248 ≤ (num 256 c0 : ℝ) := by exact_mod_cast hc0
    exact le_trans (by norm_num) this
  -- `s + pl = x·c_0`
  have hpl : val pl = val x * c - val s := by
    have : |val pl - (val x * c - val s)| ≤ 0 :=
      le_of_mul_le_mul_right (epl.trans_eq (zero_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hplb : |val pl| ≤ c * |val x| / 2 ^ 51 := by
    rw [hpl]
    have h2 : (apl.m : ℝ) * 2 ^ 51 ≤ c * 2 ^ 256 * 2 ^ 8 := by rw [← hc]; exact_mod_cast hpm
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at mpl h3 ⊢; linarith only [mpl, h3]
  have hLb : |val L| ≤ c * |val x| / 8 := by
    have h2 : ((aL.m : ℝ) + aL.e) * 8 ≤ c * 2 ^ 256 * 2 ^ 8 := by rw [← hc]; exact_mod_cast hL
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    have k := mul_le_mul_of_nonneg_right (abs_le_of_sub (le_refl |val L - Li|))
      (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at eL0 mL0 h3 k ⊢; linarith only [eL0, mL0, h3, k]
  have hB' : |val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arctan (val x)| ≤
      8 / 10 / 2 ^ 60 * (c * |val x|) := by
    rw [List.map_cons, pv] at a2
    have h2 : (rowBF A p w (c0 :: cs) : ℝ) * (5 * 2 ^ 58) ≤ c * 2 ^ 256 := by rw [← hc]; exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h3 ⊢; linarith only [a2, h3]
  have hxc : |val x * c| = c * |val x| := by
    rw [abs_mul, abs_of_pos (by linarith only [hc1] : 0 < c), mul_comm]
  have hcx0 : 1 / 2 ^ 8 * |val x| ≤ c * |val x| := mul_le_mul_of_nonneg_right hc1 hx0
  have hs1 : c * |val x| ≤ |val s| + c * |val x| / 2 ^ 51 := by
    have := abs_add_le (val s) (val pl)
    rw [show val s + val pl = val x * c by rw [hpl]; ring, hxc] at this
    linarith only [this, hplb]
  have hs2 : |val s| ≤ c * |val x| + c * |val x| / 2 ^ 51 := by
    have := abs_sub (val x * c) (val pl)
    rw [show val x * c - val pl = val s by rw [hpl]; ring, hxc] at this
    linarith only [this, hplb]
  -- the error of `L`
  have eL : |val L - (val (x * t) * val q + val pl)| ≤ u * |val (x * t) * val q + val pl| + η := by
    rw [r2] at fL ⊢
    rw [fma_val fL]; exact roundAt_err _
  have em : |val (x * t) - val x * val t| ≤ u * |val x * val t| + η := by
    rw [mul_val G3]; exact roundAt_err _
  have E := geo_real h1 bQ (weak300 et) (weak300 em) eq (weak300 eL)
  have main : |val s + val L - Real.arctan (val x)| ≤
      611 / 100 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 60 * |val s| := by
    have e : val s + val L - Real.arctan (val x) =
        (val L - (val x * (Tv * pv (cs.map fun c => val (SL.word c)) Tv) + val pl)) +
          (val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arctan (val x)) := by
      rw [hpl]; ring
    have k := abs_add_le (val L - (val x * (Tv * pv (cs.map fun c => val (SL.word c)) Tv) + val pl))
      (val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arctan (val x))
    rw [e]
    linarith only [k, E, hB', hplb, hs1, hcx0, h0]
  -- the sizes
  have hcx3 : c * |val x| ≤ 3 := by
    have k1 := abs_sub (val s + val L) (val L)
    rw [add_sub_cancel_right] at k1
    have k2 := abs_le_of_sub main
    linarith only [k1, k2, main, hLb, hs1, hs2, abs_arctan_le (val x)]
  exact ⟨fs, fL, by linarith only [hs2, hcx3], by linarith only [hLb, hcx3], by linarith only [hs1, hcx0, h0], main⟩

/-! ## The function -/

/-- A function `quickShellF` around a kernel `K` and a slow path `z`, both correctly rounded. -/
theorem cr_shellT {g K z : Binary64 → Binary64} (hg : ∀ x, g x = quickShellF wLoT wHiT (fun _ => K x) z x)
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 2 ^ 8 → 1 / 2 ^ 27 ≤ |val x| → val x ^ 2 ≤ xMax false →
      Fin64 (K x) ∧ val (K x) = Model.roundAt fmt (Real.arctan (val x)))
    (hs : AtanSpec64CR z) : AtanSpec64CR g := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  have sh := fun x => quickShell_ge (lo := wLoT) (hi := wHiT) (Lo := 1 / 2 ^ 27) (Hi := 255)
    (by decide) (by decide) (by decide)
    (by change wordAbs 0x3e40000000000000 = _; unfold wordAbs; norm_num)
    (by change wordAbs 0x406fe00000000000 = _; unfold wordAbs; norm_num) (fun _ => K x) z x
  have hslow : ∀ x : Binary64, (Fin64 x → val x = 0) → g x = z x := by
    intro x hx
    rw [hg]
    refine (sh x).resolve_left fun h => ?_
    have := h.2.1
    rw [hx h.1, abs_zero] at this
    norm_num at this
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · rw [hg]
    rcases sh x with ⟨-, h1, h2, e⟩ | e
    · rw [e]
      refine hk x fx (by norm_num; linarith only [h2]) h1 ?_
      simp only [xMax, Bool.false_eq_true, ↓reduceIte]
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h2.le
      rw [← sq] at this; norm_num at this ⊢; linarith only [this]
    · rw [e]; exact s1 x fx
  · rw [hslow x fun f => absurd f (sp64_nan_not_fin hx)]; exact s2 x hx
  · rw [hslow _ fun f => absurd f (by decide)]; exact s3
  · rw [hslow _ fun f => absurd f (by decide)]; exact s4
  · rw [hslow x fun _ => h0]; exact s5 x fx h0

/-- **`atan`**, given a correctly rounded slow path. -/
theorem crAtan_spec {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : Fine A)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9T A) (cols9 T U)) {slow : Fn1D}
    (hs : AtanSpec64CR slow.run) (cold name : String) :
    AtanSpec64CR (crFn false wLoT wHiT T U slow cold name false).run :=
  cr_shellT (fun x => crFn_run false wLoT wHiT T U slow cold name x false) (fun x fx h1 h0 hx => by
    obtain ⟨f1, f2, b1, b2, b3, e⟩ := ker9T hS ha hA hT fx h1 h0 hx
    exact try_spec false f1 f2 b1 b2 (.inr b3) (by simpa [iS] using e) (hs.1 x fx)) hs

end Mathri.Atan.Geo
