/-
`acosf` on `x·S(x²)` in binary32 (`Mathri.Atan.Geo32.fn`), `S(w) = arcsin(√w)/√w`, with FMA. With `t`,
`q` and `c_0` those of `asinf` (`Mathri.Atan.F32.Geo.Tier`) and `C + Cl` near `π/2`:

* `Out.acos`, faithful (`p0`): `p = x·c_0`, `s = C - p`, `s + fma(-(x·t), q, (((C - s) - p) - pl) + Cl)`,
  `pl` near `x·c_0 - p`;
* `Out.acosLow`: `fma(-x, fma(t, q, c_0), C)`.

`rowOKc`, `rowOKl` check the rows, relatively to `arccos x`, which is small near 1; `acos_spec`,
`acosLow_spec` give the whole function, with a slow path for the other inputs. No axiom.
-/
module

public import Mathri.Atan.F32.Geo.Tier
import Mathri.F32.Decode
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.Real.ArcTiny

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.IR Mathri.F32 Mathri.ArcGeo Mathri.Atan.Geo Mathri.Atan.P1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- A bound of `|x|` on the cell `p`: `(1 + x²)/2`. -/
def rowR (A : Anch) (p : ℕ) : ℚ := (1 + (A.C p + A.H p) / 2 ^ A.S) / 2

/-- The words of a row pass: `s + L` within `arccos x/D` of `arccos x`. -/
def rowOKc (A : Anch) (D : ℕ) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && match polyAb (rowT A p w) (cs.map qn) with
      | some Q =>
        let T := rowT A p w
        let E := eQ T Q.mag Q.e
        let B := rowB A p w (c0 :: cs)
        let R := rowR A p
        decide (0 < qn c0) && decide (T ≤ 2048) && decide (Q.mag + Q.e ≤ 64) &&
          decide (R * qn c0 ≤ 31 / 20) && decide (R * (T * Q.mag + E) ≤ 1) &&
          decide ((R * (E + B) + (R * (T * Q.mag + E) + 1 / 2 ^ 20) / 2 ^ 24 + 1 / 2 ^ 38) * D ≤
            157079 / 100000 - R * (qn c0 + T * Q.mag + B))
      | none => false
  | _ => false

/-- The error of `fma(t, q, c_0)`. -/
def eR (T M e c0 : ℚ) : ℚ :=
  let d := (T / 2 ^ 24 + 1 / 2 ^ 150) * (M + e) + T * e
  d + (c0 + T * M + d) / 2 ^ 24 + 1 / 2 ^ 150

/-- The words of a row pass: `C - x·r` within `arccos x/D` of `arccos x`. -/
def rowOKl (A : Anch) (D : ℕ) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && match polyAb (rowT A p w) (cs.map qn) with
      | some Q =>
        let T := rowT A p w
        let E := eR T Q.mag Q.e (qn c0)
        let B := rowB A p w (c0 :: cs)
        let R := rowR A p
        decide (0 < qn c0) && decide (T ≤ 2048) && decide (Q.mag + Q.e ≤ 64) &&
          decide (qn c0 + T * Q.mag + E ≤ 4) &&
          decide ((R * (E + B) + 1 / 2 ^ 24) * D ≤ 157079 / 100000 - R * (qn c0 + T * Q.mag + B))
      | none => false
  | _ => false

/-- What a cell gives of `x`. -/
private theorem rowR_ge {A : Anch} {p : ℕ} {x : ℝ} (hW : A.In p (x ^ 2)) : |x| ≤ rowR A p := by
  have h1 := (abs_le.1 hW).2
  have h5 : |x| ≤ (1 + x ^ 2) / 2 := by
    have := sq_nonneg (|x| - 1)
    rw [sub_sq, sq_abs] at this
    linarith only [this]
  unfold rowR; push_cast
  have e := add_div (A.C p : ℝ) (A.H p) (2 ^ A.S)
  rw [e]
  linarith only [h1, h5]

/-! ## The constants -/

private theorem hi_spec : Fin32 (word 0x3fc90fdb) ∧ val (word 0x3fc90fdb) = 13176795 / 2 ^ 23 := by
  have := of_decodes (w := 0x3fc90fdb) (q := 13176795 / 2 ^ 23) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem lo_spec : Fin32 (word 0xb33bbd2e) ∧ val (word 0xb33bbd2e) = -12303662 / 2 ^ 48 := by
  have := of_decodes (w := 0xb33bbd2e) (q := -12303662 / 2 ^ 48) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem pi_near : |val (word 0x3fc90fdb) - Real.pi / 2| ≤ 1 / 2 ^ 24 ∧
    |val (word 0x3fc90fdb) + val (word 0xb33bbd2e) - Real.pi / 2| ≤ 1 / 2 ^ 47 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [hi_spec.2, lo_spec.2]
  constructor <;> rw [abs_le] <;> constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-! ## `π/2 - p`, exactly -/

/-- `s = RN(C - p)` and its error. -/
private theorem sub_c {p : Binary32} (fp : Fin32 p) (hp : |val p| ≤ 8 / 5) :
    let s := word 0x3fc90fdb - p
    Fin32 s ∧ Fin32 (word 0x3fc90fdb - s - p) ∧
      val (word 0x3fc90fdb - s - p) = val (word 0x3fc90fdb) - val s - val p ∧
      |val (word 0x3fc90fdb) - val s - val p| ≤ 1 / 2 ^ 22 := by
  intro s
  obtain ⟨fc, vc⟩ := hi_spec
  have big : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have fs : Fin32 s := sub_fin fc fp (by rw [vc, abs_le]; constructor <;> linarith only [p1, p2, big])
  have vs := sub_val fs
  have er := round_err (val (word 0x3fc90fdb) - val p)
  rw [← vs, show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at er
  have hv : |val (word 0x3fc90fdb) - val p| ≤ 33 / 10 := by
    rw [vc, abs_le]; constructor <;> linarith only [p1, p2]
  have er' : |val s - (val (word 0x3fc90fdb) - val p)| ≤ 1 / 2 ^ 22 := by linarith only [er, hv]
  obtain ⟨e1, e2⟩ := abs_le.1 er'
  -- `C - s` is a multiple of `2^-23` below 2, or `C - p` is exact
  have g1 : OnGrid (val (word 0x3fc90fdb) - val s) := by
    by_cases h1 : 1 ≤ |val s|
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fs) 0 (by simpa using h1)
      refine ⟨13176795 - n, -23, ?_, ?_, by norm_num⟩
      · rw [hn, vc]; push_cast; norm_num; ring
      · have : |((13176795 - n : ℤ) : ℝ)| < 2 ^ 24 := by
          have e : ((13176795 - n : ℤ) : ℝ) = (val (word 0x3fc90fdb) - val s) * 2 ^ 23 := by
            rw [hn, vc]; push_cast; norm_num; ring
          rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 23)]
          have : |val (word 0x3fc90fdb) - val s| ≤ 17 / 10 := by
            rw [abs_le]; constructor <;> linarith only [e1, e2, p1, p2]
          linarith only [this]
        rw [← Int.cast_abs] at this; exact_mod_cast this
    · have hs1 := (abs_lt.1 (not_le.1 h1)).2
      have hp1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val p| := by
        refine le_trans ?_ (le_abs_self _)
        rw [vc] at e1; norm_num at e1 ⊢; linarith only [e1, hs1]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fp) (-1) hp1
      have hx : val (word 0x3fc90fdb) - val p = ((2 * 13176795 - n : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
        rw [hn, vc]; push_cast; norm_num; ring
      have hg : OnGrid (val (word 0x3fc90fdb) - val p) := by
        refine ⟨2 * 13176795 - n, -24, hx, ?_, by norm_num⟩
        by_contra hc
        have h2 : (2 ^ 24 : ℝ) ≤ |((2 * 13176795 - n : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hc
        have h3 : 0 ≤ val (word 0x3fc90fdb) - val p ∨ val (word 0x3fc90fdb) - val p < 0 := le_or_gt _ _
        have h4 : |val (word 0x3fc90fdb) - val p| = |((2 * 13176795 - n : ℤ) : ℝ)| * 2 ^ (-24 : ℤ) := by
          rw [hx, abs_mul, abs_of_pos (two_zpow_pos (-24))]
        have h5 : 1 ≤ |val (word 0x3fc90fdb) - val p| := by
          rw [h4, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
          generalize |((2 * 13176795 - n : ℤ) : ℝ)| = q at h2 ⊢
          norm_num at h2 ⊢; linarith only [h2]
        -- then `1 ≤ |s|`, by monotone rounding to the grid point 1
        have g : OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
        have hq : 0 ≤ val (word 0x3fc90fdb) - val p ∨ |val (word 0x3fc90fdb) - val p| < 1 := by
          rcases h3 with h3 | h3
          · exact .inl h3
          · right; rw [abs_of_neg h3, vc]; linarith only [p2]
        rcases hq with hq | hq
        · rw [abs_of_nonneg hq] at h5
          have hr := round_nearest g (val (word 0x3fc90fdb) - val p)
          rw [← vs, abs_of_nonpos (by linarith only [h5] : 1 - (val (word 0x3fc90fdb) - val p) ≤ 0)] at hr
          have := (abs_le.1 hr).1
          linarith only [this, hs1]
        · linarith only [hq, h5]
      have ex : val s = val (word 0x3fc90fdb) - val p := by rw [vs]; exact roundAt_of_onGrid hg
      rw [ex, sub_sub_cancel]; exact onGrid_val fp
  have f1 : Fin32 (word 0x3fc90fdb - s) := sub_fin fc fs (by
    rw [abs_le]; constructor <;> linarith only [e1, e2, p1, p2, big])
  have v1 := sub_exact f1 g1
  have g2 : OnGrid (val (word 0x3fc90fdb - s) - val p) := by
    have := add_err_onGrid (onGrid_val fc) (onGrid_neg (onGrid_val fp))
    rw [← sub_eq_add_neg, ← vs] at this
    rw [v1, sub_right_comm]; exact this
  have f2 : Fin32 (word 0x3fc90fdb - s - p) := sub_fin f1 fp (by
    rw [v1, abs_le]; constructor <;> linarith only [e1, e2, big])
  refine ⟨fs, f2, by rw [sub_exact f2 g2, v1], ?_⟩
  rw [abs_le]; constructor <;> linarith only [e1, e2]

/-- The low part of `C + Cl - x·c`. -/
private theorem low_part {x c : Binary32} (fx : Fin32 x) (fc : Fin32 c) (h : |val x * val c| ≤ 31 / 20) :
    let p := x * c
    let s := word 0x3fc90fdb - p
    let z := (word 0x3fc90fdb - s) - p - ExecFloat.Binary.fma x c (-p) + word 0xb33bbd2e
    Fin32 s ∧ Fin32 z ∧ |val z| ≤ 1 / 2 ^ 21 ∧ |val s| ≤ 4 ∧
      |val s + val z - (val (word 0x3fc90fdb) + val (word 0xb33bbd2e) - val x * val c)| ≤ 1 / 2 ^ 43 := by
  intro p s z
  have hu : u = 1 / 2 ^ 24 := by norm_num [u]
  have hη : η = 1 / 2 ^ 150 := by norm_num [η]
  have big : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have fp : Fin32 p := mul_fin fx fc (by linarith only [h, big])
  have ep := mul_err fp
  rw [hu, hη] at ep
  change |val p - _| ≤ _ at ep
  have ep' : |val x * val c - val p| ≤ 31 / 20 / 2 ^ 24 + 1 / 2 ^ 150 := by
    rw [abs_sub_comm]; linarith only [ep, h]
  have hp : |val p| ≤ 8 / 5 := by
    have := abs_add_le (val p - val x * val c) (val x * val c)
    rw [sub_add_cancel] at this
    linarith only [this, ep, h]
  obtain ⟨fs, fe, ve, he⟩ := sub_c fp hp
  change Fin32 s at fs
  change Fin32 (word 0x3fc90fdb - s - p) at fe
  change val (word 0x3fc90fdb - s - p) = val (word 0x3fc90fdb) - val s - val p at ve
  change |val (word 0x3fc90fdb) - val s - val p| ≤ _ at he
  rw [← ve] at he
  have eq1 : val x * val c + val (-p) = val x * val c - val p := by rw [val_neg fp]; ring
  have fl : Fin32 (ExecFloat.Binary.fma x c (-p)) :=
    fma_fin fx fc (neg_fin fp) (by rw [eq1]; linarith only [ep', big])
  have el := fma_err fl
  rw [eq1, hu, hη] at el
  set e := word 0x3fc90fdb - s - p with hedef
  set l := ExecFloat.Binary.fma x c (-p)
  have hl : |val l| ≤ 1 / 2 ^ 23 := by
    have := abs_add_le (val l - (val x * val c - val p)) (val x * val c - val p)
    rw [sub_add_cancel] at this
    linarith only [this, el, ep']
  have hel : |val e - val l| ≤ 1 / 2 ^ 22 + 1 / 2 ^ 23 := by
    linarith only [abs_sub (val e) (val l), hl, he]
  have f1 : Fin32 (e - l) := sub_fin fe fl (by linarith only [hel, big])
  have v1 := round_err (val e - val l)
  rw [← sub_val f1, hu, hη] at v1
  obtain ⟨fC, vC⟩ := lo_spec
  have hC : |val (word 0xb33bbd2e)| ≤ 47 / 10 / 2 ^ 26 + 1 / 2 ^ 30 := by
    rw [vC, abs_le]; constructor <;> norm_num
  have h1 : |val (e - l)| ≤ 1 / 2 ^ 22 + 1 / 2 ^ 23 + 1 / 2 ^ 40 := by
    have := abs_add_le (val (e - l) - (val e - val l)) (val e - val l)
    rw [sub_add_cancel] at this
    linarith only [this, v1, hel]
  have h2 := abs_add_le (val (e - l)) (val (word 0xb33bbd2e))
  have fz : Fin32 z := add_fin f1 fC (by linarith only [h2, h1, hC, big])
  have v2 := round_err (val (e - l) + val (word 0xb33bbd2e))
  rw [← add_val fz, hu, hη] at v2
  change |val z - _| ≤ _ at v2
  refine ⟨fs, fz, ?_, ?_, ?_⟩
  · have := abs_add_le (val z - (val (e - l) + val (word 0xb33bbd2e))) (val (e - l) + val (word 0xb33bbd2e))
    rw [sub_add_cancel] at this
    linarith only [this, v2, h2, h1, hC]
  · obtain ⟨-, vc⟩ := hi_spec
    rw [ve, vc] at he
    obtain ⟨a1, a2⟩ := abs_le.1 he
    obtain ⟨b1, b2⟩ := abs_le.1 hp
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  · have e3 : val s + val z - (val (word 0x3fc90fdb) + val (word 0xb33bbd2e) - val x * val c) =
        (val z - (val (e - l) + val (word 0xb33bbd2e))) + (val (e - l) - (val e - val l)) -
          (val l - (val x * val c - val p)) := by rw [ve]; ring
    rw [e3]
    have a1 := abs_sub ((val z - (val (e - l) + val (word 0xb33bbd2e))) + (val (e - l) - (val e - val l)))
      (val l - (val x * val c - val p))
    have a2 := abs_add_le (val z - (val (e - l) + val (word 0xb33bbd2e))) (val (e - l) - (val e - val l))
    linarith only [a1, a2, v2, v1, el, ep', hel, h2, h1, hC]

/-! ## The kernels -/

private theorem rowB_nonneg (A : Anch) (p w : ℕ) (cs : List ℕ) : (0 : ℝ) ≤ rowB A p w cs := by
  unfold rowB; push_cast; positivity

private theorem eQ_nonneg {T M e : ℚ} (hT : (0 : ℝ) ≤ T) (hM : (0 : ℝ) ≤ M) (he : (0 : ℝ) ≤ e) :
    (0 : ℝ) ≤ eQ T M e := by
  unfold eQ eM; push_cast; positivity

/-- The kernels end near `arccos x`. -/
def NearS (D : ℕ) (f : ℝ) (y : Binary32) : Prop :=
  ∃ s L : Binary32, y = s + L ∧ Fin32 s ∧ Fin32 L ∧ |val s + val L - f| ≤ 1 / D * f ∧ 0 ≤ f
def NearF (D : ℕ) (f : ℝ) (x y : Binary32) : Prop :=
  ∃ r : Binary32, y = ExecFloat.Binary.fma (-x) r (word 0x3fc90fdb) ∧ Fin32 r ∧
    |val (word 0x3fc90fdb) - val x * val r - f| ≤ 1 / D * f ∧ 1 / 2 ^ 60 ≤ f

/-- The row an input of the fast path reads, and what holds there. -/
private theorem row_facts {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {ok : ℕ → List ℕ → Bool} {T : List (BitVec 32)} {U : Hi}
    (hT : TabOK true ok T U) (hok : ∀ p w c0 ws, ok p (w :: c0 :: ws) = true → wsOK A w (c0 :: ws) = true)
    {x : Binary32} (fx : Fin32 x) (hx : val x ^ 2 ≤ xMax true) (o : Out) :
    ∃ p w c0 cs t, ok p (w :: c0 :: cs) = true ∧
      ker true T U o x = outF o x t (word c0) (polyF (cs.map word) t) ∧
      |val x| ≤ rowR A p ∧ (∀ c ∈ c0 :: cs, numOK 160 c = true) ∧
      ∃ τ : ℝ, Fin32 t ∧ |val t - τ| ≤ u * |τ| + η ∧ |τ| ≤ rowT A p w ∧
        |val x * (val (word c0) + τ * pv (cs.map fun c => val (word c)) τ) - Real.arcsin (val x)| ≤
          rowB A p w (c0 :: cs) * |val x| := by
  obtain ⟨p, hp, hW, hr⟩ := red_spec hS fx (by rw [ha]; exact hx)
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn hp
  rw [ha] at hr r1 r2
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  obtain ⟨w, c0, cs, e, hk⟩ := ker_row hT.1 r1 hr o
  rw [e] at hrow
  have hws := hok _ _ _ _ hrow
  obtain ⟨⟨fw, hwb⟩, hv, a1, a2⟩ := ws_spec hA hS.le (hS.N ▸ hp) hws hW
  have hx1 : val x ^ 2 ≤ 65536 := hx.trans (by simp only [xMax, ↓reduceIte]; norm_num)
  obtain ⟨ft, et⟩ := red_t fx hx1 fw hwb
  refine ⟨p, w, c0, cs, _, hrow, hk, rowR_ge hW, hv, _, ft, et, a1, ?_⟩
  rw [ha] at a2
  exact a2

/-- **The faithful kernel.** -/
theorem ker_acos {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 0 < D) {T : List (BitVec 32)} {U : Hi}
    (hT : TabOK true (rowOKc A D) T U) {x : Binary32} (fx : Fin32 x) (h1 : |val x| ≤ 1)
    (hx : val x ^ 2 ≤ xMax true) : NearS D (Real.arccos (val x)) (ker true T U .acos x) := by
  obtain ⟨p, w, c0, cs, t, hrow, hk, hR, hv, τ, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w c0 ws h => by simp only [rowOKc, Bool.and_eq_true] at h; exact h.1) fx hx .acos
  rw [hk]
  simp only [rowOKc, Bool.and_eq_true] at hrow
  obtain ⟨-, h⟩ := hrow
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Q hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, hTt⟩, hM⟩, hc⟩, h8⟩, hE⟩ := h
  obtain ⟨fc, vc⟩ := qn_val (hv c0 (by simp))
  have hQo := polyAb_ok hQ (fun c hc => hv c (by simp [hc])) ft a1 et
  set P := pv (cs.map fun c => val (word c)) τ
  set qv := polyF (cs.map word) t
  have hB0 := rowB_nonneg A p w (c0 :: cs)
  generalize rowB A p w (c0 :: cs) = B at a2 hE hB0
  generalize rowT A p w = T at *
  generalize rowR A p = R at *
  have hMg := Ab.abs_le hQo
  have hqe := hQo.2.2.2.1
  have hT0 : (0 : ℝ) ≤ T := (abs_nonneg _).trans a1
  have hE0 := eQ_nonneg hT0 ((abs_nonneg _).trans hMg) ((abs_nonneg _).trans hqe)
  generalize Q.mag = M at *
  generalize Q.e = e at *
  have hT' : (T : ℝ) ≤ 2048 := by exact_mod_cast hTt
  have hM' : (M : ℝ) + e ≤ 64 := by exact_mod_cast hM
  obtain ⟨fm, k⟩ := mq_err fx (h1.trans (by norm_num)) ft hT' a1 et hMg hqe hM'
  generalize eQ T M e = E at *
  have hc0 : (0 : ℝ) < qn c0 := by exact_mod_cast h0
  have hc' : (R : ℝ) * qn c0 ≤ 31 / 20 := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
  have h8' : (R : ℝ) * (T * M + E) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h8; push_cast at this; exact this
  have hE' : ((R : ℝ) * (E + B) + (R * (T * M + E) + 1 / 2 ^ 20) / 2 ^ 24 + 1 / 2 ^ 38) * D ≤
      157079 / 100000 - R * (qn c0 + T * M + B) := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this; exact this
  have hX := abs_nonneg (val x)
  have hxc : |val x * val (word c0)| ≤ 31 / 20 := by
    rw [abs_mul, vc, abs_of_pos hc0]
    exact (mul_le_mul_of_nonneg_right hR hc0.le).trans hc'
  obtain ⟨fs, fz, hz, hs4, hsz⟩ := low_part fx fc hxc
  unfold outF
  dsimp only
  set s := word 0x3fc90fdb - x * word c0
  set z := (word 0x3fc90fdb - s) - x * word c0 - ExecFloat.Binary.fma x (word c0) (-(x * word c0)) +
    word 0xb33bbd2e
  rw [vc] at a2 hsz
  generalize (qn c0 : ℝ) = c at *
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hTM : 0 ≤ (T : ℝ) * M := mul_nonneg hT0 ((abs_nonneg _).trans hMg)
  have i1 : |val x * τ * P| ≤ R * (T * M) := by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul hR (mul_le_mul a1 hMg (abs_nonneg _) hT0) (by positivity) (hX.trans hR)
  have k' : |val (x * t) * val qv - val x * τ * P| ≤ R * E + 1 / 2 ^ 144 := by
    linarith only [k, mul_le_mul_of_nonneg_right hR hE0]
  have a3 : |val x * (c + τ * P) - Real.arcsin (val x)| ≤ R * B := by
    linarith only [a2, mul_le_mul_of_nonneg_right hR hB0]
  have i2 : |val (x * t) * val qv| ≤ R * (T * M + E) + 1 / 2 ^ 144 := by
    have := abs_add_le (val (x * t) * val qv - val x * τ * P) (val x * τ * P)
    rw [sub_add_cancel] at this
    linarith only [this, k', i1]
  have e1 : val (-(x * t)) * val qv + val z = val z - val (x * t) * val qv := by rw [val_neg fm]; ring
  have i3 := abs_sub (val z) (val (x * t) * val qv)
  have big : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have fL : Fin32 (ExecFloat.Binary.fma (-(x * t)) qv z) :=
    fma_fin (neg_fin fm) hQo.1 fz (by rw [e1]; linarith only [i3, i2, hz, h8', big])
  have l1 := fma_err fL
  rw [e1, show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at l1
  set L := ExecFloat.Binary.fma (-(x * t)) qv z
  have pn := pi_near.2
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  have hf0 := Real.arccos_nonneg (val x)
  set f := Real.arccos (val x)
  set C := val (word 0x3fc90fdb) + val (word 0xb33bbd2e)
  have key : |val s + val L - f| ≤ R * (E + B) + (R * (T * M + E) + 1 / 2 ^ 20) / 2 ^ 24 + 1 / 2 ^ 38 := by
    have e2 : val s + val L - f = (val L - (val z - val (x * t) * val qv)) +
        (val s + val z - (C - val x * c)) + (C - Real.pi / 2) -
        (val (x * t) * val qv - val x * τ * P) - (val x * (c + τ * P) - Real.arcsin (val x)) := by
      rw [hf]; ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    have b1 := abs_sub ((val L - (val z - val (x * t) * val qv)) +
        (val s + val z - (C - val x * c)) + (C - Real.pi / 2)) (val (x * t) * val qv - val x * τ * P)
    have b2 := abs_add_le ((val L - (val z - val (x * t) * val qv)) +
        (val s + val z - (C - val x * c))) (C - Real.pi / 2)
    have b3 := abs_add_le (val L - (val z - val (x * t) * val qv)) (val s + val z - (C - val x * c))
    linarith only [b1, b2, b3, l1, hsz, pn, k', a3, i2, i3, hz]
  have low : (157079 / 100000 : ℝ) - R * (c + T * M + B) ≤ f := by
    have b1 := abs_sub (val x * (c + τ * P)) (val x * (c + τ * P) - Real.arcsin (val x))
    rw [sub_sub_cancel] at b1
    have b2 := abs_add_le (val x * c) (val x * τ * P)
    rw [show val x * c + val x * τ * P = val x * (c + τ * P) by ring] at b2
    have b3 : |val x * c| ≤ R * c := by
      rw [abs_mul, abs_of_pos hc0]; exact mul_le_mul_of_nonneg_right hR hc0.le
    have b4 := le_abs_self (Real.arcsin (val x))
    have b5 := Real.pi_gt_d6
    rw [hf]
    linarith only [b1, b2, b3, b4, b5, i1, a3]
  refine ⟨s, L, rfl, fs, fL, ?_, hf0⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hD']
  exact (mul_le_mul_of_nonneg_right key hD'.le).trans (hE'.trans low)

/-- **The kernel of the lower tiers.** -/
theorem ker_acosLow {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} (hD : 0 < D) {T : List (BitVec 32)} {U : Hi}
    (hT : TabOK true (rowOKl A D) T U) {x : Binary32} (fx : Fin32 x)
    (hx : val x ^ 2 ≤ xMax true) : NearF D (Real.arccos (val x)) x (ker true T U .acosLow x) := by
  obtain ⟨p, w, c0, cs, t, hrow, hk, hR, hv, τ, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w c0 ws h => by simp only [rowOKl, Bool.and_eq_true] at h; exact h.1) fx hx .acosLow
  rw [hk]
  simp only [rowOKl, Bool.and_eq_true] at hrow
  obtain ⟨-, h⟩ := hrow
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Q hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, hTt⟩, hM⟩, h8⟩, hE⟩ := h
  obtain ⟨fc, vc⟩ := qn_val (hv c0 (by simp))
  have hQo := polyAb_ok hQ (fun c hc => hv c (by simp [hc])) ft a1 et
  set P := pv (cs.map fun c => val (word c)) τ
  set qv := polyF (cs.map word) t
  have hB0 := rowB_nonneg A p w (c0 :: cs)
  generalize rowB A p w (c0 :: cs) = B at a2 hE hB0
  generalize rowT A p w = T at *
  generalize rowR A p = R at *
  have hMg := Ab.abs_le hQo
  have hqe := hQo.2.2.2.1
  generalize Q.mag = M at *
  generalize Q.e = e at *
  have hT' : (T : ℝ) ≤ 2048 := by exact_mod_cast hTt
  have hM' : (M : ℝ) + e ≤ 64 := by exact_mod_cast hM
  have hT0 : (0 : ℝ) ≤ T := (abs_nonneg _).trans a1
  have hM0 : (0 : ℝ) ≤ M := (abs_nonneg _).trans hMg
  have he0 : (0 : ℝ) ≤ e := (abs_nonneg _).trans hqe
  have hc0 : (0 : ℝ) < qn c0 := by exact_mod_cast h0
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((T : ℝ) / 2 ^ 24 + 1 / 2 ^ 150) * (M + e) + T * e := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = d + (qn c0 + T * M + d) / 2 ^ 24 + 1 / 2 ^ 150 := ⟨_, rfl⟩
  have hEc : ((eR T M e (qn c0) : ℚ) : ℝ) = E := by rw [hEd, hd]; unfold eR; push_cast; ring
  have h8' : (qn c0 : ℝ) + T * M + E ≤ 4 := by
    have := (Rat.cast_le (K := ℝ)).2 h8; push_cast at this; rwa [hEc] at this
  have hE' : ((R : ℝ) * (E + B) + 1 / 2 ^ 24) * D ≤ 157079 / 100000 - R * (qn c0 + T * M + B) := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this; rwa [hEc] at this
  have hX := abs_nonneg (val x)
  rw [vc] at a2
  -- `r = fma(t, q, c_0)`
  have hTM : 0 ≤ (T : ℝ) * M := mul_nonneg hT0 hM0
  have hE0 : 0 ≤ E := by rw [hEd]; positivity
  have i0 : |τ * P| ≤ T * M := by rw [abs_mul]; exact mul_le_mul a1 hMg (abs_nonneg _) hT0
  have i1 : |val t * val qv - τ * P| ≤ d := by
    have e1 : val t * val qv - τ * P = (val t - τ) * val qv + τ * (val qv - P) := by ring
    have b1 : |val t - τ| ≤ T / 2 ^ 24 + 1 / 2 ^ 150 := by
      rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at et
      linarith only [et, a1]
    have b2 : |val qv| ≤ M + e := by
      have := abs_add_le (val qv - P) P
      rw [sub_add_cancel] at this
      linarith only [this, hqe, hMg]
    rw [e1, hd]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul a1 hqe (abs_nonneg _) hT0
  have i2 : |val t * val qv + val (word c0)| ≤ qn c0 + T * M + d := by
    have b1 := abs_add_le (val t * val qv - τ * P) (τ * P)
    rw [sub_add_cancel] at b1
    have b2 := abs_add_le (val t * val qv) (val (word c0))
    rw [vc, abs_of_pos hc0] at b2
    rw [vc]; linarith only [b1, b2, i1, i0]
  have big : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have hdE : d ≤ E := by
    rw [hEd]
    have : 0 ≤ ((qn c0 : ℝ) + T * M + d) / 2 ^ 24 + 1 / 2 ^ 150 := by positivity
    linarith only [this]
  have fr : Fin32 (ExecFloat.Binary.fma t qv (word c0)) := fma_fin ft hQo.1 fc (by
    linarith only [i2, h8', hdE, big])
  have r1 := fma_err fr
  rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at r1
  unfold outF
  dsimp only
  set r := ExecFloat.Binary.fma t qv (word c0)
  have r2 : |val r - (qn c0 + τ * P)| ≤ E := by
    have b := abs_sub_le (val r) (val t * val qv + val (word c0)) (qn c0 + τ * P)
    have e1 : val t * val qv + val (word c0) - (qn c0 + τ * P) = val t * val qv - τ * P := by rw [vc]; ring
    rw [e1] at b
    rw [hEd]; linarith only [b, r1, i1, i2]
  clear r1 i2 i1 hEc hd hEd h8 hE
  generalize (qn c0 : ℝ) = c at *
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have pn := pi_near.1
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  set f := Real.arccos (val x)
  set C := val (word 0x3fc90fdb)
  have a3 : |val x * (c + τ * P) - Real.arcsin (val x)| ≤ R * B := by
    linarith only [a2, mul_le_mul_of_nonneg_right hR hB0]
  have k : |C - val x * val r - f| ≤ R * (E + B) + 1 / 2 ^ 24 := by
    have e2 : C - val x * val r - f = (C - Real.pi / 2) - val x * (val r - (c + τ * P)) -
        (val x * (c + τ * P) - Real.arcsin (val x)) := by rw [hf]; ring
    rw [e2]
    have b1 := abs_sub ((C - Real.pi / 2) - val x * (val r - (c + τ * P)))
      (val x * (c + τ * P) - Real.arcsin (val x))
    have b2 := abs_sub (C - Real.pi / 2) (val x * (val r - (c + τ * P)))
    have b3 : |val x * (val r - (c + τ * P))| ≤ R * E := by
      rw [abs_mul]; exact mul_le_mul hR r2 (abs_nonneg _) (hX.trans hR)
    linarith only [b1, b2, b3, pn, a3]
  have low : (157079 / 100000 : ℝ) - R * (c + T * M + B) ≤ f := by
    have b1 := abs_sub (val x * (c + τ * P)) (val x * (c + τ * P) - Real.arcsin (val x))
    rw [sub_sub_cancel] at b1
    have b2 : |val x * (c + τ * P)| ≤ R * (c + T * M) := by
      rw [abs_mul]
      have := abs_add_le c (τ * P)
      rw [abs_of_pos hc0] at this
      exact mul_le_mul hR (by linarith only [this, i0]) (abs_nonneg _) (hX.trans hR)
    have b4 := le_abs_self (Real.arcsin (val x))
    have b5 := Real.pi_gt_d6
    rw [hf]
    linarith only [b1, b2, b4, b5, a3]
  have key := (mul_le_mul_of_nonneg_right k hD'.le).trans (hE'.trans low)
  refine ⟨r, rfl, fr, by rwa [one_div, inv_mul_eq_div, le_div_iff₀ hD'], ?_⟩
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have g0 : 0 ≤ (R : ℝ) * (E + B) := mul_nonneg (hX.trans hR) (add_nonneg hE0 hB0)
  have g1 := mul_le_mul_of_nonneg_left hD1 (by linarith only [g0] : (0 : ℝ) ≤ R * (E + B) + 1 / 2 ^ 24)
  have g2 := hE'.trans low
  linarith only [g0, g1, g2]

/-! ## The last rounding -/

private theorem f_le (x : ℝ) : Real.arccos x ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four

private theorem big4 : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num

theorem NearS.faithful {D : ℕ} (hD : 2 ^ 25 ≤ D) {f : ℝ} {y : Binary32} (h : NearS D f y) (hf : f ≤ 4) :
    Fin32 y ∧ |val y - f| ≤ ulp f := by
  obtain ⟨s, L, rfl, fs, fL, h1, h0⟩ := h
  have hD0 : (2 ^ 25 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / 2 ^ 25 := one_div_le_one_div_of_le (by positivity) hD0
  have k := h1.trans (mul_le_mul_of_nonneg_right hD1 h0)
  have ff : Fin32 (s + L) := add_fin fs fL (by
    have := abs_sub_abs_le_abs_sub (val s + val L) f
    rw [abs_of_nonneg h0] at this
    linarith only [this, k, hf, h0, big4])
  refine ⟨ff, ?_⟩
  rw [add_val ff]
  refine Mathri.F32.faithful (k.trans ?_)
  have g := ulp_ge f
  rw [abs_of_nonneg h0] at g
  linarith only [g]

theorem NearF.within {D : ℕ} (hD : 0 < D) {p : ℕ} (hp : 2 ^ 24 / (D : ℝ) + 3 ≤ 2 ^ p) {f : ℝ}
    {x y : Binary32} (h : NearF D f x y) (fx : Fin32 x) (hf : f ≤ 4) :
    Fin32 y ∧ |val y - f| ≤ 2 ^ (p : ℤ) * ulp f := by
  obtain ⟨r, rfl, fr, h1, h0⟩ := h
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) h0
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : 1 / (D : ℝ) ≤ 1 := (div_le_one (by linarith only [hD1])).2 hD1
  have k := h1.trans (mul_le_of_le_one_left hf0.le hd)
  have e : val (-x) * val r + val (word 0x3fc90fdb) = val (word 0x3fc90fdb) - val x * val r := by
    rw [val_neg fx]; ring
  have hV := abs_sub_abs_le_abs_sub (val (word 0x3fc90fdb) - val x * val r) f
  rw [abs_of_nonneg hf0.le] at hV
  have ff : Fin32 (ExecFloat.Binary.fma (-x) r (word 0x3fc90fdb)) :=
    fma_fin (neg_fin fx) fr hi_spec.1 (by rw [e]; linarith only [hV, k, hf, big4])
  refine ⟨ff, ?_⟩
  rw [fma_val ff, e]
  set V := val (word 0x3fc90fdb) - val x * val r
  have er := round_err V
  rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at er
  have g := ulp_ge f
  rw [abs_of_nonneg hf0.le] at g
  have k2 := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24 * f)
  have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have e3 : (2 ^ 24 / (D : ℝ) + 3) * (1 / 2 ^ 24 * f) = 1 / D * f + 3 / 2 ^ 24 * f := by field_simp
  rw [e3] at k2
  rw [zpow_natCast]
  have t := abs_add_le (Model.roundAt fmt V - V) (V - f)
  rw [sub_add_sub_cancel] at t
  linarith only [t, er, h1, k2, k3, hV, k, h0]

/-! ## The function -/

/-- `2^-26`. -/
def wLoC : BitVec 32 := 0x32800000#32

/-- `arccos x` rounds to `RN(π/2)` for a small `x`. -/
private theorem tiny_acos {p : ℤ} (hp : 0 ≤ p) {slow : Fn1} (hs : AcosSpec32 slow.run p) :
    AcosSpec32 (restF wLoC (.f32 0x3fc90fdb) slow) p := by
  obtain ⟨s1, s2⟩ := hs
  have ho := fun x => restF_eq (lo := wLoC) (by decide) (by decide) (.f32 0x3fc90fdb) slow x
  have wa : wordAbs32 wLoC.toNat = 1 / 2 ^ 26 := by
    change wordAbs32 0x32800000 = _; unfold wordAbs32; norm_num
  refine ⟨fun x fx hx1 => ?_, fun x hx => ?_⟩
  · rcases ho x with ⟨-, h, e⟩ | e
    · rw [wa] at h
      rw [e]
      refine ⟨hi_spec.1, ulp_weaken hp ?_⟩
      change |val (word 0x3fc90fdb) - _| ≤ _
      have c1 := pi_near.1
      have a := Mathri.Real.arcsin_sub_le (t := val x) (h.trans (by norm_num))
      have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
      have h4 : |val x| ^ 3 ≤ |val x| * (1 / 2 ^ 26) := by
        have h5 : |val x| ^ 2 ≤ 1 / 2 ^ 26 := by
          have := pow_le_pow_left₀ (abs_nonneg (val x)) h.le 2
          norm_num at this ⊢; linarith only [this]
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      have g := ulp_ge_pow (E := 0) (v := Real.arccos (val x)) (by
        rw [zpow_zero, abs_of_nonneg (Real.arccos_nonneg _), hf]
        have := (abs_le.1 a).2
        have := Real.pi_gt_three
        have := le_abs_self (val x)
        norm_num at h h4
        linarith only [‹Real.arcsin (val x) - val x ≤ _›, h4, ‹3 < Real.pi›, ‹val x ≤ |val x|›, h])
      have t1 := abs_add_le (val (word 0x3fc90fdb) - Real.pi / 2)
        (Real.arcsin (val x) - val x + val x)
      have t2 := abs_add_le (Real.arcsin (val x) - val x) (val x)
      rw [zpow_zero, one_mul, hf]
      rw [hf] at g
      rw [show val (word 0x3fc90fdb) - (Real.pi / 2 - Real.arcsin (val x)) =
        val (word 0x3fc90fdb) - Real.pi / 2 + (Real.arcsin (val x) - val x + val x) by ring]
      norm_num at g h h4 c1
      linarith only [t1, t2, a, h, h4, c1, g]
    · rw [e]; exact s1 x fx hx1
  · rw [(ho x).resolve_left fun h => hx ⟨h.1, by
      have := h.2.1; rw [wa] at this; norm_num at this; linarith only [this]⟩]
    exact s2 x hx

/-- The whole function around a kernel. -/
private theorem acos_shell {T : List (BitVec 32)} {U : Hi} {o : Out} {p : ℤ}
    (hp : 0 ≤ p)
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 → val x ^ 2 ≤ xMax true →
      Fin32 (ker true T U o x) ∧
        |val (ker true T U o x) - Real.arccos (val x)| ≤ 2 ^ p * ulp (Real.arccos (val x)))
    {slow : Fn1} (hs : AcosSpec32 slow.run p) (cold name : String) :
    AcosSpec32 (fn wLoC wHiS true T U o (.f32 0x3fc90fdb) slow cold name).run p := by
  obtain ⟨s1, s2⟩ := tiny_acos hp hs
  have hr := fun x => fn_run wLoC wHiS true T U o (.f32 0x3fc90fdb) slow cold name x
  have sh := fun x => shell (lo := wLoC) (hi := wHiS) (by decide) x
  have hv : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f7f7000 →
      Fin32 x ∧ |val x| < 4087 / 4096 := fun x h => by
    have fx : Fin32 x := fin_of_magword (by omega)
    exact ⟨fx, wa_hiS ▸ (word_cmp32 fx (by norm_num)).1 h⟩
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩
  · rw [hr]
    split_ifs with h
    · obtain ⟨-, h2⟩ := hv x ((sh x).1 h).2
      exact hk x fx h1 (sq_le h2 (by simp only [xMax, ↓reduceIte]; norm_num))
    · exact s1 x fx h1
  · rw [hr, ite_eq_right fun h => ?_]
    · exact s2 x hx
    · obtain ⟨fx, h2⟩ := hv x ((sh x).1 h).2
      exact hx ⟨fx, by linarith only [h2]⟩

/-- **`acosf_p0`.** -/
theorem acos_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 2 ^ 25 ≤ D) {T : List (BitVec 32)} {U : Hi}
    (hT : TabOK true (rowOKc A D) T U) {slow : Fn1} (hs : AcosSpec32 slow.run 0) (cold name : String) :
    AcosSpec32 (fn wLoC wHiS true T U .acos (.f32 0x3fc90fdb) slow cold name).run 0 :=
  acos_shell le_rfl (fun x fx h1 hx => by
    rw [zpow_zero, one_mul]
    exact (ker_acos hS ha hA (lt_of_lt_of_le (by norm_num) hD) hT fx h1 hx).faithful hD (f_le _)) hs _ _

/-- **The lower tiers of `acosf`.** -/
theorem acosLow_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D p : ℕ} (hD : 0 < D) (hp : 2 ^ 24 / (D : ℝ) + 3 ≤ 2 ^ p) {T : List (BitVec 32)}
    {U : Hi} (hT : TabOK true (rowOKl A D) T U) {slow : Fn1}
    (hs : AcosSpec32 slow.run p) (cold name : String) :
    AcosSpec32 (fn wLoC wHiS true T U .acosLow (.f32 0x3fc90fdb) slow cold name).run p :=
  acos_shell (by positivity) (fun x fx _ hx =>
    (ker_acosLow hS ha hA hD hT fx hx).within hD hp fx (f_le _)) hs _ _

end Mathri.Atan.Geo32
