/-
The accuracy of one row of the binary64 programs on `x·S(x²)` (`Mathri.Atan.Geo.ker`), by computation:
the polynomial by `Mathri.Atan.Geo.apxB`, the rounding errors by `Mathri.IR.SL.absRun`.

The operations after `t = fma(x, x, -w)` are data (`mid`): `rowOK` checks them for `y = x·c_0 + L`,
`L` the last value, relatively to `x·c_0` (`atan`, `asin`), and `rowOKc` for `s + L` near
`π/2 - arcsin x` (`acos`).
-/
module

public import Mathri.Atan.Geo.Poly
public import Mathri.IR.SL.Sound
public import Mathri.Atan.F32.CR.Row.Check
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.ArcGeo FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## Words as integers -/

/-- `2^Z` times the number of the word `w`. -/
def num (Z w : ℕ) : ℤ :=
  let n := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 + Z - 1075)
  if w < 2 ^ 63 then .ofNat n else -.ofNat n

/-- What `num` needs: a normal number that is a multiple of `2^-Z`. -/
def numOK (Z w : ℕ) : Bool :=
  decide (w < 2 ^ 64) && decide (0 < w / 2 ^ 52 % 2048) && decide (1075 ≤ w / 2 ^ 52 % 2048 + Z) &&
    decide (w / 2 ^ 52 % 2048 < 2047)

theorem num_val {Z w : ℕ} (h : numOK Z w = true) :
    Fin64 (SL.word w) ∧ val (SL.word w) = (num Z w : ℝ) / 2 ^ Z := by
  simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := h
  obtain ⟨f, v⟩ := val_ofNatBits_normal (decide (2 ^ 63 ≤ w)) (w / 2 ^ 52 % 2048) (w % 2 ^ 52)
    h0 h3 (Nat.mod_lt _ (by norm_num))
  have e : (if decide (2 ^ 63 ≤ w) = true then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 +
      w % 2 ^ 52 = w := by
    by_cases hs : 2 ^ 63 ≤ w
    · rw [ite_eq_left (by simpa using hs)]; omega
    · rw [ite_eq_right (by simpa using hs)]; omega
  rw [e] at f v
  refine ⟨f, ?_⟩
  have hp : (2 : ℝ) ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) * 2 ^ Z =
      2 ^ (w / 2 ^ 52 % 2048 + Z - 1075) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  rw [eq_div_iff (by positivity)]
  unfold SL.word num
  rw [v, mul_assoc, hp]
  generalize w / 2 ^ 52 % 2048 + Z - 1075 = q
  dsimp only
  have hc : ∀ n : ℕ, ((Int.ofNat n : ℤ) : ℝ) = n := fun n => by
    rw [Int.ofNat_eq_natCast]; exact Int.cast_natCast n
  by_cases hs : w < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_right (by simpa using hs), hc, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]; ring
  · rw [ite_eq_right hs, ite_eq_left (by simpa using hs), Int.cast_neg, hc, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]; ring

/-! ## The bounds the analysis starts from -/

/-- `x`, `|x| = 2^k·ρ`. -/
def avX (k : ℕ) : SL.AV := { m := 2 ^ (256 + k), l := 2 ^ (256 + k), e := 0, p := 1, g := 1074 }

/-- `t = RN(x² - w)`, `|x² - w| ≤ T·2^-256`. -/
def avT (T : ℕ) : SL.AV := { m := T, l := 0, e := T >>> 53 + 1, p := 0, g := 1074 }

/-- `ρ ≤ R·2^-256`. -/
def cfgR (R : ℕ) : SL.Cfg := { R, L := 60 }

/-- The words' bounds, the latest first. -/
def avWs : List ℕ → Option (List SL.AV)
  | [] => some []
  | w :: ws => (SL.cst w).bind fun a => (avWs ws).map (a :: ·)

theorem goods_ws {ρ : ℝ} {x : Binary64} {k : ℕ} (hx : (avX k).Good ρ x (val x)) : ∀ {ws : List ℕ}
    {as : List SL.AV}, avWs ws = some as →
      SL.Goods ρ (as ++ [avX k]) (ws.map SL.word ++ [x]) (ws.map (fun w => val (SL.word w)) ++ [val x])
  | [], as, h => by
    obtain rfl := Option.some.inj h; exact ⟨hx, trivial⟩
  | w :: ws, as, h => by
    simp only [avWs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_ws hx hb⟩

/-- A bound of a list, by its index. -/
theorem goods_at {ρ : ℝ} {a : SL.AV} : ∀ {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ},
    SL.Goods ρ as xs Xs → ∀ {i : ℕ}, as[i]? = some a →
      a.Good ρ (xs.getD i (SL.word 0)) (Xs.getD i 0)
  | _ :: _, _ :: _, _ :: _, h, 0, hi => by
    obtain rfl := Option.some.inj hi; exact h.1
  | _ :: _, _ :: _, _ :: _, h, i + 1, hi => goods_at (i := i) h.2 hi
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _ => h.elim

/-- `mid` on the row `ws` (`w, c_0, …`). -/
def runAV (R k T : ℕ) (mid : List SL.Op) (ws : List ℕ) : Option (List SL.AV) :=
  (avWs ws.reverse).bind fun as => Row.forceAVs (avT T :: (as ++ [avX k])) (Row.absRunF (cfgR R) mid)

/-- What the operations start from. -/
def start (ws : List ℕ) (t x : Binary64) : List Binary64 := t :: ((ws.reverse.map SL.word) ++ [x])
noncomputable def startI (ws : List ℕ) (t x : ℝ) : List ℝ :=
  t :: ((ws.reverse.map fun w => val (SL.word w)) ++ [x])

/-- `2^-60 ≤ ρ` or so: `x` is not tiny. -/
theorem runAV_good {R k T : ℕ} {mid : List SL.Op} {ws : List ℕ} {as : List SL.AV}
    (h : runAV R k T mid ws = some as) {x t : Binary64} (fx : Fin64 x) (ft : Fin64 t)
    (hx1 : |val x| ≤ 2 ^ k) (hx0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k) (hR : |val x| / 2 ^ k * 2 ^ 256 ≤ R)
    {τ : ℝ} (hτ : |τ| * 2 ^ 256 ≤ T) (ht : |val t - τ| ≤ u * |τ| + η) :
    SL.Goods (|val x| / 2 ^ k) as (SL.run mid (start ws t x)) (SL.irun mid (start ws t x) (startI ws τ (val x))) := by
  simp only [runAV, Row.forceAVs_eq, Row.absRunF_eq, Option.bind_eq_some_iff] at h
  obtain ⟨bs, hb, h⟩ := h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hSe := SL.S_eq
  have hX : (avX k).Good (|val x| / 2 ^ k) x (val x) := by
    refine ⟨fx, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avX])⟩⟩
    · simp only [avX, pow_one]; rw [hSe]; push_cast; rw [pow_add]
      exact le_of_eq (by field_simp)
    · simp only [avX, pow_one]; rw [hSe]; push_cast; rw [pow_add]
      exact le_of_eq (by field_simp)
    · simp [avX]
  have hT : (avT T).Good (|val x| / 2 ^ k) t τ := by
    refine ⟨ft, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avT])⟩⟩
    · simp only [avT, pow_zero, mul_one]; rw [hSe]; exact hτ
    · simp only [avT, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
    · simp only [avT, pow_zero, mul_one]
      rw [hSe]
      have h1 := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((T >>> 53 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
      have h2 : (T : ℝ) + 1 ≤ r * 2 ^ 53 := by
        have : T + 1 ≤ (T >>> 53 + 1) * 2 ^ 53 := by
          rw [Nat.shiftRight_eq_div_pow]; omega
        rw [hr]; exact_mod_cast this
      have hu : u = 1 / 2 ^ 53 := by norm_num [u]
      have hη : η * 2 ^ 256 ≤ 1 / 2 ^ 53 := by
        have : η ≤ 1 / 2 ^ 309 := by unfold η; norm_num
        calc η * 2 ^ 256 ≤ 1 / 2 ^ 309 * 2 ^ 256 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 / 2 ^ 53 := by norm_num
      rw [← hr]
      rw [hu] at h1
      linarith only [h1, hτ, h2, hη]
  have ok : (cfgR R).Ok (|val x| / 2 ^ k) := by
    refine ⟨by positivity, (div_le_one hk).2 hx1, by rw [hSe]; exact hR, .inr ?_⟩
    simp only [cfgR]
    have := mul_le_mul_of_nonneg_right hx0 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    norm_num at this ⊢; exact this
  have hG : SL.Goods (|val x| / 2 ^ k) (avT T :: (bs ++ [avX k])) (start ws t x) (startI ws τ (val x)) :=
    ⟨hT, goods_ws hX hb⟩
  exact SL.absRun_good ok mid hG h

/-! ## `atan` and `asin` -/

/-- What every check of a row asks of its words, and `w`. -/
def wsOK (A : Anch) (w : ℕ) (cs : List ℕ) : Bool :=
  decide (A.S ≤ 64) && numOK 64 w && decide (|num 64 w| ≤ 2 ^ 80) && cs.all (numOK 256)

/-- The bound of the polynomial of a row. -/
def rowB (A : Anch) (p w : ℕ) (cs : List ℕ) : ℕ := apxB A p (num 64 w) (cs.map (num 256)) + 2 ^ 191

/-- What the words of a row give, `Σ c_k·t^k` against the function, up to the distance `d·2^-256` of the
certified polynomial. -/
theorem ws_spec_of {A : Anch} {p d : ℕ} (hH0 : 0 < A.H0 p)
    (hc : ∀ z : ℝ, 0 ≤ z → A.In p (z ^ 2) → |z * (A.Qv p (z ^ 2) / 2 ^ 110) - F A.asn z| ≤ d / 2 ^ 256 * z)
    {w : ℕ} {cs : List ℕ} (h : wsOK A w cs = true) {x : ℝ} (hW : A.In p (x ^ 2)) :
    (Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536) ∧
    (∀ c ∈ cs, Fin64 (SL.word c) ∧ val (SL.word c) = (num 256 c : ℝ) / 2 ^ 256) ∧
    |x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
    |x * pv (cs.map fun c => val (SL.word c)) (x ^ 2 - val (SL.word w)) - F A.asn x| * 2 ^ 256 ≤
      ((apxB A p (num 64 w) (cs.map (num 256)) + d : ℕ) : ℝ) * |x| := by
  simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hS, hw⟩, hwb⟩, hcs⟩ := h
  obtain ⟨fw, vw⟩ := num_val hw
  have hv : ∀ c ∈ cs, Fin64 (SL.word c) ∧ val (SL.word c) = (num 256 c : ℝ) / 2 ^ 256 :=
    fun c hc => num_val (List.all_eq_true.1 hcs c hc)
  obtain ⟨a1, a2⟩ := apx_spec_of hH0 hc (m := num 64 w) (cs := cs.map (num 256)) hS hW
  refine ⟨⟨fw, ?_⟩, hv, by rw [vw]; exact a1, ?_⟩
  · rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
    have : |(num 64 w : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hwb
    norm_num at this ⊢; exact this
  · rw [vw]
    rw [List.map_map] at a2
    rw [List.map_congr_left fun c hc => (hv c hc).2]
    refine (mul_le_mul_of_nonneg_right a2 (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp

/-- What the words of a row give: `Σ c_k·t^k` against the function. -/
theorem ws_spec {A : Anch} (hA : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {p : ℕ} (hp : p < A.N)
    {w : ℕ} {cs : List ℕ} (h : wsOK A w cs = true) {x : ℝ} (hW : A.In p (x ^ 2)) :
    (Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536) ∧
    (∀ c ∈ cs, Fin64 (SL.word c) ∧ val (SL.word c) = (num 256 c : ℝ) / 2 ^ 256) ∧
    |x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
    |x * pv (cs.map fun c => val (SL.word c)) (x ^ 2 - val (SL.word w)) - F A.asn x| * 2 ^ 256 ≤
      rowB A p w cs * |x| :=
  ws_spec_of (d := 2 ^ 191) (H0_pos (hA p hp)) (fun _ hz hz' => (Anch.close hA hN hp hz hz').trans
    (mul_le_mul_of_nonneg_right (by norm_num) hz)) h hW

/-- The words of a row pass: all errors of `x·c_0 + L` within `x·c_0/D`. -/
def rowOK (A : Anch) (k : ℕ) (mid : List SL.Op) (D : ℕ) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs =>
    wsOK A w (c0 :: cs) && decide (0 < num 256 c0) && decide (num 256 c0 ≤ 2 ^ 257) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (2 ^ 256) k T mid ws with
      | some (L :: _) => decide (L.p = 1) && decide ((L.m : ℤ) * 16 ≤ num 256 c0 * 2 ^ k) &&
          decide (((L.e : ℤ) + rowB A p w (c0 :: cs) * 2 ^ k) * D ≤ num 256 c0 * 2 ^ k)
      | _ => false)
  | _ => false

/-- **A row that passes**: `x·c_0 + L` is close to the function. -/
theorem rowOK_spec {A : Anch} (hA : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {k : ℕ}
    {mid : List SL.Op} {D p : ℕ} (hp : p < A.N) {w c0 : ℕ} {cs : List ℕ} (hD : 0 < D)
    (h : rowOK A k mid D p (w :: c0 :: cs) = true) {x t : Binary64} (fx : Fin64 x) (ft : Fin64 t)
    (hid : ∀ T : ℝ, (SL.irun mid (start (w :: c0 :: cs) t x) (startI (w :: c0 :: cs) T (val x))).getD 0 0 =
      val x * (T * pv (cs.map fun c => val (SL.word c)) T))
    (hx1 : |val x| ≤ 2 ^ k) (hx0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k) (hW : A.In p (val x ^ 2))
    (ht : |val t - (val x ^ 2 - val (SL.word w))| ≤ u * |val x ^ 2 - val (SL.word w)| + η) :
    let L := (SL.run mid (start (w :: c0 :: cs) t x)).getD 0 (SL.word 0)
    Fin64 (SL.word c0) ∧ Fin64 L ∧ 0 < val (SL.word c0) ∧ val (SL.word c0) ≤ 2 ∧
      |val L| ≤ (1 / 16 + 1 / D) * (val (SL.word c0) * |val x|) ∧
      |val x * val (SL.word c0) + val L - F A.asn (val x)| ≤ 1 / D * (val (SL.word c0) * |val x|) := by
  intro L
  simp only [rowOK, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hws, h0⟩, h2⟩, h⟩ := h
  obtain ⟨-, hv, a1, a2⟩ := ws_spec hA hN hp hws hW
  obtain ⟨fc, vc⟩ := hv c0 (by simp)
  set T := val x ^ 2 - val (SL.word w) with hT
  rw [List.map_cons, pv] at a2
  generalize rowB A p w (c0 :: cs) = B at a2 h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp1, hm⟩, he⟩ := h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have G := runAV_good hrun fx ft hx1 hx0 (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hk).2 hx1)) a1 ht
  obtain ⟨fL, H⟩ := goods_at G (i := 0) rfl
  rw [hid T] at H
  have Hm := H.m
  have He := H.e
  rw [hp1, pow_one, SL.S_eq] at Hm He
  have hc0 : 0 < val (SL.word c0) := by rw [vc]; exact div_pos (by exact_mod_cast h0) (by positivity)
  have hc2 : val (SL.word c0) ≤ 2 := by
    rw [vc, div_le_iff₀ (by positivity)]
    have : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast h2
    linarith only [this]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hXn : 0 ≤ |val x| := abs_nonneg _
  have e1 : ((num 256 c0 * 2 ^ k : ℤ) : ℝ) = val (SL.word c0) * 2 ^ k * 2 ^ 256 := by
    rw [vc]; push_cast; field_simp
  have hm' : (Y.m : ℝ) * 16 ≤ val (SL.word c0) * 2 ^ k * 2 ^ 256 := by rw [← e1]; exact_mod_cast hm
  have he' : ((Y.e : ℝ) + B * 2 ^ k) * D ≤ val (SL.word c0) * 2 ^ k * 2 ^ 256 := by
    rw [← e1]; exact_mod_cast he
  set q := val x * (T * pv (cs.map fun c => val (SL.word c)) T) with hq
  have hXk : 0 ≤ |val x| / 2 ^ k := by positivity
  have k1 : |q| ≤ 1 / 16 * (val (SL.word c0) * |val x|) := by
    have h3 := mul_le_mul_of_nonneg_right hm' hXk
    have e2 : val (SL.word c0) * 2 ^ k * 2 ^ 256 * (|val x| / 2 ^ k) =
        val (SL.word c0) * |val x| * 2 ^ 256 := by field_simp
    rw [e2] at h3
    have h4 : |q| * 2 ^ 256 ≤ 1 / 16 * (val (SL.word c0) * |val x|) * 2 ^ 256 := by
      linarith only [Hm, h3]
    exact le_of_mul_le_mul_right h4 (by positivity)
  have k2 : |val L - q| + B / 2 ^ 256 * |val x| ≤ 1 / D * (val (SL.word c0) * |val x|) := by
    have h3 := mul_le_mul_of_nonneg_right he' hXk
    have e2 : val (SL.word c0) * 2 ^ k * 2 ^ 256 * (|val x| / 2 ^ k) =
        val (SL.word c0) * |val x| * 2 ^ 256 := by field_simp
    have e3 : ((Y.e : ℝ) + B * 2 ^ k) * D * (|val x| / 2 ^ k) =
        (Y.e * (|val x| / 2 ^ k) + B * |val x|) * D := by field_simp
    rw [e2, e3] at h3
    have h4 : (|val L - q| + B / 2 ^ 256 * |val x|) * 2 ^ 256 ≤
        Y.e * (|val x| / 2 ^ k) + B * |val x| := by
      have : B / 2 ^ 256 * |val x| * 2 ^ 256 = B * |val x| := by
        field_simp
      linarith only [this, He]
    have h5 := (mul_le_mul_of_nonneg_right h4 hD'.le).trans h3
    refine le_of_mul_le_mul_right ?_ (mul_pos (by positivity : (0 : ℝ) < 2 ^ 256) hD')
    have e4 : 1 / (D : ℝ) * (val (SL.word c0) * |val x|) * (2 ^ 256 * D) =
        val (SL.word c0) * |val x| * 2 ^ 256 := by field_simp
    rw [e4]; linarith only [h5]
  have hB0 : 0 ≤ (B / 2 ^ 256 : ℝ) * |val x| := by positivity
  refine ⟨fc, fL, hc0, hc2, ?_, ?_⟩
  · have h3 : |val L| ≤ |val L - q| + |q| := by simpa using abs_add_le (val L - q) q
    linarith only [h3, k1, k2, hB0]
  · have e5 : val x * val (SL.word c0) + val L - F A.asn (val x) =
        (val L - q) + (val x * (val (SL.word c0) + T * pv (cs.map fun c => val (SL.word c)) T) -
          F A.asn (val x)) := by rw [hq]; ring
    have a3 : |val x * (val (SL.word c0) + T * pv (cs.map fun c => val (SL.word c)) T) -
        F A.asn (val x)| ≤ B / 2 ^ 256 * |val x| := by
      refine le_of_mul_le_mul_right (a2.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
      field_simp
    rw [e5]
    exact (abs_add_le _ _).trans (by linarith only [a3, k2])

end Mathri.Atan.Geo
