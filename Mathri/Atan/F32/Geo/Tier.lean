/-
`atanf` and `asinf` on `x·S(x²)` in binary32 (`Mathri.Atan.Geo32.fn`), with FMA, in two sizes: a
polynomial to `t^3` (faithful, `p0`) or to `t^2` (the lower tiers).

`S(w)` is `c_0` up to about `2^-36`, so that `x·c_0` and the last sum round once, together, and the
other term is below an eighth of it. `atan_spec`, `asin_spec`: a table that passes the check of its
rows gives a whole function, with a slow path for the other inputs. No axiom.
-/
module

public import Mathri.Atan.F32.Geo.Check
public import Mathri.Atan.F32.Geo.Red
public import Mathri.Atan.Spec
import Mathri.Atan.F32.Spec
import Mathri.Atan.F32.CR.Row.Check
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.IR Mathri.F32 Mathri.ArcGeo Mathri.Atan.Geo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The row that is read -/

/-- The words of the row `r`. -/
def rowWs (T : List (BitVec 32)) (U : Option (List (BitVec 32))) (r : ℕ) : List ℕ :=
  let ws := [(T.getD (r * 4) 0).toNat, (T.getD (r * 4 + 1) 0).toNat, (T.getD (r * 4 + 2) 0).toNat,
    (T.getD (r * 4 + 3) 0).toNat]
  match U with
  | some U => ws ++ [(U.getD r 0).toNat]
  | none => ws

/-- `f r ws` on `n` rows from the row `r`: the checks walk through the tables once, since an index into
a long list is slow for the kernel. -/
def walk (f : ℕ → List ℕ → Bool) : ℕ → ℕ → List (BitVec 32) → Option (List (BitVec 32)) → Bool
  | 0, _, _, _ => true
  | n + 1, r, a0 :: a1 :: a2 :: a3 :: T, some (b :: U) =>
    f r [a0.toNat, a1.toNat, a2.toNat, a3.toNat, b.toNat] && walk f n (r + 1) T (some U)
  | n + 1, r, a0 :: a1 :: a2 :: a3 :: T, none =>
    f r [a0.toNat, a1.toNat, a2.toNat, a3.toNat] && walk f n (r + 1) T none
  | _ + 1, _, _, _ => false

private theorem walk_spec {f : ℕ → List ℕ → Bool} (n : ℕ) : ∀ {r : ℕ} {T : List (BitVec 32)}
    {U : Option (List (BitVec 32))}, walk f n r T U = true → ∀ i < n, f (r + i) (rowWs T U i) = true := by
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro r T U h i hi
    unfold walk at h
    have e : ∀ a b : ℕ, a + (b + 1) = a + 1 + b := fun a b => by omega
    split at h
    · omega
    · rename_i hm
      obtain rfl := Nat.succ.inj hm
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        have := ih h.2 i (by omega)
        rw [e]
        refine Eq.trans (congrArg _ ?_) this
        simp only [rowWs, show (i + 1) * 4 = i * 4 + 4 by omega]
        rfl
    · rename_i hm
      obtain rfl := Nat.succ.inj hm
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        have := ih h.2 i (by omega)
        rw [e]
        refine Eq.trans (congrArg _ ?_) this
        simp only [rowWs, show (i + 1) * 4 = i * 4 + 4 by omega]
        rfl
    · exact absurd h (by simp)

private theorem getD_drop {T : List (BitVec 32)} {m i : ℕ} : (T.drop m).getD i 0 = T.getD (m + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The check of 4 rows from the row `4j`, each with its cell. -/
def four (asn : Bool) (ok : ℕ → List ℕ → Bool) (T : List (BitVec 32)) (U : Option (List (BitVec 32)))
    (j : ℕ) : Bool :=
  walk (fun r ws => ok (cellOf asn r) ws) 4 (4 * j) (T.drop (16 * j)) (U.map (·.drop (4 * j)))

/-- The lengths. -/
def lenOK (T : List (BitVec 32)) (U : Option (List (BitVec 32))) : Bool :=
  decide (T.length = 512) && match U with
    | some U => decide (U.length = 128)
    | none => true

/-- Every row passes. -/
def TabOK (asn : Bool) (ok : ℕ → List ℕ → Bool) (T : List (BitVec 32)) (U : Option (List (BitVec 32))) :
    Prop := lenOK T U = true ∧ ∀ r < 128, ok (cellOf asn r) (rowWs T U r) = true

theorem tabOK {asn : Bool} {ok : ℕ → List ℕ → Bool} {T : List (BitVec 32)}
    {U : Option (List (BitVec 32))} (hl : lenOK T U = true) (h : ∀ j < 32, four asn ok T U j = true) :
    TabOK asn ok T U := by
  refine ⟨hl, fun r hr => ?_⟩
  have := walk_spec 4 (h (r / 4) (by omega)) (r % 4) (Nat.mod_lt _ (by norm_num))
  rw [show 4 * (r / 4) + r % 4 = r by omega] at this
  refine Eq.trans (congrArg _ ?_) this
  cases U <;> simp only [rowWs, getD_drop, Option.map] <;>
    simp only [show 16 * (r / 4) + r % 4 * 4 = r * 4 by omega,
      show ∀ k, 16 * (r / 4) + (r % 4 * 4 + k) = r * 4 + k by omega,
      show 4 * (r / 4) + r % 4 = r by omega]

private theorem at4_eq {T : List (BitVec 32)} (hT : T.length = 512) {j : BitVec 32}
    (hj : j.toNat < 128) {k : ℕ} (hk : k < 4) : at4 T j k = word (T.getD (j.toNat * 4 + k) 0).toNat := by
  unfold at4
  have e : ((j <<< 2) ||| BitVec.ofNat 32 k).toNat = j.toNat * 4 + k := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : k < 2 ^ 2), Nat.shiftLeft_eq]
  rw [e, hT, Nat.mod_eq_of_lt (by omega)]

/-- The words of a row, taken apart. -/
theorem ker_row {asn : Bool} {b : ℕ} {T : List (BitVec 32)} {U : Option (List (BitVec 32))}
    (hl : lenOK T U = true) {r : ℕ} (hr : r < 128) {x : Binary32}
    (hj : (rowJ b (uF asn x)).toNat = r) (o : Out) :
    ∃ w c0 cs, rowWs T U r = w :: c0 :: cs ∧
      ker asn b T U o x = (let t := ExecFloat.Binary.fma x x (-word w)
        outF o x t (word c0) (polyF (cs.map word) t)) := by
  simp only [lenOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  have h4 := fun k (hk : k < 4) => at4_eq hl.1 (j := rowJ b (uF asn x)) (by omega) hk
  rw [hj] at h4
  unfold ker
  cases U with
  | none =>
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [coefs, h4 0 (by norm_num), h4 1 (by norm_num), h4 2 (by norm_num), h4 3 (by norm_num)]
    rfl
  | some U =>
    have h1 : at1 U (rowJ b (uF asn x)) = word (U.getD r 0).toNat := by
      unfold at1
      rw [hj, show U.length = 128 by simpa using hl.2, Nat.mod_eq_of_lt hr]
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [coefs, h1, h4 0 (by norm_num), h4 1 (by norm_num), h4 2 (by norm_num), h4 3 (by norm_num)]
    rfl

/-! ## The kernel -/

/-- What the kernel gives: `y = fma(x, c, L)`. -/
def Near (D : ℕ) (f : ℝ) (x y : Binary32) : Prop :=
  ∃ c L : Binary32, y = ExecFloat.Binary.fma x c L ∧ Fin32 c ∧ Fin32 L ∧ 0 < val c ∧ val c ≤ 2 ∧
    |val L| ≤ 1 / 8 * (val c * |val x|) ∧ |val x * val c + val L - f| ≤ 1 / D * (val c * |val x|)

/-- **The kernel** is close to the function. -/
theorem ker_spec {A : Anch} {b : ℕ} (hS : Std A b) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    {T : List (BitVec 32)} {U : Option (List (BitVec 32))} (hT : TabOK A.asn (rowOK A D) T U)
    (hD : 0 < D) {x : Binary32} (fx : Fin32 x) (h1 : |val x| ≤ 4) (h0 : 1 / 2 ^ 20 ≤ |val x|)
    (hx : val x ^ 2 ≤ xMax A.asn) : Near D (F A.asn (val x)) x (ker A.asn b T U .odd x) := by
  obtain ⟨p, hp, hW, hr⟩ := red_spec hS fx hx
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn hp
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  obtain ⟨w, c0, cs, e, hk⟩ := ker_row hT.1 r1 hr .odd
  rw [e] at hrow
  rw [hk]
  have hws : wsOK A w (c0 :: cs) = true := by
    have := hrow
    simp only [rowOK, Bool.and_eq_true] at this
    exact this.1
  obtain ⟨fw, hwb⟩ := (ws_spec hA hS.N hp hws hW).1
  have hx16 : val x ^ 2 ≤ 16 := by
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg (val x)) h1 2; norm_num at this ⊢; exact this
  obtain ⟨ft, et⟩ := red_t fx hx16 fw hwb
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := rowOK_spec hA hS.N hp hD hrow fx ft h1 h0 hW et
  exact ⟨_, _, rfl, g1, g2, g3, g4, g5, g6⟩

/-! ## The last rounding -/

private theorem near_real {D : ℕ} (hD : 2 ^ 8 ≤ D) {c X L f : ℝ} (hc : 0 < c) (hX : 0 ≤ X)
    (h1 : |L| ≤ 1 / 8 * (c * X)) {x : ℝ} (hx : |x| = X)
    (h2 : |x * c + L - f| ≤ 1 / D * (c * X)) :
    c * X ≤ 23 / 20 * |f| ∧ |x * c + L| ≤ 9 / 8 * (c * X) := by
  have hD0 : (2 ^ 8 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / 2 ^ 8 := one_div_le_one_div_of_le (by positivity) hD0
  have ha : 0 ≤ c * X := mul_nonneg hc.le hX
  have k := mul_le_mul_of_nonneg_right hD1 ha
  have e : |x * c| = c * X := by rw [abs_mul, hx, abs_of_pos hc, mul_comm]
  have t1 := abs_add_le (x * c + L) (-L)
  rw [add_neg_cancel_right, abs_neg, e] at t1
  have t2 := abs_add_le (x * c + L - f) f
  rw [sub_add_cancel] at t2
  have t3 := abs_add_le (x * c) L
  rw [e] at t3
  constructor <;> linarith only [t1, t2, t3, h1, h2, k, ha]

private theorem near_fin {c L x : Binary32} (fx : Fin32 x) (fc : Fin32 c) (fL : Fin32 L)
    (h2 : val c ≤ 2) (hx : |val x| ≤ 4)
    (h : |val x * val c + val L| ≤ 9 / 8 * (val c * |val x|)) :
    Fin32 (ExecFloat.Binary.fma x c L) := by
  refine fma_fin fx fc fL (h.trans ?_)
  have := mul_le_mul h2 hx (abs_nonneg _) (by norm_num)
  have h3 : (64 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  linarith only [this, h3]

/-- An ulp is not small. -/
theorem ulp_ge (f : ℝ) : |f| * (1 / 2 ^ 24) ≤ ulp f := by
  obtain ⟨c, -, hc, h, -⟩ := ulp_spec f
  rw [hc]
  rw [zpow_add₀ (by norm_num)] at h
  norm_num at h ⊢
  linarith only [h]

theorem ulp_nonneg (f : ℝ) : 0 ≤ ulp f :=
  (mul_nonneg (abs_nonneg _) (by positivity)).trans (ulp_ge f)

/-- A kernel within `2^-25` ends faithful. -/
theorem Near.faithful {D : ℕ} (hD : 5 * 2 ^ 23 ≤ D) {f : ℝ} {x y : Binary32} (h : Near D f x y)
    (fx : Fin32 x) (hx : |val x| ≤ 4) : Fin32 y ∧ |val y - f| ≤ ulp f := by
  obtain ⟨c, L, rfl, fc, fL, h0, h2, h3, h4⟩ := h
  obtain ⟨a1, a2⟩ := near_real (le_trans (by norm_num) hD) h0 (abs_nonneg _) h3 rfl h4
  have ff := near_fin fx fc fL h2 hx a2
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  refine Mathri.F32.faithful (h4.trans ?_)
  have hD0 : (5 * 2 ^ 23 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / (5 * 2 ^ 23) := one_div_le_one_div_of_le (by positivity) hD0
  have k := mul_le_mul_of_nonneg_right hD1 (mul_nonneg h0.le (abs_nonneg (val x)))
  have g := ulp_ge f
  norm_num at g k ⊢
  linarith only [g, k, a1, abs_nonneg f]

/-- A kernel within `2^p` ulp but for the last rounding. -/
theorem Near.within {D : ℕ} (hD : 2 ^ 8 ≤ D) {p : ℕ}
    (hp : 23 / 20 * (2 ^ 24 / (D : ℝ)) + 2 ≤ 2 ^ p) {f : ℝ} {x y : Binary32} (h : Near D f x y)
    (fx : Fin32 x) (hx : |val x| ≤ 4) (hf : 1 / 2 ^ 100 ≤ |f|) :
    Fin32 y ∧ |val y - f| ≤ 2 ^ (p : ℤ) * ulp f := by
  obtain ⟨c, L, rfl, fc, fL, h0, h2, h3, h4⟩ := h
  obtain ⟨a1, a2⟩ := near_real hD h0 (abs_nonneg _) h3 rfl h4
  have ff := near_fin fx fc fL h2 hx a2
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  have e := round_err (val x * val c + val L)
  rw [show u = 1 / 2 ^ 24 by norm_num [u], show η = 1 / 2 ^ 150 by norm_num [η]] at e
  have hD0 : (0 : ℝ) < D := by
    have : 0 < D := lt_of_lt_of_le (by norm_num) hD
    exact_mod_cast this
  have g := ulp_ge f
  have k1 : 1 / (D : ℝ) * (val c * |val x|) ≤ 1 / D * (23 / 20 * |f|) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have k2 := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24 * |f|)
  have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have e3 : (23 / 20 * (2 ^ 24 / (D : ℝ)) + 2) * (1 / 2 ^ 24 * |f|) =
      1 / D * (23 / 20 * |f|) + 2 / 2 ^ 24 * |f| := by field_simp
  rw [e3] at k2
  rw [zpow_natCast]
  have t := abs_add_le (Model.roundAt fmt (val x * val c + val L) - (val x * val c + val L))
    (val x * val c + val L - f)
  rw [sub_add_sub_cancel] at t
  linarith only [t, e, h4, k1, k2, k3, a1, a2, hf]

/-! ## The functions -/

/-- What an end of the programs has to give. -/
def EndOK (p : ℤ) (D : ℕ) : Prop := ∀ {f : ℝ} {x y : Binary32}, Near D f x y → Fin32 x →
  |val x| ≤ 4 → 1 / 2 ^ 100 ≤ |f| → Fin32 y ∧ |val y - f| ≤ 2 ^ p * ulp f

theorem end_p0 : EndOK 0 (5 * 2 ^ 23) := fun h fx hx _ => by
  rw [zpow_zero, one_mul]; exact h.faithful le_rfl fx hx

theorem end_pn {D p : ℕ} (hD : 2 ^ 8 ≤ D) (hp : 23 / 20 * (2 ^ 24 / (D : ℝ)) + 2 ≤ 2 ^ p) :
    EndOK p D := fun h fx hx hf => h.within hD hp fx hx hf

theorem ulp_weaken {p : ℤ} (hp : 0 ≤ p) {z f : ℝ} (h : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f) :
    |z - f| ≤ 2 ^ p * ulp f :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) (ulp_nonneg f))

/-- The test of the range. -/
theorem shell {lo hi : BitVec 32} (h : lo.toNat ≤ hi.toNat) (x : Binary32) :
    ((wordOf x &&& 0x7fffffff#32) - lo).toNat < (hi - lo).toNat ↔
      lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi.toNat := by
  rw [← ax_toNat]
  generalize wordOf x &&& 0x7fffffff#32 = a
  bv_omega

/-- What the range gives. -/
theorem shell_val {lo hi : ℕ} (hl : 2 ^ 23 ≤ lo) (hh : hi ≤ 0x7f800000) {x : Binary32}
    (h : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi) :
    Fin32 x ∧ wordAbs32 lo ≤ |val x| ∧ |val x| < wordAbs32 hi := by
  have fx : Fin32 x := fin_of_magword (by omega)
  refine ⟨fx, ?_, (word_cmp32 fx (by omega)).1 h.2⟩
  rcases Nat.lt_or_ge lo (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact ((word_cmp32 fx hl).2.2 h').le
  · exact ((word_cmp32 fx hl).2.1 (by omega)).ge

/-- `2^-12`, `3.859375` and `0x3f7f7000`, just below `1 - 2^-9`. -/
def wLo : BitVec 32 := 0x39800000#32
def wHiT : BitVec 32 := 0x40770000#32
def wHiS : BitVec 32 := 0x3f7f7000#32

theorem sq_le {x B M : ℝ} (h : |x| < B) (hB : B * B ≤ M) : x ^ 2 ≤ M := by
  rw [← sq_abs, sq]
  exact (mul_self_le_mul_self (abs_nonneg _) h.le).trans hB

/-- `|x|/2 ≤ |arctan x|` or so, far from 0. -/
private theorem atan_big {x : ℝ} (h : 1 / 2 ^ 12 ≤ |x|) : 1 / 2 ^ 100 ≤ |Real.arctan x| := by
  have h1 : 1 / 2 ^ 28 ≤ Real.arctan |x| :=
    (le_trans (by norm_num) (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 12) (by norm_num))).trans
      (Real.arctan_mono h)
  have h2 : |Real.arctan x| = Real.arctan |x| := by
    rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, abs_of_nonneg (Real.arctan_nonneg.2 h0)]
    · rw [e, Real.arctan_neg, abs_of_neg (Real.arctan_lt_zero.2 h0)]
  rw [h2]; exact le_trans (by norm_num) h1

/-- **`atanf`**: a table that passes, with a faithful slow path. -/
theorem atan_spec {A : Anch} (hS : Std A 5) (ha : A.asn = false) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {p : ℤ} (hp : 0 ≤ p) (he : EndOK p D) (hD : 0 < D) {T : List (BitVec 32)}
    {U : Option (List (BitVec 32))} (hT : TabOK false (rowOK A D) T U) {slow : Fn1}
    (hs : AtanSpec32 slow.run 0) (cold name : String) :
    AtanSpec32 (fn wLo wHiT false 5 T U .odd slow cold name).run p := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  have hr := fun x => fn_run wLo wHiT false 5 T U .odd slow cold name x
  have hslow : ∀ x : Binary32, ¬ (0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40770000) →
      (fn wLo wHiT false 5 T U .odd slow cold name).run x = slow.run x := fun x h => by
    rw [hr]; exact ite_eq_right fun h' => h ((shell (lo := wLo) (hi := wHiT) (by decide) x).1 h')
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · by_cases h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40770000
    · rw [hr, ite_eq_left ((shell (lo := wLo) (hi := wHiT) (by decide) x).2 h)]
      obtain ⟨-, h1, h2⟩ := shell_val (by norm_num) (by norm_num) h
      rw [show wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold wordAbs32; norm_num] at h1
      rw [show wordAbs32 0x40770000 = 247 / 64 by unfold wordAbs32; norm_num] at h2
      have k := ker_spec hS hA (ha ▸ hT) hD fx (by linarith only [h2])
        (le_trans (by norm_num) h1) (by
          rw [ha]; exact sq_le h2 (by simp only [xMax, Bool.false_eq_true, ↓reduceIte]; norm_num))
      rw [ha] at k
      simp only [F, Bool.false_eq_true, ↓reduceIte] at k
      exact he k fx (by linarith only [h2]) (atan_big h1)
    · rw [hslow x h]; exact ⟨(s1 x fx).1, ulp_weaken hp (s1 x fx).2⟩
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [hslow x (by omega)]; exact s2 x hx
  · rw [hslow _ (by decide)]; exact s3
  · rw [hslow _ (by decide)]; exact s4
  · rw [hslow x (by have := word_zero fx h0; omega)]; exact s5 x fx h0

private theorem asin_big {x : ℝ} (h : 1 / 2 ^ 12 ≤ |x|) (h1 : |x| ≤ 1) : 1 / 2 ^ 100 ≤ |Real.arcsin x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ Real.arcsin y := fun y h0 h1 => by
    have := Real.sin_le (Real.arcsin_nonneg.2 h0)
    rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this
  have h2 : |x| ≤ |Real.arcsin x| := by
    rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e]; exact (key x h0 (e ▸ h1)).trans (le_abs_self _)
    · have := key (-x) (by linarith only [h0]) (e ▸ h1)
      rw [Real.arcsin_neg] at this
      rw [e]; exact this.trans (neg_le_abs _)
  exact le_trans (le_trans (by norm_num) h) h2

theorem wa_hiS : wordAbs32 0x3f7f7000 = 4087 / 4096 := by unfold wordAbs32; norm_num

/-- **`asinf`**: a table that passes, with a faithful slow path. -/
theorem asin_spec {A : Anch} (hS : Std A 4) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {p : ℤ} (hp : 0 ≤ p) (he : EndOK p D) (hD : 0 < D) {T : List (BitVec 32)}
    {U : Option (List (BitVec 32))} (hT : TabOK true (rowOK A D) T U) {slow : Fn1}
    (hs : AsinSpec32 slow.run 0) (cold name : String) :
    AsinSpec32 (fn wLo wHiS true 4 T U .odd slow cold name).run p := by
  obtain ⟨s1, s2, s3⟩ := hs
  have hr := fun x => fn_run wLo wHiS true 4 T U .odd slow cold name x
  have hslow : ∀ x : Binary32, ¬ (0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f7f7000) →
      (fn wLo wHiS true 4 T U .odd slow cold name).run x = slow.run x := fun x h => by
    rw [hr]; exact ite_eq_right fun h' => h ((shell (lo := wLo) (hi := wHiS) (by decide) x).1 h')
  refine ⟨fun x fx hx1 => ?_, fun x hx => ?_, fun x fx h0 => ?_⟩
  · by_cases h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f7f7000
    · rw [hr, ite_eq_left ((shell (lo := wLo) (hi := wHiS) (by decide) x).2 h)]
      obtain ⟨-, h1, h2⟩ := shell_val (by norm_num) (by norm_num) h
      rw [show wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold wordAbs32; norm_num] at h1
      rw [wa_hiS] at h2
      have k := ker_spec hS hA (ha ▸ hT) hD fx (by linarith only [h2])
        (le_trans (by norm_num) h1) (by
          rw [ha]; exact sq_le h2 (by simp only [xMax, ↓reduceIte]; norm_num))
      rw [ha] at k
      simp only [F, ↓reduceIte] at k
      exact he k fx (by linarith only [h2]) (asin_big h1 hx1)
    · rw [hslow x h]; exact ⟨(s1 x fx hx1).1, ulp_weaken hp (s1 x fx hx1).2⟩
  · rw [hslow x fun h => hx ?_]
    · exact s2 x hx
    · obtain ⟨fx, -, h2⟩ := shell_val (by norm_num) (by norm_num) h
      rw [wa_hiS] at h2
      exact ⟨fx, by linarith only [h2]⟩
  · rw [hslow x (by have := word_zero fx h0; omega)]; exact s3 x fx h0

end Mathri.Atan.Geo32
