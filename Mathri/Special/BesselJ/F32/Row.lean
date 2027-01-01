/-
A row of the tables of the binary32 Bessel functions `J` and `Y`: a center `c` (the binary64 number next to a zero, if the row has
one), the value `f` there and the 11 coefficients of `h` in `f + z·h(z)`, `z = x - c`, evaluated in binary64 with FMA or without
(`rowV`, `rowIR`), in any rounding mode `m`. `rowW_err`: the error is relative to `|z|`, but for that of `f`.
-/
module

public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselK.F32.Small
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Special.F64.MaTight

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Poly Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32
  FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `f + z·h(z)`, `z` the distance from the centre. -/
def rowZ (m : Mode) (fma : Bool) (f : Binary64) (hs : List Binary64) (z : Binary64) : Binary64 :=
  let z2 := mul64M m z z
  let z4 := mul64M m z2 z2
  maM m fma z (est m fma (pw4 z z2 z4 (mul64M m z4 z4)) 4 hs) f

/-- `rowZ` at `z = x - c`. -/
def rowW (m : Mode) (fma : Bool) (c f : Binary64) (hs : List Binary64) (x : Binary64) : Binary64 :=
  rowZ m fma f hs (sub64M m x c)

/-- The row that starts at the entry `r` of the table. -/
def rowV (m : Mode) (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 :=
  rowW m fma (rwF T r 0) (rwF T r 1) ((List.range 11).map fun k => rwF T r (k + 2)) x

/-- `rowV` from the distance `z` of the centre. -/
def rowZV (m : Mode) (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (z : Binary64) : Binary64 :=
  rowZ m fma (rwF T r 1) ((List.range 11).map fun k => rwF T r (k + 2)) z

/-- `rowZV`, on `[z, r, …]`. -/
def rowZIR (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .let_ "z2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "z8" (.mul64 (v# 0) (v# 0)) <|
  maIR fma (v# 3) (estIR fma pw4IR 4 ((List.range 11).map fun k => rwIR nm T (v# 4) (k + 2))) (rwIR nm T (v# 4) 1)

theorem rowZIR_eval (m : Mode) (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32) (z : Binary64)
    (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowZIR nm fma T).evalM m rd (.cons z (.cons r ρ)) = rowZV m fma T r z := by
  simp only [rowZIR, Exp.evalM, Env.get, estIR_evalM, maIR_evalM, List.map_map]
  unfold rowZV rowZ
  congr 2
  funext j
  rcases j with _ | _ | _ | j <;> rfl

/-- `rowV`, on `[r, x, …]`. -/
def rowIR (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ "z" (.sub64 (v# 1) (rwIR nm T (v# 0) 0)) (rowZIR nm fma T)

theorem rowIR_eval (m : Mode) (nm : String) (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} (r : BitVec 32) (x : Binary64)
    (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIR nm fma T).evalM m rd (.cons r (.cons x ρ)) = rowV m fma T r x := by
  simp only [rowIR, Exp.evalM, rowZIR_eval]
  rfl

/-- One more square. -/
private theorem sq_step (m : Mode) {a : Binary64} {g ε : ℝ} (fa : Fin64 a) (ha : |val a| ≤ 1) (hg : |g| ≤ 1) (he : |val a - g| ≤ ε) :
    Fin64 (mul64M m a a) ∧ |val (mul64M m a a)| ≤ 1 ∧ |val (mul64M m a a) - g ^ 2| ≤ 2 * ε + (1 / 2 ^ 52 + 1 / 2 ^ 200) := by
  have h1 : |val a * val a| ≤ 1 := by rw [abs_mul]; have := mul_le_mul ha ha (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  obtain ⟨f, v⟩ := mulM_spec m fa fa (h1.trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · rw [v, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    exact roundAtM_between m (by simpa using onGrid_int (-1) (by norm_num)) onGrid_one b1 b2
  · have r := roundAtM_err m (val a * val a)
    rw [← v, u_val] at r
    have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
    have h2 : |val a * val a - g ^ 2| ≤ 2 * ε := by
      rw [show val a * val a - g ^ 2 = (val a - g) * (val a + g) by ring, abs_mul]
      have h3 : |val a + g| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ha, hg])
      have := mul_le_mul he h3 (abs_nonneg _) ((abs_nonneg _).trans he)
      linarith only [this]
    have t := abs_sub_le (val (mul64M m a a)) (val a * val a) (g ^ 2)
    linarith only [r, h1, h2, t, hη]

/-- The powers of `z`, about `val z` itself. -/
theorem pw4_ok (m : Mode) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1) :
    let z2 := mul64M m z z
    let z4 := mul64M m z2 z2
    ∀ j < 4, Fin64 (pw4 z z2 z4 (mul64M m z4 z4) j) ∧ |val (pw4 z z2 z4 (mul64M m z4 z4) j)| ≤ 1 ∧
      |val (pw4 z z2 z4 (mul64M m z4 z4) j) - val z ^ 2 ^ j| ≤ 1 / 2 ^ 49 := by
  intro z2 z4
  have hp : ∀ n, |val z ^ n| ≤ 1 := fun n => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
  have e0 : |val z - val z| ≤ 0 := by rw [sub_self, abs_zero]
  obtain ⟨f1, a1, e1⟩ := sq_step m fz hz hz e0
  obtain ⟨f2, a2, e2⟩ := sq_step m f1 a1 (hp 2) e1
  rw [← pow_mul] at e2
  obtain ⟨f3, a3, e3⟩ := sq_step m f2 a2 (hp _) e2
  rw [← pow_mul] at e3
  intro j hj
  rcases j with _ | _ | _ | _ | j
  · exact ⟨fz, hz, by rw [show val z ^ 2 ^ 0 = val z by ring]; exact e0.trans (by norm_num)⟩
  · exact ⟨f1, a1, e1.trans (by norm_num)⟩
  · exact ⟨f2, a2, e2.trans (by norm_num)⟩
  · exact ⟨f3, a3, e3.trans (by norm_num)⟩
  · omega

/-- The value of a row from `z`, against the polynomial at `val z`. -/
private theorem rowZ_tight (m : Mode) (fma : Bool) {f z : Binary64} {hs : List Binary64} (ff : Fin64 f) (fz : Fin64 z)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) (hA : absF hs ≤ 2 ^ 20) (hf : |val f| ≤ 2 ^ 20) (z1 : |val z| ≤ 1) :
    Fin64 (rowZ m fma f hs z) ∧ |val (rowZ m fma f hs z) - (val f + val z * pvF hs (val z))| ≤
      |val z| * ((absF hs + 1) / 2 ^ 45) + |val f| / 2 ^ 52 + 1 / 2 ^ 191 := by
  obtain ⟨fH, ee⟩ := est_spec m fma z1 4 (by norm_num) (pw4_ok m fz z1) hs fh (by rw [hl]; norm_num) (hA.trans (by norm_num))
  have hP := abs_pvF_le z1 hs
  have A0 := absF_nonneg hs
  unfold rowZ
  simp only
  set H := est m fma (pw4 z (mul64M m z z) (mul64M m (mul64M m z z) (mul64M m z z))
    (mul64M m (mul64M m (mul64M m z z) (mul64M m z z)) (mul64M m (mul64M m z z) (mul64M m z z)))) 4 hs
  set A := absF hs
  set P := pvF hs (val z)
  have h0 := abs_nonneg (val z)
  have n1 : (4 : ℝ) ^ 4 * (1 / 2 ^ 998) ≤ 1 / 2 ^ 200 := by norm_num
  have ee' : |val H - P| ≤ 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 200 := ee.trans (add_le_add (by push_cast; exact le_rfl) n1)
  have H2 : |val H| ≤ A + 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ee'
    linarith only [this, hP]
  have t2 : |val z * val H - val z * P| ≤ |val z| * (4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 200) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left ee' h0
  have t3 : |val z * val H| ≤ |val z| * (A + 4 * (1 / 2 ^ 48 * A) + 1 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left H2 h0
  have hA' := mul_nonneg h0 A0
  have big : |val z * val H| + |val f| ≤ 2 ^ 900 := by
    have : |val z * val H| ≤ 1 * 2 ^ 22 := by
      rw [abs_mul]; refine mul_le_mul z1 (H2.trans ?_) (abs_nonneg _) zero_le_one
      norm_num at hA ⊢; linarith only [hA, A0]
    have n4 : (1 : ℝ) * 2 ^ 22 + 2 ^ 20 ≤ 2 ^ 900 := by norm_num
    linarith only [this, hf, n4]
  obtain ⟨fv, ev⟩ := F64.ma_tight m fma fz fH ff big
  refine ⟨fv, ?_⟩
  have tr := abs_sub_le (val (maM m fma z H f)) (val z * val H + val f) (val f + val z * P)
  rw [show val z * val H + val f - (val f + val z * P) = val z * val H - val z * P by ring] at tr
  norm_num [-abs_mul] at t2 t3 ev tr ⊢
  linarith only [tr, ev, t2, t3, h0, hA', z1]

theorem rowZ_err (m : Mode) (fma : Bool) {f z : Binary64} {hs : List Binary64} (ff : Fin64 f) (fz : Fin64 z)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) (hA : absF hs ≤ 2 ^ 20) (hf : |val f| ≤ 2 ^ 20) (z1 : |val z| ≤ 1) :
    Fin64 (rowZ m fma f hs z) ∧ |val (rowZ m fma f hs z) - (val f + val z * pvF hs (val z))| ≤
      |val z| * ((absF hs + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  obtain ⟨fv, e⟩ := rowZ_tight m fma ff fz fh hl hA hf z1
  refine ⟨fv, e.trans ?_⟩
  have a := mul_nonneg (abs_nonneg (val z)) (add_nonneg (absF_nonneg hs) zero_le_one)
  have c : |val z| * ((absF hs + 1) / 2 ^ 45) ≤ |val z| * ((absF hs + 1) / 2 ^ 44) := by
    norm_num; linarith only [a]
  norm_num; norm_num at c; linarith only [c, abs_nonneg (val f)]

/-- **The rounding errors of a row.** -/
theorem rowW_err (m : Mode) (fma : Bool) {c f x : Binary64} {hs : List Binary64} (fc : Fin64 c) (ff : Fin64 f) (fx : Fin64 x)
    (fh : ∀ w ∈ hs, Fin64 w) (hl : hs.length = 11) (hA : absF hs ≤ 2 ^ 20) (hf : |val f| ≤ 2 ^ 20) (hz : |val x - val c| ≤ 1) :
    Fin64 (rowW m fma c f hs x) ∧ |val (rowW m fma c f hs x) - (val f + (val x - val c) * pvF hs (val x - val c))| ≤
      |val x - val c| * ((absF hs + 1) / 2 ^ 44) + |val f| / 2 ^ 51 + 1 / 2 ^ 190 := by
  obtain ⟨fz, vz⟩ := subM_spec m fx fc (hz.trans (by norm_num))
  have z1 : |val (sub64M m x c)| ≤ 1 := by
    change |val (ExecFloat.Binary.sub x c m)| ≤ 1
    rw [vz, abs_le]
    obtain ⟨b1, b2⟩ := abs_le.1 hz
    exact roundAtM_between m (by simpa using onGrid_int (-1) (by norm_num)) onGrid_one b1 b2
  have ez := roundAtM_err m (val x - val c)
  rw [← vz, u_val] at ez
  change Fin64 (sub64M m x c) at fz
  change |val (sub64M m x c) - _| ≤ _ at ez
  obtain ⟨fv, ev⟩ := rowZ_tight m fma ff fz fh hl hA hf z1
  refine ⟨fv, ?_⟩
  change |val (rowW m fma c f hs x) - _| ≤ _ at ev
  have A0 := absF_nonneg hs
  have hP := abs_pvF_le z1 hs
  have hL := F64.pvF_lip z1 hz hs
  rw [hl] at hL
  generalize val x - val c = h at *
  set z := val (sub64M m x c)
  set A := absF hs
  have h0 := abs_nonneg h
  have hη : 2 * η ≤ 1 / 2 ^ 250 := by norm_num [η]
  have ez' : |z - h| ≤ 1 / 2 ^ 52 * |h| + 1 / 2 ^ 250 := by norm_num at ez hη ⊢; linarith only [ez, hη]
  have hz' := abs_le_of_sub ez'
  have k1 : |(z - h) * pvF hs z| ≤ (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250) * A := by
    rw [abs_mul]; exact mul_le_mul ez' hP (abs_nonneg _) (by positivity)
  have k2 : |h * (pvF hs z - pvF hs h)| ≤ 1 * (11 * A * (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250)) := by
    rw [abs_mul]
    refine mul_le_mul hz (hL.trans ?_) (abs_nonneg _) zero_le_one
    push_cast
    exact mul_le_mul_of_nonneg_left ez' (by positivity)
  have k3 : |z| * ((A + 1) / 2 ^ 45) ≤ (|h| + (1 / 2 ^ 52 * |h| + 1 / 2 ^ 250)) * ((A + 1) / 2 ^ 45) :=
    mul_le_mul_of_nonneg_right hz' (by positivity)
  have t1 := abs_sub_le (val (rowW m fma c f hs x)) (val f + z * pvF hs z) (val f + h * pvF hs h)
  have t2 := abs_add_le ((z - h) * pvF hs z) (h * (pvF hs z - pvF hs h))
  rw [show (z - h) * pvF hs z + h * (pvF hs z - pvF hs h) = val f + z * pvF hs z - (val f + h * pvF hs h) by ring] at t2
  have hA' := mul_nonneg h0 A0
  norm_num [-abs_mul] at k1 k2 k3 t1 t2 ev hA ⊢
  linarith only [k1, k2, k3, t1, t2, ev, hA, A0, h0, hA', abs_nonneg (val f)]

end Mathri.Special.BesselJ.F32
