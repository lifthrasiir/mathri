/-
The values of the FMA-free binary64 `erf` in the caller's mode (docs/erf.md): the pair `(h, l)` of the rows and of
the tiny arguments is near `erf`, in every mode (`Mathri.F64.NearDD`).
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Check
public import Mathri.F64.ModeEnds
public import Mathri.F64.Hi26
import Mathri.Erf.F32.CR.Estrin.Row0
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.EndsS
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-! ## The kernel -/

private theorem goods_cst {ρ : ℝ} : ∀ {ws : List ℕ} {as : List SL.AV}, ws.mapM SL.cst = some as →
    SL.Goods ρ as (ws.map SL.word) (ws.map wv)
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_cst has⟩

private theorem rowM_irun (f : Bool) (m : Mode) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : ℕ) (z zs : Binary64)
    (Z Zs : ℝ) :
    (SL.irunM m (rowOpsB f) (rowIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs)
      (Zs :: Z :: [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
      val (ExecFloat.Binary.add (SL.word w10) (ExecFloat.Binary.mul zs (SL.word w0) m) m) +
        (Z * Zs * (Z * Z * (Z * Z) * (Z * Z * (Z * wv w9 + wv w8) + (Z * wv w7 + wv w6)) +
            (Z * Z * (Z * wv w5 + wv w4) + (Z * wv w3 + wv w2))) +
          (wv w10 + val (ExecFloat.Binary.mul zs (SL.word w0) m) -
              val (ExecFloat.Binary.add (SL.word w10) (ExecFloat.Binary.mul zs (SL.word w0) m) m) +
            (Zs * wv w0 - val (ExecFloat.Binary.mul zs (SL.word w0) m) + (Zs * wv w1 + wv w11)))) -
        val (rowKerM f m [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs).1 := by
  cases f <;> rfl

private theorem rowM_ideal (f : Bool) (m : Mode) {ws : List ℕ} (hl : ws.length = 12) (z zs : Binary64) :
    val (rowKerM f m ws z zs).1 +
      (SL.irunM m (rowOpsB f) (rowIn ws z zs) (val zs :: val z :: ws.reverse.map wv)).getD 0 0 =
      wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    refine (congrArg _ (rowM_irun f m w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 z zs (val z) (val zs))).trans ?_
    simp only [rowP, List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem opsM_close (m : Mode) {ops : List SL.Op} {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {as : List SL.AV}
    {xs : List Binary64} {Xs : List ℝ} (G : SL.Goods ρ as xs Xs) {p Er Lm : ℕ}
    (hk : nfKerR p (SL.absRunM c ops as) = some (Er, Lm)) :
    Fin64 ((SL.runM m ops xs).getD 1 (SL.word 0)) ∧ Fin64 ((SL.runM m ops xs).getD 0 (SL.word 0)) ∧
      |val ((SL.runM m ops xs).getD 0 (SL.word 0)) - (SL.irunM m ops xs Xs).getD 0 0| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val ((SL.runM m ops xs).getD 0 (SL.word 0))| ≤ Lm * ρ ^ p / 2 ^ 256 := by
  generalize hrs : SL.absRunM c ops as = o at hk
  unfold nfKerR at hk
  split at hk
  swap
  · exact absurd hk (by simp)
  rename_i l a1 rest
  split_ifs at hk with hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨he, hm⟩ := hk
  have hG := SL.absRunM_good m ok ops G hrs
  generalize SL.runM m ops xs = ys at hG ⊢
  generalize SL.irunM m ops xs Xs = Ys at hG ⊢
  have g0 := SL.goods_get hG (i := 0) rfl
  have g1 := (SL.goods_get hG (i := 1) rfl).1
  have hρ := pow_nonneg ok.nonneg p
  have hS : SL.S = 2 ^ 256 := SL.S_eq
  refine ⟨g1, g0.1, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), ← hS]
    have := g0.2.e
    rw [hp, he] at this
    exact this
  · rw [le_div_iff₀ (by positivity), ← hS]
    have := g0.2.val_le
    rw [hp] at this
    rw [← hm]
    exact_mod_cast this

/-- **The kernel in the mode `m`**, against its polynomial. -/
theorem kerM_close (f : Bool) (m : Mode) {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {za zsa : SL.AV} {ws : List ℕ} {p Er Lm : ℕ}
    (hl : ws.length = 12) (hk : nfKerB f c za zsa ws p = some (Er, Lm)) {z zs : Binary64}
    (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) :
    Fin64 (rowKerM f m ws z zs).1 ∧ Fin64 (rowKerM f m ws z zs).2 ∧
      |val (rowKerM f m ws z zs).1 + val (rowKerM f m ws z zs).2 -
        (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs))| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val (rowKerM f m ws z zs).2| ≤ Lm * ρ ^ p / 2 ^ 256 := by
  unfold nfKerB at hk
  split at hk
  · exact absurd hk (by simp)
  rename_i as has
  have G : SL.Goods ρ (zsa :: za :: as) (rowIn ws z zs) (val zs :: val z :: ws.reverse.map wv) :=
    ⟨hzs, hz, goods_cst has⟩
  obtain ⟨g1, g0, k1, k2⟩ := opsM_close m (ops := rowOpsB f) ok G hk
  have hid := rowM_ideal f m hl z zs
  refine ⟨g1, g0, ?_, k2⟩
  rw [← hid, add_sub_add_left_eq_sub]
  exact k1

/-! ## The width of a row's test -/

/-- The factor of the width, computed in the mode `m` from the constant of the row. -/
def nfK (m : Mode) (c : Binary64) : Binary64 :=
  add64M m (mul64M m (sub64M m c (f64w 0x3ff0000000000000)) (f64w nfEk)) (f64w nfE0)

private theorem w_one : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

private theorem w_ek : Fin64 (f64w nfEk) ∧ val (f64w nfEk) = dq nfEk :=
  of_decodes (decodes_dq (by decide +kernel))

private theorem w_e0 : Fin64 (f64w nfE0) ∧ val (f64w nfE0) = dq nfE0 :=
  of_decodes (decodes_dq (by decide +kernel))

private theorem ek_val : dq nfEk = 3 / 2 ^ 54 := by decide +kernel

private theorem e0_val : dq nfE0 = 19 / 2 ^ 67 := by decide +kernel

/-- `k` is near the exact factor of the width of the row with the constant `wc`. -/
def KNear (wc : ℕ) (k : Binary64) : Prop := Fin64 k ∧ |val k - nfW wc| ≤ (nfW wc : ℝ) / 2 ^ 40

private theorem nfW_ge {wc : ℕ} (c1 : 1 ≤ dq wc) : (1 : ℝ) / 2 ^ 63 ≤ (nfW wc : ℝ) := by
  have c1' : (1 : ℝ) ≤ dq wc := by exact_mod_cast c1
  unfold nfW; rw [ek_val, e0_val]; push_cast
  have := mul_nonneg (sub_nonneg.2 c1') (show (0 : ℝ) ≤ 3 / 2 ^ 54 by positivity)
  norm_num at this ⊢; linarith only [this]

private theorem k_near (m : Mode) {wc : ℕ} (fc : isFinW wc = true) (c1 : 1 ≤ dq wc) (c2 : dq wc ≤ 7 / 6) :
    Fin64 (nfK m (f64w wc)) ∧ |val (nfK m (f64w wc)) - nfW wc| ≤ (nfW wc : ℝ) / 2 ^ 40 ∧
      (1 : ℝ) / 2 ^ 63 ≤ (nfW wc : ℝ) := by
  obtain ⟨fw, vw⟩ := of_decodes (decodes_dq fc)
  obtain ⟨f1, v1⟩ := w_one
  obtain ⟨fk, vk⟩ := w_ek
  obtain ⟨f0, v0⟩ := w_e0
  rw [ek_val] at vk; rw [e0_val] at v0
  push_cast at vk v0
  have c1' : (1 : ℝ) ≤ dq wc := by exact_mod_cast c1
  have c2' : (dq wc : ℝ) ≤ 7 / 6 := by have := (Rat.cast_le (K := ℝ)).2 c2; push_cast at this; exact this
  have eW : (nfW wc : ℝ) = ((dq wc : ℝ) - 1) * (3 / 2 ^ 54) + 19 / 2 ^ 67 := by
    unfold nfW; rw [ek_val, e0_val]; push_cast; ring
  change val (f64w wc) = dq wc at vw
  have gd : OnGrid ((dq wc : ℝ) - 1) := by
    have g1 : OnGrid (1 : ℝ) := by have := onGrid_val f1; rwa [v1] at this
    have h := sterbenz (u := val (f64w wc)) (v := 1) (onGrid_val fw) g1
      (by rw [vw]; linarith only [c2']) (by rw [vw]; linarith only [c1'])
    rw [vw] at h
    rw [← h]; exact onGrid_roundAt _
  obtain ⟨fs, vs⟩ := subM_exact m fw f1 (by
    rw [vw, v1, abs_of_nonneg (by linarith only [c1'])]
    exact le_trans (by linarith only [c2']) (show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) from
      one_le_zpow₀ (by norm_num) (by norm_num))) (by rw [vw, v1]; exact gd)
  rw [vw, v1] at vs
  set d : ℝ := (dq wc : ℝ) - 1 with hd
  have d0 : 0 ≤ d := by linarith only [c1', hd]
  have d1 : d ≤ 1 / 6 := by linarith only [c2', hd]
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have pm : |d * (3 / 2 ^ 54)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right d1 (by positivity)).trans (by norm_num)
  obtain ⟨fm, vm⟩ := mulM_spec m fs fk (by rw [vs, vk]; linarith only [pm, big])
  rw [vs, vk] at vm
  have em := roundAtM_err m (d * (3 / 2 ^ 54))
  rw [← vm, u_eq, abs_of_nonneg (show 0 ≤ d * (3 / 2 ^ 54) by positivity)] at em
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  set M := val (mul64M m (sub64M m (f64w wc) (f64w 0x3ff0000000000000)) (f64w nfEk)) with hM
  change |M - d * (3 / 2 ^ 54)| ≤ _ at em
  have pm' : d * (3 / 2 ^ 54) ≤ 1 / 2 ^ 55 := (mul_le_mul_of_nonneg_right d1 (by positivity)).trans (by norm_num)
  have pm0 : 0 ≤ d * (3 / 2 ^ 54) := by positivity
  have aM : |M| ≤ 1 := by
    have h := abs_le_of_sub em
    rw [abs_of_nonneg pm0] at h
    linarith only [h, pm', hη]
  obtain ⟨fa, va⟩ := addM_spec m fm f0 (by
    rw [v0]
    refine (abs_add_le _ _).trans ?_
    rw [← hM, abs_of_nonneg (show (0 : ℝ) ≤ 19 / 2 ^ 67 by positivity)]
    exact le_trans (by linarith only [aM]) big)
  rw [v0, ← hM] at va
  have ea := roundAtM_err m (M + 19 / 2 ^ 67)
  rw [← va, u_eq] at ea
  have w0 : (19 : ℝ) / 2 ^ 67 ≤ (nfW wc : ℝ) := by rw [eW]; linarith only [pm0]
  have h63 : (1 : ℝ) / 2 ^ 63 ≤ (nfW wc : ℝ) := le_trans (by norm_num) w0
  have aW : |M + 19 / 2 ^ 67| ≤ 2 * (nfW wc : ℝ) := by
    have h := abs_le_of_sub em
    rw [abs_of_nonneg pm0] at h
    have h2 := abs_add_le M (19 / 2 ^ 67)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 19 / 2 ^ 67 by positivity)] at h2
    linarith only [h, h2, eW, w0, hη, pm0, hd]
  refine ⟨fa, ?_, h63⟩
  have tri := abs_sub_le (val (nfK m (f64w wc))) (M + 19 / 2 ^ 67) (nfW wc : ℝ)
  have e2 : M + 19 / 2 ^ 67 - (nfW wc : ℝ) = M - d * (3 / 2 ^ 54) := by rw [eW]; ring
  rw [e2] at tri
  change |val (nfK m (f64w wc)) - _| ≤ _ at ea
  have pm2 : d * (3 / 2 ^ 54) ≤ (nfW wc : ℝ) := by rw [eW]; linarith only [show (0 : ℝ) ≤ 19 / 2 ^ 67 by positivity]
  have hη2 : η ≤ (nfW wc : ℝ) / 2 ^ 100 := by
    refine hη.trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right h63 (by norm_num))
    norm_num
  linarith only [tri, ea, em, aW, pm2, hη2, h63]

theorem nfK_near (m : Mode) {wc : ℕ} (fc : isFinW wc = true) (c1 : 1 ≤ dq wc) (c2 : dq wc ≤ 7 / 6) :
    KNear wc (nfK m (f64w wc)) :=
  ⟨(k_near m fc c1 c2).1, (k_near m fc c1 c2).2.1⟩

/-- The factor as one FMA, `E0` the word of `nfE0 - nfEk`. -/
theorem fmaK_near (m : Mode) {wc E0 : ℕ} (h0 : isFinW E0 = true) (e0 : dq E0 = dq nfE0 - dq nfEk)
    (fc : isFinW wc = true) (c1 : 1 ≤ dq wc) (c2 : dq wc ≤ 7 / 6) :
    KNear wc (ExecFloat.Binary.fma (f64w wc) (f64w nfEk) (f64w E0) m) := by
  obtain ⟨fw, vw⟩ := of_decodes (decodes_dq fc)
  obtain ⟨fk, vk⟩ := w_ek
  obtain ⟨f0, v0⟩ := of_decodes (decodes_dq h0)
  have c1' : (1 : ℝ) ≤ dq wc := by exact_mod_cast c1
  have c2' : (dq wc : ℝ) ≤ 7 / 6 := by have := (Rat.cast_le (K := ℝ)).2 c2; push_cast at this; exact this
  change val (f64w wc) = dq wc at vw
  change val (f64w E0) = dq E0 at v0
  have eW : val (f64w wc) * val (f64w nfEk) + val (f64w E0) = nfW wc := by
    rw [vw, vk, v0, e0]; unfold nfW; push_cast; ring
  have w63 := nfW_ge c1
  have w1 : (nfW wc : ℝ) ≤ 1 := by
    unfold nfW; rw [ek_val, e0_val]; push_cast; linarith only [c2']
  have w0 : (0 : ℝ) ≤ nfW wc := le_trans (by positivity) w63
  obtain ⟨f, v⟩ := fmaM_val m fw fk f0 (by
    rw [eW, abs_of_nonneg w0]; exact w1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  rw [v, eW]
  refine (roundAtM_err m _).trans ?_
  rw [u_eq, abs_of_nonneg w0]
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  norm_num at hη w63 ⊢; linarith only [hη, w63]

/-- The error that the test allows, for a row that passes its checks. -/
theorem nfB_le {wc : ℕ} (hW : nfW wc ≤ 1 / 2 ^ 55) (c1 : 1 ≤ dq wc) : (nfB wc : ℝ) ≤ 1 / 2 ^ 55 := by
  have h := (Rat.cast_le (K := ℝ)).2 hW
  have w63 := nfW_ge c1
  have eB : (nfB wc : ℝ) = nfW wc * 997 / 1000 - 36 / 2 ^ 69 := by unfold nfB; push_cast; ring
  push_cast at h
  rw [eB]; norm_num at h w63 ⊢; linarith only [h, w63]

/-- `NearDD` from a kernel pair and the width of a row. -/
theorem nearK {wc : ℕ} {k : Binary64} (hk : KNear wc k) (c1 : 1 ≤ dq wc)
    (hB : 0 ≤ nfB wc) (hW : nfW wc ≤ 1 / 2 ^ 55) {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hv : |val h + val l - v| ≤ nfB wc * |v|) (hl : |val l| ≤ 1 / 4000 * |v|)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |v|) (h2 : |v| ≤ 2 ^ (900 : ℤ)) :
    NearDD k h l v (val k) (nfB wc) := by
  obtain ⟨fk, ek⟩ := hk
  have w63 := nfW_ge c1
  have hW' : (nfW wc : ℝ) ≤ 1 / 2 ^ 55 := by
    have := (Rat.cast_le (K := ℝ)).2 hW; push_cast at this; exact this
  have eB : (nfB wc : ℝ) = nfW wc * 997 / 1000 - 36 / 2 ^ 69 := by unfold nfB; push_cast; ring
  obtain ⟨k1, k2⟩ := abs_le.1 ek
  have w0 : (0 : ℝ) ≤ nfW wc := le_trans (by positivity) w63
  refine ⟨fh, fl, fk, rfl, ?_, by exact_mod_cast hB, ?_, hv, hl, h1, h2⟩
  · linarith only [k2, hW', w0]
  · rw [eB]; linarith only [k1, w0]

/-! ## The rows -/

/-- The check of the rows. -/
structure NfRowsOK (f : Bool) (T : List (BitVec 64)) : Prop where
  cells : ∀ j : ℕ, 1 ≤ j → j < 96 → ∃ C : RowC,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    nfRowOK f (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP = true
  zero : ∃ N n m e₁, nfZeroOK f (rowW T (BitVec.ofNat 32 0 <<< 4) (BitVec.ofNat 32 0 <<< 4))
    (rwAt T (BitVec.ofNat 32 0 <<< 4) 12) N n m e₁ = true

private theorem erf_le_one (x : ℝ) : |erf x| ≤ 1 := by
  have h1 := FloatLib.Numerics.erf_lt_one x
  have h2 := FloatLib.Numerics.erf_lt_one (-x)
  rw [erf_neg] at h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- The row at a cell. -/
theorem nfCell_near (f : Bool) (m : Mode) {ws : List ℕ} {wc j : ℕ} {C : RowC} {k : Binary64}
    (hK : isFinW wc = true → 1 ≤ dq wc → dq wc ≤ 7 / 6 → KNear wc k) (hp : polyOK j ws C = true)
    (h : nfRowOK f ws wc C.s0 C.eP = true) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 32)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) :
    ∃ e B, B ≤ 1 / 2 ^ 55 ∧ |val (rowKerM f m ws z z).2| ≤ 1 / 2 ^ 48 * |erf (j / 16 + val z)| ∧
      NearDD k (rowKerM f m ws z z).1 (rowKerM f m ws z z).2 (erf (j / 16 + val z)) e B := by
  unfold nfRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, f10⟩, f11⟩, fc⟩, c1⟩, c2⟩, hB⟩, hW⟩, hk⟩ := h
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i Er Lm hkb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hlo, hE⟩, hL⟩ := hk
  have hfin : rowFin ws = true := by
    simp only [polyOK, Bool.and_eq_true] at hp; exact hp.1.1.1
  have hZ := rowZ_good fz hz hg
  obtain ⟨fs, fl, k1, k2⟩ := kerM_close f m rowCfg_ok hl hkb hZ hZ
  rw [pow_zero, mul_one] at k1 k2
  have hP : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have h1 := rowP_eq hfin (z := val z) (σ := 1)
    rwa [one_mul, one_mul] at h1
  rw [hP, wv_dq f10, wv_dq f11] at k1
  have hq := polyOK_spec hp hz
  set v := erf (j / 16 + val z) with hv
  have hpa := abs_pv_le (r := 1 / 32) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  set lo : ℚ := |C.s0| - pabs (rowPoly ws) (1 / 32) - C.eP with hlodef
  have hlo' : (1 : ℝ) / 2 ^ 20 ≤ lo := by
    have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this ⊢; exact this
  have hlv : (lo : ℝ) ≤ |v| := by
    have a1 := abs_sub_abs_le_abs_sub (C.s0 : ℝ) v
    have a2 := abs_sub_le (C.s0 : ℝ) (v - pv (rowPoly ws) (val z)) v
    rw [show v - pv (rowPoly ws) (val z) - v = -pv (rowPoly ws) (val z) by ring, abs_neg] at a2
    have a3 : |(C.s0 : ℝ) - (v - pv (rowPoly ws) (val z))| ≤ C.eP := by
      rw [show (C.s0 : ℝ) - (v - pv (rowPoly ws) (val z)) = pv (rowPoly ws) (val z) - (v - C.s0) by ring]
      exact hq
    have e : (lo : ℝ) = |(C.s0 : ℝ)| - pabs (rowPoly ws) (1 / 32) - C.eP := by rw [hlodef]; push_cast; ring
    linarith only [a1, a2, a3, hpa, e]
  have hE' : (Er : ℝ) / 2 ^ 256 + |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.s0| + C.eP ≤
      nfB wc * lo := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this ⊢; exact this
  have hL' : (Lm : ℝ) / 2 ^ 256 ≤ lo / 2 ^ 48 := by
    have := (Rat.cast_le (K := ℝ)).2 hL; push_cast at this ⊢; exact this
  have hB' : (0 : ℝ) ≤ nfB wc := by exact_mod_cast hB
  have hr : |val (rowKerM f m ws z z).2| ≤ 1 / 2 ^ 48 * |v| := by
    norm_num at hL' k2 ⊢; linarith only [k2, hL', hlv]
  refine ⟨_, _, nfB_le hW c1, hr, nearK (hK fc c1 c2) c1 hB hW fs fl ?_ ?_ ?_ ?_⟩
  · have t1 := abs_sub_le (val (rowKerM f m ws z z).1 + val (rowKerM f m ws z z).2)
      ((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + pv (rowPoly ws) (val z)) v
    have t2 : |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + pv (rowPoly ws) (val z) - v| ≤
        |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.s0| + C.eP := by
      have := abs_add_le ((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.s0) (pv (rowPoly ws) (val z) - (v - C.s0))
      rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.s0 + (pv (rowPoly ws) (val z) - (v - C.s0)) =
        dq (ws.getD 10 0) + dq (ws.getD 11 0) + pv (rowPoly ws) (val z) - v by ring] at this
      linarith only [this, hq]
    have t3 := mul_le_mul_of_nonneg_left hlv hB'
    linarith only [t1, t2, t3, k1, hE']
  · norm_num at hr ⊢; linarith only [hr, abs_nonneg v]
  · refine le_trans ?_ hlv
    refine le_trans ?_ hlo'
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact (erf_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))

/-- The row at zero. -/
theorem nfZero_near (f : Bool) (m : Mode) {ws : List ℕ} {wc N n mm : ℕ} {e₁ : ℚ} {k : Binary64}
    (hK : isFinW wc = true → 1 ≤ dq wc → dq wc ≤ 7 / 6 → KNear wc k) (h : nfZeroOK f ws wc N n mm e₁ = true)
    {z : Binary64} (fz : Fin64 z) (hz0 : 1 / 2 ^ 30 ≤ |val z|) (hz : |val z| ≤ 1 / 32)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) :
    ∃ e B, B ≤ 1 / 2 ^ 55 ∧ |val (rowKerM f m ws z z).2| ≤ 1 / 2 ^ 48 * |erf (val z)| ∧
      NearDD k (rowKerM f m ws z z).1 (rowKerM f m ws z z).2 (erf (val z)) e B := by
  unfold nfZeroOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hfin⟩, f0⟩, f1⟩, fc⟩, hm⟩, hev⟩, c1⟩, c2⟩, hB⟩, hW⟩, he1⟩, hk⟩ := h
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i Er Lm hkb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hlo, hE⟩, hL⟩ := hk
  have x0 : 0 < |val z| := lt_of_lt_of_le (by positivity) hz0
  have hzn : val z ≠ 0 := abs_pos.1 x0
  have hS := SL.S_eq
  have ok : zeroCfg.Ok |val z| := by
    refine ⟨abs_nonneg _, hz.trans (by norm_num), ?_, .inr ?_⟩
    · rw [hS]; unfold zeroCfg; push_cast
      have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      exact this.trans (le_of_eq (by norm_num))
    · unfold zeroCfg
      have := mul_le_mul_of_nonneg_right hz0 (show (0 : ℝ) ≤ 2 ^ 30 by positivity)
      exact (le_of_eq (by norm_num)).trans this
  have hZ : zeroZ.Good |val z| z (val z) := by
    refine ⟨fz, ?_, ?_, by simp [zeroZ], fun _ => hg⟩ <;> rw [hS] <;> unfold zeroZ <;> push_cast <;>
      rw [pow_one, mul_comm] <;> norm_num
  obtain ⟨fs, fl, k1, k2⟩ := kerM_close f m ok hl hkb hZ hZ
  rw [pow_one] at k1 k2
  have ev : ∀ i ∈ [2, 4, 6, 8, 10, 11], ((dq (ws.getD i 0) : ℚ) : ℝ) = 0 := fun i hi => by
    have := of_decide_eq_true (List.all_eq_true.1 hev i hi); exact_mod_cast this
  have hP : rowP ws (val z) (val z) = val z * pv (zeroPoly ws) (val z ^ 2) := by
    have h1 := rowP_eq hfin (z := val z) (σ := 1)
    rw [one_mul, one_mul] at h1
    rw [h1]; unfold rowPoly zeroPoly
    simp only [pv_cons, pv_nil]
    rw [ev 2 (by simp), ev 4 (by simp), ev 6 (by simp), ev 8 (by simp)]
    push_cast; ring
  rw [wv_dq f0, wv_dq f1, ev 10 (by simp), ev 11 (by simp), hP, zero_add, zero_add] at k1
  have hW2 : val z ^ 2 ≤ 1 / 1024 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ x0.le hz 2).trans (by norm_num)
  have hq := erf_quot (qs := zeroPoly ws) (W := 1 / 1024) (N := N) (n := n) hm hzn (by push_cast; exact hW2)
  have he1' := mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 he1) x0.le
  set lo : ℚ := (zeroPoly ws).headD 0 - pabs (0 :: (zeroPoly ws).tail) (1 / 1024) - e₁ with hlodef
  have hlo' : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hE' : (Er : ℝ) / 2 ^ 256 + e₁ ≤ nfB wc * lo := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this ⊢; exact this
  have hL' : (Lm : ℝ) / 2 ^ 256 ≤ lo / 2 ^ 48 := by
    have := (Rat.cast_le (K := ℝ)).2 hL; push_cast at this ⊢; exact this
  have hB' : (0 : ℝ) ≤ nfB wc := by exact_mod_cast hB
  have hPv : (lo : ℝ) + e₁ ≤ pv (zeroPoly ws) (val z ^ 2) := by
    have h1 := abs_pv_le (r := 1 / 1024) (s := val z ^ 2)
      (by rw [abs_of_nonneg (sq_nonneg _)]; push_cast; exact hW2) (0 :: (zeroPoly ws).tail)
    have h2 : pv (zeroPoly ws) (val z ^ 2) =
        (zeroPoly ws).headD 0 + pv (0 :: (zeroPoly ws).tail) (val z ^ 2) := by
      unfold zeroPoly; simp only [List.tail_cons, List.headD_cons, pv_cons]; push_cast; ring
    have e : (lo : ℝ) = ((zeroPoly ws).headD 0 : ℚ) - pabs (0 :: (zeroPoly ws).tail) (1 / 1024) - e₁ := by
      rw [hlodef]; push_cast; ring
    rw [h2]
    have := (abs_le.1 h1).1
    linarith only [this, e]
  have he0 : (0 : ℝ) ≤ e₁ := by
    by_contra hc
    push Not at hc
    have h1 := mul_neg_of_neg_of_pos hc x0
    linarith only [h1, he1', hq, abs_nonneg (val z * pv (zeroPoly ws) (val z ^ 2) - erf (val z))]
  have hlow : lo * |val z| ≤ |erf (val z)| := by
    have h1 := abs_sub_abs_le_abs_sub (val z * pv (zeroPoly ws) (val z ^ 2)) (erf (val z))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ pv (zeroPoly ws) (val z ^ 2) by
      linarith only [hPv, hlo', he0])] at h1
    have h2 := mul_le_mul_of_nonneg_left hPv x0.le
    linarith only [h1, h2, hq, he1']
  have hza : |val z| ≤ |erf (val z)| := le_trans (le_mul_of_one_le_left x0.le hlo') hlow
  have hr : |val (rowKerM f m ws z z).2| ≤ 1 / 2 ^ 48 * |erf (val z)| := by
    have h1 := mul_le_mul_of_nonneg_right hL' x0.le
    norm_num at h1 k2 ⊢; linarith only [h1, k2, hlow]
  refine ⟨_, _, nfB_le hW c1, hr, nearK (hK fc c1 c2) c1 hB hW fs fl ?_ ?_ ?_ ?_⟩
  · have h1 := abs_sub_le (val (rowKerM f m ws z z).1 + val (rowKerM f m ws z z).2)
      (val z * pv (zeroPoly ws) (val z ^ 2)) (erf (val z))
    have h2 := mul_le_mul_of_nonneg_right hE' x0.le
    have h3 := mul_le_mul_of_nonneg_left hlow hB'
    linarith only [h1, h2, h3, k1, hq, he1']
  · norm_num at hr ⊢; linarith only [hr, abs_nonneg (erf (val z))]
  · refine le_trans ?_ hza
    refine le_trans ?_ hz0
    rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact (erf_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))

end Mathri.Erf
