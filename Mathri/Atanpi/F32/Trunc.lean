/-
The rows of `mathri_atanpif_cr` cut short, for the `_pN` tiers of `atanpif` in scalar code: the
polynomial of the cell's row (`Mathri.Atan.Row.ker`) without its last coefficients, on the same table.

* `Mathri.Atanpi.Trunc.ops1`, `ops3`, `ops4`: `t_0 + … + t_d·r^d` for `d = 1, 3, 4`; `kerN` the kernel,
  `kIR1`, `kIR3`, `kIR4` its programs;
* `trOK`: the check of a row. The coefficient `t_d` stands for `t_d + t_(d+1)·r + …`, so the bounds of
  `Mathri.IR.SL` give the distance from the whole polynomial, which `Mathri.Atan.Row.rowOK` has compared
  with `κ·arctan`;
* `trOK_acc`: the kernel is within `N/2^M + 2^-48` of `κ·arctan|x|`, relatively.
-/
module

public import Mathri.Atan.F32.CR.Row.Red
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi.Trunc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan.Row (magn centre tabAt cellOf cellH cellC cfgS forceAVs absRunF rowW rowOK mag64 abs32)

/-! ## The programs -/

/-- Degree 1. -/
def ops1 : List SL.Op := sl% [t0, t1, r] {
  y := fma(r, t1, t0); }

/-- Degree 3. -/
def ops3 : List SL.Op := sl% [t0, t1, t2, t3, r] {
  r2 := r * r;
  c := fma(r, t3, t2);
  d := fma(r, t1, t0);
  y := fma(r2, c, d); }

/-- Degree 4. -/
def ops4 : List SL.Op := sl% [t0, t1, t2, t3, t4, r] {
  r2 := r * r;
  c := fma(r, t3, t2);
  d := fma(r, t1, t0);
  h := fma(r2, t4, c);
  y := fma(r2, h, d); }

/-- The kernel: `ops` on `t_0, …, t_d` of the row of `aw` and `r = |x| - c`. -/
def kerN (ops : List SL.Op) (d : ℕ) (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  (SL.run ops ((magn w - centre w) ::
    ((List.range (d + 1)).reverse.map fun k => SL.word (tabAt T aw k).toNat))).getD 0 (SL.word 0)

private theorem row_mod {T : List (BitVec 64)} (hT : T.length = 1024) {aw : BitVec 32}
    (haw : ((aw >>> 19) - 1952#32).toNat < 112) (k : ℕ) (hk : k < 8) :
    ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat % T.length =
      ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat := by
  rw [hT]
  apply Nat.mod_eq_of_lt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  refine Nat.or_lt_two_pow (n := 10) ?_ (by omega)
  rw [Nat.shiftLeft_eq]; omega

private theorem ops_eval (ops : List SL.Op) (n : ℕ) (pool : Nat → Binary32) {Γ : List Ty}
    (ρ : Env (SL.Ctx Γ n)) :
    (SL.compile ops n (SL.varIR (SL.after ops n) 0)).evalP pool ρ =
      (SL.run ops (SL.vals n ρ)).getD 0 (SL.word 0) := by
  rw [SL.compile_eval, SL.varIR_run]

/-- The program of degree 1, on `[w, aw, x]`. -/
def kIR1 (T : List (BitVec 64)) : Exp [.u64, .u32, .f32] .f64 :=
  .let_ (.shl (.isub (.shr (v# 1) 19) (.word 1952#32)) 3)
  (.let_ (.ofBits64 (.table T (.or (v# 0) (.word 0#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 1) (.word 1#32))))
  (.let_ (.sub64 (.ofBits64 (.and (v# 3) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.or (.and (v# 3) (.word 0x7fff000000000000#64)) (.word 0x0000800000000000#64))))
  (SL.compile (Γ := [.u32, .u64, .u32, .f32]) ops1 3 (SL.varIR (SL.after ops1 3) 0)))))

theorem kIR1_eval {T : List (BitVec 64)} (hT : T.length = 1024) (aw : BitVec 32) (w : BitVec 64)
    (x : Binary32) (haw : ((aw >>> 19) - 1952#32).toNat < 112) :
    (kIR1 T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      kerN ops1 1 T aw w := by
  simp only [kIR1, Exp.evalP, Env.get]
  rw [row_mod hT haw 0 (by norm_num), row_mod hT haw 1 (by norm_num)]
  exact ops_eval ops1 3 _ (Γ := [.u32, .u64, .u32, .f32]) _

/-- The program of degree 3, on `[w, aw, x]`. -/
def kIR3 (T : List (BitVec 64)) : Exp [.u64, .u32, .f32] .f64 :=
  .let_ (.shl (.isub (.shr (v# 1) 19) (.word 1952#32)) 3)
  (.let_ (.ofBits64 (.table T (.or (v# 0) (.word 0#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 1) (.word 1#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 2) (.word 2#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 3) (.word 3#32))))
  (.let_ (.sub64 (.ofBits64 (.and (v# 5) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.or (.and (v# 5) (.word 0x7fff000000000000#64)) (.word 0x0000800000000000#64))))
  (SL.compile (Γ := [.u32, .u64, .u32, .f32]) ops3 5 (SL.varIR (SL.after ops3 5) 0)))))))

theorem kIR3_eval {T : List (BitVec 64)} (hT : T.length = 1024) (aw : BitVec 32) (w : BitVec 64)
    (x : Binary32) (haw : ((aw >>> 19) - 1952#32).toNat < 112) :
    (kIR3 T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      kerN ops3 3 T aw w := by
  simp only [kIR3, Exp.evalP, Env.get]
  rw [row_mod hT haw 0 (by norm_num), row_mod hT haw 1 (by norm_num), row_mod hT haw 2 (by norm_num), row_mod hT haw 3 (by norm_num)]
  exact ops_eval ops3 5 _ (Γ := [.u32, .u64, .u32, .f32]) _

/-- The program of degree 4, on `[w, aw, x]`. -/
def kIR4 (T : List (BitVec 64)) : Exp [.u64, .u32, .f32] .f64 :=
  .let_ (.shl (.isub (.shr (v# 1) 19) (.word 1952#32)) 3)
  (.let_ (.ofBits64 (.table T (.or (v# 0) (.word 0#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 1) (.word 1#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 2) (.word 2#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 3) (.word 3#32))))
  (.let_ (.ofBits64 (.table T (.or (v# 4) (.word 4#32))))
  (.let_ (.sub64 (.ofBits64 (.and (v# 6) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.or (.and (v# 6) (.word 0x7fff000000000000#64)) (.word 0x0000800000000000#64))))
  (SL.compile (Γ := [.u32, .u64, .u32, .f32]) ops4 6 (SL.varIR (SL.after ops4 6) 0))))))))

theorem kIR4_eval {T : List (BitVec 64)} (hT : T.length = 1024) (aw : BitVec 32) (w : BitVec 64)
    (x : Binary32) (haw : ((aw >>> 19) - 1952#32).toNat < 112) :
    (kIR4 T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw (.cons x .nil))) =
      kerN ops4 4 T aw w := by
  simp only [kIR4, Exp.evalP, Env.get]
  rw [row_mod hT haw 0 (by norm_num), row_mod hT haw 1 (by norm_num), row_mod hT haw 2 (by norm_num), row_mod hT haw 3 (by norm_num), row_mod hT haw 4 (by norm_num)]
  exact ops_eval ops4 6 _ (Γ := [.u32, .u64, .u32, .f32]) _

/-! ## The check -/

/-- `|t_(d+1)·r + t_(d+2)·r² + …| ≤ tailE` in units of `2^-256`, for `|r| ≤ H/2^10`. -/
def tailE (H : ℕ) : List SL.AV → ℕ
  | [] => 0
  | a :: l => (a.m + tailE H l) * H / 2 ^ 10 + 1

/-- The check of a row of the words `ws` in the cell `i`: relative error at most `N/2^M`. -/
def trOKw (ops : List SL.Op) (d N M i : ℕ) (ws : List ℕ) : Bool :=
  match (do
    let hi ← (ws.drop (d + 1)).mapM SL.cst
    let a ← forceAVs hi fun hi => Poly.forceN (tailE (cellH i) hi) (SL.cstE (ws.getD d 0))
    let lo ← (ws.take d).reverse.mapM SL.cst
    forceAVs ({ m := cellH i * 2 ^ 246, l := 0, e := 0, p := 0, g := 28 } :: a :: lo) (absRunF cfgS ops)) with
  | some (y :: _) => y.p == 0 && decide (y.e * 2 ^ M ≤ N * y.l)
  | _ => false

/-- The check of the row `i`. -/
def trOK (ops : List SL.Op) (d N M : ℕ) (T : List (BitVec 64)) (i : ℕ) : Bool :=
  trOKw ops d N M i (rowW T i)

/-- The checks of `f` rows from the row `i` on, in one pass: an index into the table costs the kernel its
length. -/
def trAll (ops : List SL.Op) (d N M : ℕ) : ℕ → ℕ → List (BitVec 64) → Bool
  | 0, _, _ => true
  | f + 1, i, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l =>
    Atan.Row.forceWs [a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat]
      (trOKw ops d N M i) && Poly.forceN (i + 1) fun i => trAll ops d N M f i l
  | _ + 1, _, _ => false

theorem trAll_spec {ops : List SL.Op} {d N M : ℕ} : ∀ (f i : ℕ) (l : List (BitVec 64)),
    trAll ops d N M f i l = true → ∀ j < f, trOKw ops d N M (i + j) (rowW l j) = true
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | f + 1, i, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l, h, j, hj => by
    simp only [trAll, Poly.forceN_eq, Atan.Row.forceWs_eq, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := trAll_spec f (i + 1) l h.2 j (by omega)
      rw [show i + (j + 1) = i + 1 + j by ring]
      exact this
  | f + 1, _, [], h, _, _ | f + 1, _, [_], h, _, _ | f + 1, _, [_, _], h, _, _ | f + 1, _, [_, _, _], h, _, _
  | f + 1, _, [_, _, _, _], h, _, _ | f + 1, _, [_, _, _, _, _], h, _, _
  | f + 1, _, [_, _, _, _, _, _], h, _, _ | f + 1, _, [_, _, _, _, _, _, _], h, _, _ => by simp [trAll] at h

/-- The rows of a table that passes. -/
theorem trAll_ok {ops : List SL.Op} {d N M : ℕ} {T : List (BitVec 64)} (h : trAll ops d N M 112 0 T = true) :
    ∀ i < 112, trOK ops d N M T i = true := fun i hi => by
  have := trAll_spec _ _ _ h i hi
  rwa [Nat.zero_add] at this

/-- `w_0 + w_1·r + …`. -/
noncomputable def hor (r : ℝ) : List ℕ → ℝ
  | [] => 0
  | w :: l => val (SL.word w) + r * hor r l

/-- `w_0 + w_1·r + … + X·r^n`. -/
noncomputable def horL (r X : ℝ) : List ℕ → ℝ
  | [] => X
  | w :: l => val (SL.word w) + r * horL r X l

private theorem hor_append (r : ℝ) (l2 : List ℕ) : ∀ l1 : List ℕ, hor r (l1 ++ l2) = horL r (hor r l2) l1
  | [] => rfl
  | w :: l => by simp only [List.cons_append, hor, horL, hor_append r l2 l]

private theorem tail_spec {H : ℕ} {r : ℝ} (hr : |r| ≤ H / 2 ^ 10) : ∀ (ws : List ℕ) (as : List SL.AV),
    ws.mapM SL.cst = some as → |r * hor r ws| * SL.S ≤ tailE H as
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp [hor, tailE]
  | w :: l, as, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    have ih := tail_spec hr l bs hb
    obtain ⟨-, G⟩ := SL.cst_good (ρ := 1) w ha
    have hm := G.m
    rw [one_pow, mul_one] at hm
    have hS := SL.S_pos
    simp only [hor, tailE]
    have h1 : |val (SL.word w) + r * hor r l| * SL.S ≤ ((a.m + tailE H bs : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right (abs_add_le (val (SL.word w)) (r * hor r l)) hS.le
      linarith only [this, hm, ih]
    have h2 := mul_le_mul hr h1 (by positivity) (by positivity)
    have h3 := Nat.lt_div_mul_add (a := (a.m + tailE H bs) * H) (b := 2 ^ 10) (by norm_num)
    have h4 : (((a.m + tailE H bs) * H : ℕ) : ℝ) ≤
        (((a.m + tailE H bs) * H / 2 ^ 10 + 1 : ℕ) : ℝ) * 2 ^ 10 := by
      have : (a.m + tailE H bs) * H ≤ ((a.m + tailE H bs) * H / 2 ^ 10 + 1) * 2 ^ 10 := by
        generalize (a.m + tailE H bs) * H = z at h3 ⊢
        omega
      exact_mod_cast this
    rw [abs_mul, mul_assoc]
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h4
    push_cast; ring

private theorem mapM_goods : ∀ (ws : List ℕ) (as : List SL.AV), ws.mapM SL.cst = some as →
    SL.Goods 1 as (ws.map SL.word) (ws.map fun w => val (SL.word w))
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: l, as, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    exact ⟨SL.cst_good _ ha, mapM_goods l bs hb⟩

private theorem len8 {ws : List ℕ} (h : ws.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, ws = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  match ws, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

/-- `ops` computes the polynomial of degree `d`, but for rounding. -/
def Ideal (ops : List SL.Op) (d : ℕ) : Prop :=
  ∀ (ws : List ℕ), ws.length = 8 → ∀ (r : Binary64) (X : ℝ),
    (SL.irun ops (r :: SL.word (ws.getD d 0) :: (ws.take d).reverse.map SL.word)
      (val r :: X :: (ws.take d).reverse.map fun w => val (SL.word w))).getD 0 0 =
      horL (val r) X (ws.take d)

/-- **A row that passes**: the short polynomial against the whole one. -/
theorem trOKw_spec {ops : List SL.Op} {d N M i : ℕ} {ws : List ℕ} (hd : d < 8) (hid : Ideal ops d)
    (hws : ws.length = 8) (h : trOKw ops d N M i ws = true) {r : Binary64} (hr : Fin64 r)
    (hb : |val r| ≤ cellH i / 2 ^ 10) {n : ℤ} (hn : val r * 2 ^ 28 = n) :
    let y := (SL.run ops (r :: SL.word (ws.getD d 0) :: (ws.take d).reverse.map SL.word)).getD 0 (SL.word 0)
    Fin64 y ∧ |val y - hor (val r) ws| ≤ N / 2 ^ M * |hor (val r) ws| := by
  intro y
  unfold trOKw at h
  simp only [Atan.Row.forceAVs_eq, Poly.forceN_eq, Atan.Row.absRunF_eq] at h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i Y rs hsome
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsome
  obtain ⟨hi, hhi, a, ha, lo, hlo, hrun⟩ := hsome
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hp, hle⟩ := h
  have hS := SL.S_pos
  have hSe := SL.S_eq
  have okc : cfgS.Ok 1 := ⟨zero_le_one, le_rfl, by rw [hSe]; norm_num [cfgS], .inr (by norm_num [cfgS])⟩
  have hrG : ({ m := cellH i * 2 ^ 246, l := 0, e := 0, p := 0, g := 28 } : SL.AV).Good 1 r (val r) := by
    refine ⟨hr, ⟨?_, ?_, ?_, fun _ => ⟨n, hn⟩⟩⟩
    · rw [hSe, pow_zero, mul_one]
      push_cast
      have := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      refine this.trans (le_of_eq (by ring))
    · simp only [Nat.cast_zero, zero_mul]; positivity
    · simp
  have ht := tail_spec hb _ _ hhi
  have hsplit : ws = ws.take d ++ ws.getD d 0 :: ws.drop (d + 1) := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := len8 hws
    interval_cases d <;> rfl
  have hX : a.Good 1 (SL.word (ws.getD d 0)) (hor (val r) (ws.getD d 0 :: ws.drop (d + 1))) := by
    refine SL.cstE_good ha ?_
    simp only [hor]
    rwa [show val (SL.word (ws.getD d 0)) - (val (SL.word (ws.getD d 0)) + val r * hor (val r) (ws.drop (d + 1))) =
      -(val r * hor (val r) (ws.drop (d + 1))) by ring, abs_neg]
  have G : SL.Goods 1 ({ m := cellH i * 2 ^ 246, l := 0, e := 0, p := 0, g := 28 } :: a :: lo)
      (r :: SL.word (ws.getD d 0) :: (ws.take d).reverse.map SL.word)
      (val r :: hor (val r) (ws.getD d 0 :: ws.drop (d + 1)) ::
        (ws.take d).reverse.map fun w => val (SL.word w)) := ⟨hrG, hX, mapM_goods _ _ hlo⟩
  obtain ⟨fy, H⟩ := SL.absRun_last okc G hrun
  rw [hid ws hws, ← hor_append, ← hsplit] at H
  obtain ⟨-, hl, he, -⟩ := H
  rw [hp, pow_zero, mul_one] at hl he
  refine ⟨fy, ?_⟩
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have hle' : (Y.e : ℝ) * 2 ^ M ≤ N * Y.l := by exact_mod_cast hle
  have h3 : |val y - hor (val r) ws| * SL.S ≤ (N / 2 ^ M * |hor (val r) ws|) * SL.S := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hM]
    have h4 := mul_le_mul_of_nonneg_right he hM.le
    have h5 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)
    linarith only [h4, h5, hle']
  exact le_of_mul_le_mul_right h3 hS

/-! ## The accuracy -/

/-- **The kernel** at the word of a magnitude in `[2^-5, 4)`. -/
theorem trOK_acc {ops : List SL.Op} {d N M : ℕ} (hd : d < 8) (hid : Ideal ops d) {T : List (BitVec 64)}
    (ht : ∀ i < 112, trOK ops d N M T i = true) (hNM : N ≤ 2 ^ M) {M' : ℕ} (hM' : 49 ≤ M') {k0 : ℤ} {ek : ℕ}
    (h : ∀ i < 112, rowOK M' k0 ek T i = true) {κ : ℝ} (hκ : |κ * 2 ^ 256 - k0| ≤ (ek : ℝ))
    (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {aw : BitVec 32} (hw0 : 0x3d000000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x40800000) {W : BitVec 64} (hW : W.toNat % 2 ^ 63 = mag64 aw.toNat) :
    Fin64 (kerN ops d T aw W) ∧ |val (kerN ops d T aw W) - κ * Real.arctan (abs32 aw.toNat)| ≤
        (N / 2 ^ M + 1 / 2 ^ 48) * (κ * Real.arctan (abs32 aw.toNat)) := by
  obtain ⟨hi, x, hx, fr, vr, ⟨n, hn⟩, ha⟩ := Atan.Row.red_spec hw0 hw1 hW
  obtain ⟨-, hA, -, hQ⟩ := Atan.Row.rowOK_spec (h _ hi) hκ h0 h1 fr hx vr hn
  rw [ha] at hA hQ
  have hb : |val (magn W - centre W)| ≤ cellH (cellOf aw.toNat) / 2 ^ 10 := by
    rw [vr, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hx) (by positivity)
  have ht' := trOKw_spec hd hid (ws := rowW T (cellOf aw.toNat)) rfl (ht _ hi) fr hb hn
  replace hQ : |hor (val (magn W - centre W)) (rowW T (cellOf aw.toNat)) - κ * Real.arctan (abs32 aw.toNat)| ≤
      1 / 2 ^ M' * (κ * Real.arctan (abs32 aw.toNat)) := by
    simpa only [rowW, List.map_cons, List.map_nil, hor, mul_zero, add_zero] using hQ
  have ek : kerN ops d T aw W = (SL.run ops ((magn W - centre W) ::
      SL.word ((rowW T (cellOf aw.toNat)).getD d 0) ::
        ((rowW T (cellOf aw.toNat)).take d).reverse.map SL.word)).getD 0 (SL.word 0) := by
    have e : ∀ k < 8, SL.word (tabAt T aw k).toNat = SL.word (T.getD (8 * cellOf aw.toNat + k) 0).toNat :=
      fun k hk => by rw [Atan.Row.tabAt_eq T hw0 hw1 hk]
    unfold kerN
    congr 3
    interval_cases d <;>
      simp [rowW, List.range_succ, e]
  rw [ek]
  obtain ⟨fy, hy⟩ := ht'
  refine ⟨fy, ?_⟩
  generalize κ * Real.arctan (abs32 aw.toNat) = A at *
  generalize hor (val (magn W - centre W)) (rowW T (cellOf aw.toNat)) = Q at *
  have hMM : (1 : ℝ) / 2 ^ M' ≤ 1 / 2 ^ 49 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hM')
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_right hMM hA.le)
  have hN1 : (N : ℝ) / 2 ^ M ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hNM)
  have hN0 : (0 : ℝ) ≤ N / 2 ^ M := by positivity
  have hQa : |Q| ≤ A + 1 / 2 ^ 49 * A := by
    have := abs_sub_abs_le_abs_sub Q A
    rw [abs_of_pos hA] at this
    linarith only [this, hQ']
  have h3 := abs_sub_le (val ((SL.run ops ((magn W - centre W) ::
      SL.word ((rowW T (cellOf aw.toNat)).getD d 0) ::
        ((rowW T (cellOf aw.toNat)).take d).reverse.map SL.word)).getD 0 (SL.word 0))) Q A
  have h4 := mul_le_mul_of_nonneg_left hQa hN0
  have h5 := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ 1 / 2 ^ 49 * A)
  linarith only [h3, h4, h5, hy, hQ']

theorem ideal1 : Ideal ops1 1 := by
  intro ws hws r X
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := len8 hws
  simp [ops1, SL.irun, SL.Op.ideal, SL.Arg.ideal, horL]
  ring

theorem ideal3 : Ideal ops3 3 := by
  intro ws hws r X
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := len8 hws
  simp [ops3, SL.irun, SL.Op.ideal, SL.Arg.ideal, horL]
  ring

theorem ideal4 : Ideal ops4 4 := by
  intro ws hws r X
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := len8 hws
  simp [ops4, SL.irun, SL.Op.ideal, SL.Arg.ideal, horL]
  ring

end Mathri.Atanpi.Trunc
