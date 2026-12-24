/-
The fast kernel of the correctly rounded binary64 `sin`: the faithful kernel's leading part, with the
second-order terms kept as double-doubles so that the result `h + l` is within about `2^-79` of
`sin(a + rh + rl)` (measured; `c64FK_spec` proves `2^-74·(|sh| + |rh|) + 2^-125`).

With a table entry `sh + sl ≈ S = sin a`, `ch + cl ≈ C = cos a`, `a = jπ/128`, and the reduced
argument `rh + rl`:

    z = rh·rh;  ze = fma(rh, rh, -z)                     z + ze ≈ rh²
    p = ch·rh;  pe = fma(ch, rh, -p)                     p + pe = ch·rh
    s0 = sh + p;  se = (sh - s0) + p                     s0 + se = sh + p
    hs = -sh/2;  w = hs·z;  we = fma(hs, z, -w)          w + we ≈ -sh·z/2
    m = rh·z;  me = fma(rh, z, -m)                       m + me ≈ rh·z
    n = m·S1h; ne = fma(m, S1h, -n)                      n + ne ≈ m·S1h
    v = ch·n;  ve = fma(ch, n, -v)                       v + ve ≈ ch·n
    h1 = s0 + w; l1 = (s0 - h1) + w                      Fast2Sum (Sterbenz)
    h  = h1 + v; l2 = (h1 - h) + v                       Fast2Sum (Sterbenz)
    pcs = (z·z)·(C2 + z(C3 + z·C4))                      ≈ cos rh - 1 + rh²/2
    pss = m·(z·(S2 + z(S3 + z·S4)))                      ≈ sin rh - rh + rh³/6
    tc = sh·pcs + hs·ze - sh·(rh·rl) + (-sl/2)·z + we
    ts = ch·((pss + ((me + rh·ze)·S1h + m·S1l + ne)) + (-z/2)·rl) + cl·n + ve
    t0 = ((sl + se) + (cl·rh + pe)) + ch·rl
    l  = (l1 + l2) + (t0 + (tc + ts))

`S1h + S1l ≈ -1/6`. The error analysis writes each rounding as a bounded error term: the exact
transformations are only needed where a rounding error would not be small (`d1_eft` for `p`, `pe`,
`s0`, `se`; Sterbenz for `s0 - h1` and `h1 - h`), elsewhere the rounding of an error term is a
second-order error.
-/
module

import Mathri.Sin.F64.Kernel
import Mathri.Real.CosTaylor
import Mathri.Sin.F32.CR.Poly
public import Mathri.F64.Err
public import Mathri.F64.FmaN
import Mathri.Sin.F32.P0.Faithful

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The kernel: `(h, l)`. -/
def c64FKS (NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64) : Binary64 × Binary64 :=
  let z := rh * rh
  let ze := ExecFloat.Binary.fma rh rh (-z)
  let p := ch * rh
  let pe := ExecFloat.Binary.fma ch rh (-p)
  let s0 := sh + p
  let se := (sh - s0) + p
  let hs := NH * sh
  let w := hs * z
  let we := ExecFloat.Binary.fma hs z (-w)
  let m := rh * z
  let me := ExecFloat.Binary.fma rh z (-m)
  let n := m * S1h
  let ne := ExecFloat.Binary.fma m S1h (-n)
  let v := ch * n
  let ve := ExecFloat.Binary.fma ch n (-v)
  let h1 := s0 + w
  let l1 := (s0 - h1) + w
  let h2 := h1 + v
  let l2 := (h1 - h2) + v
  let pcs := (z * z) * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z C4 C3) C2
  let pss := m * (z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z S4 S3) S2)
  let tc := ExecFloat.Binary.fma sh pcs (ExecFloat.Binary.fma hs ze
    (ExecFloat.Binary.fma (-sh) (rh * rl) (ExecFloat.Binary.fma (NH * sl) z we)))
  let ts := ExecFloat.Binary.fma ch ((pss + ExecFloat.Binary.fma (me + rh * ze) S1h
    (ExecFloat.Binary.fma m S1l ne)) + (NH * z) * rl) (ExecFloat.Binary.fma cl n ve)
  let t0 := ((sl + se) + ExecFloat.Binary.fma cl rh pe) + ch * rl
  (h2, (l1 + l2) + (t0 + (tc + ts)))

/-- The kernel with FMA, or without it (`nf`): the exact products by `fmsN` (Dekker's product), the
other `fma`s by `fmaN` (a product and a sum). With FMA it is `c64FKS`. -/
def c64FKSN (nf : Bool) (NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64) :
    Binary64 × Binary64 :=
  let z := rh * rh
  let ze := fmsN nf rh rh z
  let p := ch * rh
  let pe := fmsN nf ch rh p
  let s0 := sh + p
  let se := (sh - s0) + p
  let hs := NH * sh
  let w := hs * z
  let we := fmsN nf hs z w
  let m := rh * z
  let me := fmsN nf rh z m
  let n := m * S1h
  let ne := fmsN nf m S1h n
  let v := ch * n
  let ve := fmsN nf ch n v
  let h1 := s0 + w
  let l1 := (s0 - h1) + w
  let h2 := h1 + v
  let l2 := (h1 - h2) + v
  let pcs := (z * z) * fmaN nf z (fmaN nf z C4 C3) C2
  let pss := m * (z * fmaN nf z (fmaN nf z S4 S3) S2)
  let tc := fmaN nf sh pcs (fmaN nf hs ze (fmaN nf (-sh) (rh * rl) (fmaN nf (NH * sl) z we)))
  let ts := fmaN nf ch ((pss + fmaN nf (me + rh * ze) S1h (fmaN nf m S1l ne)) + (NH * z) * rl)
    (fmaN nf cl n ve)
  let t0 := ((sl + se) + fmaN nf cl rh pe) + ch * rl
  (h2, (l1 + l2) + (t0 + (tc + ts)))

theorem c64FKSN_false (NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64) :
    c64FKSN false NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl =
      c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl := rfl

/-! ## Small facts -/

/-- One rounding, its error bounded through a bound of the exact result. -/
theorem fk_err {x X M : ℝ} (h : |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200)
    (hM : |X| ≤ M) : |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 ∧
      |x| ≤ M + 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
  have h1 : |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith
  exact ⟨h1, by have := abs_le_of_sub h1; linarith⟩

/-- `ab + c` rounded as `P + c`, with `P` the product `ab` rounded (without FMA) or `ab` itself:
the error through bounds of `|ab|` and `|ab + c|`. -/
theorem fk_err2 {x P c X M Mp : ℝ} (hp : |P - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200)
    (h : |x - (P + c)| ≤ 1 / 9007199254740992 * |P + c| + 1 / 2 ^ 200) (hMp : |X| ≤ Mp)
    (hM : |X + c| ≤ M) :
    |x - (X + c)| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 52 * Mp + 1 / 2 ^ 198 ∧
      |x| ≤ M + 1 / 9007199254740992 * M + 1 / 2 ^ 52 * Mp + 1 / 2 ^ 198 := by
  obtain ⟨e1, -⟩ := fk_err hp hMp
  have hMp0 : 0 ≤ Mp := (abs_nonneg _).trans hMp
  have hPc : |P + c| ≤ M + (1 / 9007199254740992 * Mp + 1 / 2 ^ 200) := by
    rw [show P + c = (X + c) + (P - X) by ring]
    exact (abs_add_le _ _).trans (add_le_add hM e1)
  obtain ⟨e2, -⟩ := fk_err h hPc
  have hx : |x - (X + c)| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 52 * Mp + 1 / 2 ^ 198 := by
    rw [show x - (X + c) = (x - (P + c)) + (P - X) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, e2, hMp0]
  refine ⟨hx, ?_⟩
  have := abs_le_of_sub hx
  linarith only [this, hM]

/-- An exact transformation done with roundings: `a ≈ X`, then `b ≈ X - a`, so `a + b ≈ X` to
second order. -/
private theorem fk_eft {a b X M : ℝ} (ha : |a - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200)
    (hb : |b - (X - a)| ≤ 1 / 9007199254740992 * |X - a| + 1 / 2 ^ 200) (hM : |X| ≤ M) :
    |a + b - X| ≤ 1 / 2 ^ 106 * M + 1 / 2 ^ 199 ∧
      |b| ≤ 1 / 2 ^ 52 * M + 1 / 2 ^ 198 ∧ |a - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 ∧
      |a| ≤ M + 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  obtain ⟨ea, ba⟩ := fk_err ha hM
  have hXa : |X - a| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by rwa [abs_sub_comm]
  obtain ⟨eb, bb⟩ := fk_err hb hXa
  refine ⟨?_, by linarith, ea, ba⟩
  rw [show a + b - X = b - (X - a) by ring]
  linarith

/-- `|a·b - A·B| ≤ |a|·|b - B| + |B|·|a - A|`. -/
private theorem fk_mul {a b A B ma mB ea eb : ℝ} (ha : |a| ≤ ma) (hB : |B| ≤ mB) (hea : |a - A| ≤ ea)
    (heb : |b - B| ≤ eb) : |a * b - A * B| ≤ ma * eb + mB * ea := by
  rw [show a * b - A * B = a * (b - B) + B * (a - A) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul ha heb (abs_nonneg _) ((abs_nonneg _).trans ha)
  · exact mul_le_mul hB hea (abs_nonneg _) ((abs_nonneg _).trans hB)

/-- Bounds of sums and differences. -/
theorem fk_abs_add {x a X A : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ A) : |x + a| ≤ X + A :=
  (abs_add_le x a).trans (add_le_add hx ha)

theorem fk_abs_sub {x a X A : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ A) : |x - a| ≤ X + A :=
  (abs_sub x a).trans (add_le_add hx ha)

/-! ## `z + ze ≈ rh²` -/

private theorem fk_z {H z ze : ℝ} (hH : |H| ≤ 1 / 80)
    (ez : |z - H * H| ≤ 1 / 9007199254740992 * |H * H| + 1 / 2 ^ 200)
    (eze : |ze - (H * H - z)| ≤ 1 / 9007199254740992 * |H * H - z| + 1 / 2 ^ 200) :
    0 ≤ H * H ∧ H * H ≤ 1 / 80 * |H| ∧ |z - H * H| ≤ 1 / 2 ^ 53 * (H * H) + 1 / 2 ^ 200 ∧
      |z + ze - H * H| ≤ 1 / 2 ^ 106 * (H * H) + 1 / 2 ^ 199 ∧
      |ze| ≤ 1 / 2 ^ 52 * (H * H) + 1 / 2 ^ 198 ∧ |z| ≤ (1 + 1 / 2 ^ 53) * (H * H) + 1 / 2 ^ 200 := by
  have hX0 : 0 ≤ H * H := mul_self_nonneg H
  have hXa : |H * H| = H * H := abs_of_nonneg hX0
  have hX1 : H * H ≤ 1 / 80 * |H| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hH (abs_nonneg _)
  obtain ⟨e1, e2, e3, e4⟩ := fk_eft ez eze hXa.le
  refine ⟨hX0, hX1, by norm_num at e3 ⊢; linarith, e1, e2, by norm_num at e4 ⊢; linarith⟩

/-! ## The cosine block: `w + tc ≈ (sh + sl)·(cos(rh + rl) - 1)` -/

/-- `cos(h + l) - 1` against its expansion at `h`. -/
private theorem fk_cos_add (h l : ℝ) :
    |Real.cos (h + l) - Real.cos h + l * h| ≤ l ^ 2 / 2 + |l| ^ 3 / 6 + |l| * (|h| ^ 3 / 6) := by
  have hc := abs_cos_sub_one_le l
  have hs := abs_sin_sub_self_le l
  have hsh := abs_sin_sub_self_le h
  have e : Real.cos (h + l) - Real.cos h + l * h =
      Real.cos h * (Real.cos l - 1) - Real.sin h * (Real.sin l - l) - l * (Real.sin h - h) := by
    rw [Real.cos_add]; ring
  rw [e]
  have h1 : |Real.cos h * (Real.cos l - 1)| ≤ l ^ 2 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one h)).trans hc
  have h2 : |Real.sin h * (Real.sin l - l)| ≤ |l| ^ 3 / 6 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one h)).trans hs
  have h3 : |l * (Real.sin h - h)| ≤ |l| * (|h| ^ 3 / 6) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsh (abs_nonneg _)
  have := abs_sub (Real.cos h * (Real.cos l - 1) - Real.sin h * (Real.sin l - l)) (l * (Real.sin h - h))
  have := abs_sub (Real.cos h * (Real.cos l - 1)) (Real.sin h * (Real.sin l - l))
  linarith

/-- `|z| ≤ 1/6399`, `|z·z - X²| ≤ 2^-51·X² + 2^-198` from `z ≈ X = rh²`. -/
private theorem fk_zz {X z : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 6400)
    (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200) :
    |z| ≤ 1 / 6399 ∧ |z * z - X * X| ≤ 1 / 2 ^ 51 * (X * X) + 1 / 2 ^ 198 ∧
      |z * z| ≤ 2 * (X * X) + 1 / 2 ^ 198 := by
  have hXa : |X| = X := abs_of_nonneg hX0
  have hzb : |z| ≤ X + 1 / 2 ^ 53 * X + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; rw [hXa] at this; linarith
  have h1 := fk_mul (a := z) (b := z) (A := X) (B := X) hzb hXa.le hz hz
  have h2 : (X + 1 / 2 ^ 53 * X + 1 / 2 ^ 200) * (1 / 2 ^ 53 * X + 1 / 2 ^ 200) +
      X * (1 / 2 ^ 53 * X + 1 / 2 ^ 200) ≤ 1 / 2 ^ 51 * (X * X) + 1 / 2 ^ 198 := by
    nlinarith
  refine ⟨by linarith, h1.trans h2, ?_⟩
  have := abs_le_of_sub (h1.trans h2)
  have hXX0 := mul_nonneg hX0 hX0
  have hXX : |X * X| = X * X := abs_of_nonneg hXX0
  linarith

/-- The polynomial part of the cosine block: `pcs ≈ X²·P`, `P = C2 + X(C3 + X·C4)`, `XX = X²`. -/
private theorem fk_cos_poly {X XX z z2 yc1 c1 yc2 c2 pcs P C2 C3 C4 : ℝ} (hX0 : 0 ≤ X) (hX2 : X ≤ 1 / 6400)
    (hP : P = C2 + X * (C3 + X * C4)) (hXX0 : 0 ≤ XX)
    (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200)
    (hzz2 : |z * z - XX| ≤ 1 / 2 ^ 51 * XX + 1 / 2 ^ 198) (hzzb : |z * z| ≤ 2 * XX + 1 / 2 ^ 198)
    (ez2 : |z2 - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (hyc1 : |yc1 - z * C4| ≤ 1 / 9007199254740992 * |z * C4| + 1 / 2 ^ 200)
    (ec1 : |c1 - (yc1 + C3)| ≤ 1 / 9007199254740992 * |yc1 + C3| + 1 / 2 ^ 200)
    (hyc2 : |yc2 - z * c1| ≤ 1 / 9007199254740992 * |z * c1| + 1 / 2 ^ 200)
    (ec2 : |c2 - (yc2 + C2)| ≤ 1 / 9007199254740992 * |yc2 + C2| + 1 / 2 ^ 200)
    (epc : |pcs - z2 * c2| ≤ 1 / 9007199254740992 * |z2 * c2| + 1 / 2 ^ 200)
    (hC2 : |C2| ≤ 1 / 24) (hC3 : |C3| ≤ 1 / 719) (hC4 : |C4| ≤ 1 / 40000) :
    |P| ≤ 1 / 23 ∧ |pcs - XX * P| ≤ 1 / 2 ^ 52 * XX + 1 / 2 ^ 195 ∧
      |pcs| ≤ 1 / 22 * XX + 1 / 2 ^ 194 := by
  have hzb : |z| ≤ 1 / 6399 := (fk_zz hX0 hX2 hz).1
  have hXa : |X| ≤ 1 / 6400 := by rw [abs_of_nonneg hX0]; exact hX2
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = C3 + X * C4 := ⟨_, rfl⟩
  rw [← hP1] at hP
  have hP1b : |P1| ≤ 1 / 718 := by
    rw [hP1]
    have h1 := pm hXa hC4; have h2 := abs_add_le C3 (X * C4); linarith only [h1, h2, hC3]
  have hPb : |P| ≤ 1 / 23 := by
    rw [hP]
    have h1 := pm hXa hP1b; have h2 := abs_add_le C2 (X * P1); linarith only [h1, h2, hC2]
  have hM1 : |z * C4 + C3| ≤ 1 / 700 := by
    have h1 := pm hzb hC4; have h2 := abs_add_le (z * C4) C3; linarith only [h1, h2, hC3]
  obtain ⟨e1, b1⟩ := fk_err2 hyc1 ec1 (pm hzb hC4) hM1
  have d1 : |c1 - P1| ≤ 1 / 2 ^ 60 := by
    have h := fk_mul (a := z) (b := C4) (A := X) (B := C4) (eb := 0) hzb hC4 hz (by simp)
    rw [show c1 - P1 = (c1 - (z * C4 + C3)) + (z * C4 - X * C4) by rw [hP1]; ring]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 1 / 40000 * (1 / 2 ^ 53))
    linarith only [e1, h, this]
  have hM2 : |z * c1 + C2| ≤ 1 / 23 := by
    have h1 := pm hzb b1; have h2 := abs_add_le (z * c1) C2; linarith only [h1, h2, hC2]
  obtain ⟨e2, b2⟩ := fk_err2 hyc2 ec2 (pm hzb b1) hM2
  have d2 : |c2 - P| ≤ 1 / 2 ^ 56 := by
    have h := fk_mul (a := z) (b := c1) (A := X) (B := P1) hzb hP1b hz d1
    rw [show c2 - P = (c2 - (z * c1 + C2)) + (z * c1 - X * P1) by rw [hP]; ring]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 1 / 719 * (1 / 2 ^ 53))
    linarith only [e2, h, this]
  obtain ⟨e3, b3⟩ := fk_err ez2 hzzb
  have d3 : |z2 - XX| ≤ 1 / 2 ^ 50 * XX + 1 / 2 ^ 196 := by
    rw [show z2 - XX = (z2 - z * z) + (z * z - XX) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e3, hzz2, hXX0]
  have b3' : |z2| ≤ 3 * XX + 1 / 2 ^ 196 := by linarith only [b3, hXX0]
  have hM4 : |z2 * c2| ≤ (3 * XX + 1 / 2 ^ 196) * (1 / 22) := pm b3' (by linarith only [b2])
  obtain ⟨e4, b4⟩ := fk_err epc hM4
  have d4 : |pcs - XX * P| ≤ 1 / 2 ^ 52 * XX + 1 / 2 ^ 195 := by
    have h := fk_mul (a := z2) (b := c2) (A := XX) (B := P) b3' hPb d3 d2
    rw [show pcs - XX * P = (pcs - z2 * c2) + (z2 * c2 - XX * P) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e4, h, hXX0]
  refine ⟨hPb, d4, ?_⟩
  have h1 := abs_le_of_sub d4
  have h2 := pm (le_of_eq (abs_of_nonneg hXX0)) hPb
  linarith only [h1, h2, hXX0]

/-- The sum of the thirteen error terms of the cosine block. -/
private theorem fk_cos_sum {S a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℝ}
    (h1 : |a1| ≤ 1 / 2 ^ 106 * S + 1 / 2 ^ 199) (h2 : |a2| ≤ 1 / 2 ^ 118 * S + 1 / 2 ^ 200)
    (h3 : |a3| ≤ 1 / 2 ^ 77 * S + 1 / 2 ^ 195)
    (h4 : |a4| ≤ 1 / 2 ^ 80 * S + 1 / 2 ^ 190) (h5 : |a5| ≤ 1 / 2 ^ 100 * S + 1 / 2 ^ 190)
    (h6 : |a6| ≤ 1 / 2 ^ 100 * S + 1 / 2 ^ 190) (h7 : |a7| ≤ 1 / 2 ^ 100 * S + 1 / 2 ^ 190)
    (h8 : |a8| ≤ 1 / 2 ^ 115 * S) (h9 : |a9| ≤ 1 / 2 ^ 105 * S + 1 / 2 ^ 199)
    (h10 : |a10| ≤ 1 / 2 ^ 80 * S) (h11 : |a11| ≤ 1 / 2 ^ 77 * S) (h12 : |a12| ≤ 1 / 2 ^ 80 * S)
    (h13 : |a13| ≤ 1 / 2 ^ 80 * S) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7 - a8 + a9 - a10 - a11 - a12 + a13| ≤
      1 / 2 ^ 75 * S + 1 / 2 ^ 180 := by
  have := fk_abs_add (fk_abs_sub (fk_abs_sub (fk_abs_sub (fk_abs_add (fk_abs_sub (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
  linarith only [this, (abs_nonneg _).trans h8]

/-- **The cosine block.** `w + tc` against `(sh + sl)·(cos(rh + rl) - 1)`; with `X = rh²`. -/
private theorem fk_cos {SH SL H L X z ze hs w we z2 yc1 c1 yc2 c2 pcs a0 ya1 a1 b ya2 a2 ya3 a3 ytc tc
      C2 C3 C4 t : ℝ}
    (hH : |H| ≤ 1 / 80) (ht1 : t ≤ 1 / 2 ^ 75) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|)
    (hXd : X = H * H) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 80 * |H|)
    (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200)
    (hzz : |z + ze - X| ≤ 1 / 2 ^ 106 * X + 1 / 2 ^ 199) (hze : |ze| ≤ 1 / 2 ^ 52 * X + 1 / 2 ^ 198)
    (hhs : hs = -1 / 2 * SH)
    (ew : |w - hs * z| ≤ 1 / 9007199254740992 * |hs * z| + 1 / 2 ^ 200)
    (ewe : |we - (hs * z - w)| ≤ 1 / 9007199254740992 * |hs * z - w| + 1 / 2 ^ 200)
    (ez2 : |z2 - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (hyc1 : |yc1 - z * C4| ≤ 1 / 9007199254740992 * |z * C4| + 1 / 2 ^ 200)
    (ec1 : |c1 - (yc1 + C3)| ≤ 1 / 9007199254740992 * |yc1 + C3| + 1 / 2 ^ 200)
    (hyc2 : |yc2 - z * c1| ≤ 1 / 9007199254740992 * |z * c1| + 1 / 2 ^ 200)
    (ec2 : |c2 - (yc2 + C2)| ≤ 1 / 9007199254740992 * |yc2 + C2| + 1 / 2 ^ 200)
    (epc : |pcs - z2 * c2| ≤ 1 / 9007199254740992 * |z2 * c2| + 1 / 2 ^ 200)
    (ea0 : |a0 - -1 / 2 * SL| ≤ 1 / 9007199254740992 * |-1 / 2 * SL| + 1 / 2 ^ 200)
    (hya1 : |ya1 - a0 * z| ≤ 1 / 9007199254740992 * |a0 * z| + 1 / 2 ^ 200)
    (ea1 : |a1 - (ya1 + we)| ≤ 1 / 9007199254740992 * |ya1 + we| + 1 / 2 ^ 200)
    (eb : |b - H * L| ≤ 1 / 9007199254740992 * |H * L| + 1 / 2 ^ 200)
    (hya2 : |ya2 - -SH * b| ≤ 1 / 9007199254740992 * |-SH * b| + 1 / 2 ^ 200)
    (ea2 : |a2 - (ya2 + a1)| ≤ 1 / 9007199254740992 * |ya2 + a1| + 1 / 2 ^ 200)
    (hya3 : |ya3 - hs * ze| ≤ 1 / 9007199254740992 * |hs * ze| + 1 / 2 ^ 200)
    (ea3 : |a3 - (ya3 + a2)| ≤ 1 / 9007199254740992 * |ya3 + a2| + 1 / 2 ^ 200)
    (hytc : |ytc - SH * pcs| ≤ 1 / 9007199254740992 * |SH * pcs| + 1 / 2 ^ 200)
    (etc : |tc - (ytc + a3)| ≤ 1 / 9007199254740992 * |ytc + a3| + 1 / 2 ^ 200)
    (hC2 : |C2| ≤ 1 / 24) (hC3 : |C3| ≤ 1 / 719) (hC4 : |C4| ≤ 1 / 40000)
    (hpc : |Real.cos H - (1 - X / 2 + X * X * (C2 + X * (C3 + X * C4)))| ≤ 1 / 2 ^ 57 * (X * X)) :
    |w + tc - (SH + SL) * (Real.cos (H + L) - 1)| ≤ 1 / 2 ^ 75 * |SH| + 1 / 2 ^ 180 ∧
      |w| ≤ 1 / 12000 * |SH| + 1 / 2 ^ 199 ∧ |tc| ≤ 1 / 2 ^ 28 * |SH| + 1 / 2 ^ 180 := by
  have hσ := abs_nonneg SH
  have hρ := abs_nonneg H
  have hX2 : X ≤ 1 / 6400 := by linarith only [hX1, hH]
  obtain ⟨hzb, hzz2, hzzb⟩ := fk_zz hX0 hX2 hz
  -- `XX = X²` and `P = C2 + X(C3 + X·C4)` as names
  obtain ⟨XX, hXXd⟩ : ∃ XX, XX = X * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = C2 + X * (C3 + X * C4) := ⟨_, rfl⟩
  rw [← hP, ← hXXd] at hpc
  rw [← hXXd] at hzz2 hzzb
  have hXX0 : 0 ≤ XX := by rw [hXXd]; exact mul_nonneg hX0 hX0
  have hXX1 : XX ≤ 1 / 6400 * X := by rw [hXXd]; exact mul_le_mul_of_nonneg_right hX2 hX0
  have hXX2 : XX ≤ 1 / 6400 * (1 / 6400) := hXX1.trans (by linarith only [hX2])
  -- `w + we ≈ hs·z`
  have hwM : |hs * z| ≤ 1 / 12798 * |SH| := by
    have e : |hs * z| = 1 / 2 * (|SH| * |z|) := by
      rw [hhs, abs_mul, abs_mul]; norm_num; ring
    rw [e]; have := mul_le_mul_of_nonneg_left hzb hσ; linarith only [this]
  obtain ⟨Ew, Bwe, -, Bw⟩ := fk_eft ew ewe hwM
  have hXa : |X| ≤ 1 / 6400 := by rw [abs_of_nonneg hX0]; exact hX2
  -- the polynomial `pcs ≈ X²·P`
  obtain ⟨hPb, d4, b4'⟩ := fk_cos_poly hX0 hX2 hP hXX0 hz hzz2 hzzb ez2 hyc1 ec1 hyc2 ec2 epc hC2 hC3 hC4
  -- `a0 ≈ -sl/2`, `a1 ≈ a0·z + we`
  have hM5 : |-1 / 2 * SL| ≤ 1 / 2 ^ 53 * |SH| := by
    rw [abs_mul]; norm_num; linarith only [hSL]
  obtain ⟨e5, b5⟩ := fk_err ea0 hM5
  have hM6 : |a0 * z + we| ≤ 1 / 2 ^ 63 * |SH| + 1 / 2 ^ 197 := by
    have h1 := pm b5 hzb; have h2 := abs_add_le (a0 * z) we; linarith only [h1, h2, Bwe, hσ]
  obtain ⟨e6, b6⟩ := fk_err2 hya1 ea1 (pm b5 hzb) hM6
  -- `b ≈ rh·rl`
  have hM7 : |H * L| ≤ 1 / 2 ^ 63 := by
    have h1 := pm hH hL
    have h2 : 1 / 80 * (1 / 2 ^ 51 * |H| + t) ≤ 1 / 2 ^ 63 := by linarith only [hH, ht1]
    linarith only [h1, h2]
  obtain ⟨e7, b7⟩ := fk_err eb hM7
  -- `a2 ≈ -sh·b + a1`
  have hSb : |-SH * b| ≤ 1 / 2 ^ 62 * |SH| := by
    rw [abs_mul, abs_neg]
    have := mul_le_mul_of_nonneg_left b7 hσ; linarith only [this, hσ]
  have hM8 : |-SH * b + a1| ≤ 1 / 2 ^ 61 * |SH| + 1 / 2 ^ 196 := by
    have := abs_add_le (-SH * b) a1; linarith only [this, hSb, b6, hσ]
  obtain ⟨e8, b8⟩ := fk_err2 hya2 ea2 hSb hM8
  -- `a3 ≈ hs·ze + a2`
  have hsze : |hs * ze| ≤ 1 / 2 ^ 65 * |SH| + 1 / 2 ^ 198 := by
    have e : |hs * ze| = 1 / 2 * (|SH| * |ze|) := by
      rw [hhs, abs_mul, abs_mul]; norm_num; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hze hσ
    have h2 : |SH| * (1 / 2 ^ 52 * X + 1 / 2 ^ 198) ≤ |SH| * (1 / 2 ^ 64) + 1 / 2 ^ 198 := by
      have := mul_le_mul_of_nonneg_left hX2 hσ; linarith only [this, hσ]
    linarith only [h1, h2]
  have hM9 : |hs * ze + a2| ≤ 1 / 2 ^ 60 * |SH| + 1 / 2 ^ 195 := by
    have := abs_add_le (hs * ze) a2; linarith only [this, hsze, b8, hσ]
  obtain ⟨e9, b9⟩ := fk_err2 hya3 ea3 hsze hM9
  -- `tc ≈ sh·pcs + a3`
  have hSp : |SH * pcs| ≤ 1 / 2 ^ 29 * |SH| + 1 / 2 ^ 194 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left b4' hσ
    have h3 := mul_le_mul_of_nonneg_left hXX2 hσ
    linarith only [h1, h3, hσ]
  have hM10 : |SH * pcs + a3| ≤ (1 / 2 ^ 29 + 1 / 2 ^ 59) * |SH| + 1 / 2 ^ 193 := by
    have := abs_add_le (SH * pcs) a3; linarith only [this, hSp, b9, hσ]
  obtain ⟨e10, b10⟩ := fk_err2 hytc etc hSp hM10
  -- the expansion of `cos(H + L) - 1`
  have hcos := fk_cos_add H L
  set cH := Real.cos H with hcH
  set cHL := Real.cos (H + L) with hcHL
  have key : w + tc - (SH + SL) * (cHL - 1) =
      (w + we - hs * z) + hs * (z + ze - X) + SH * (pcs - XX * P) +
      (tc - (SH * pcs + a3)) + (a3 - (hs * ze + a2)) + (a2 - (-SH * b + a1)) +
      (a1 - (a0 * z + we)) - SH * (b - H * L) + (a0 * z - -1 / 2 * SL * X) -
      (SH + SL) * (cH - (1 - X / 2 + XX * P)) - (SH + SL) * (cHL - cH + L * H) -
      SL * (XX * P) + SL * (L * H) := by
    rw [hhs, hXd]; rw [hXd] at hXXd; rw [hXXd]; ring
  -- the terms
  have t2 : |hs * (z + ze - X)| ≤ 1 / 2 ^ 118 * |SH| + 1 / 2 ^ 200 := by
    have e : |hs * (z + ze - X)| = 1 / 2 * (|SH| * |z + ze - X|) := by
      rw [hhs, abs_mul, abs_mul]; norm_num; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hzz hσ
    have := mul_le_mul_of_nonneg_left hX2 hσ
    linarith only [h1, this, hσ]
  have t3 : |SH * (pcs - XX * P)| ≤ 1 / 2 ^ 77 * |SH| + 1 / 2 ^ 195 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left d4 hσ
    have h3 := mul_le_mul_of_nonneg_left hXX2 hσ
    linarith only [h1, h3, hσ]
  have t8 : |SH * (b - H * L)| ≤ 1 / 2 ^ 115 * |SH| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left e7 hσ
    linarith only [this, hσ]
  have t9 : |a0 * z - -1 / 2 * SL * X| ≤ 1 / 2 ^ 105 * |SH| + 1 / 2 ^ 199 := by
    have h := fk_mul (a := a0) (b := z) (A := -1 / 2 * SL) (B := X) b5 hXa e5 hz
    have hSX := mul_le_mul_of_nonneg_left hX2 hσ
    linarith only [h, hSX, hX2, hX0, hσ]
  have hSS : |SH + SL| ≤ 2 * |SH| := by
    have := abs_add_le SH SL; linarith only [this, hSL, hσ]
  have t10 : |(SH + SL) * (cH - (1 - X / 2 + XX * P))| ≤ 1 / 2 ^ 80 * |SH| := by
    rw [abs_mul]
    have h1 := mul_le_mul hSS hpc (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hXX2 hσ
    linarith only [h1, h3, hσ, hXX0]
  have hLb : |L| ≤ 1 / 2 ^ 57 := by linarith only [hL, hH, hρ, ht1]
  have hL0 := abs_nonneg L
  have t11 : |(SH + SL) * (cHL - cH + L * H)| ≤ 1 / 2 ^ 77 * |SH| := by
    rw [abs_mul]
    have hH3 : |H| ^ 3 / 6 ≤ 1 / 3072000 := by
      have := pow_le_pow_left₀ hρ hH 3; norm_num at this ⊢; linarith only [this]
    have hL2 : L ^ 2 / 2 + |L| ^ 3 / 6 + |L| * (|H| ^ 3 / 6) ≤ 1 / 2 ^ 78 := by
      have e1 : L ^ 2 = |L| * |L| := by rw [← sq_abs]; ring
      have e2 : |L| ^ 3 = |L| * (|L| * |L|) := by ring
      rw [e1, e2]
      have a1 := mul_le_mul hLb hLb hL0 (by norm_num)
      have a2 := mul_le_mul hLb a1 (by positivity) (by norm_num)
      have a3 := mul_le_mul hLb hH3 (by positivity) (by norm_num)
      linarith only [a1, a2, a3]
    have := mul_le_mul hSS (hcos.trans hL2) (abs_nonneg _) (by positivity)
    linarith only [this]
  have t12 : |SL * (XX * P)| ≤ 1 / 2 ^ 80 * |SH| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hXX0]
    have := mul_le_mul hXX2 hPb (abs_nonneg _) (by norm_num)
    have := mul_le_mul hSL this (by positivity) (by positivity)
    linarith only [this, hσ]
  have t13 : |SL * (L * H)| ≤ 1 / 2 ^ 80 * |SH| := by
    rw [abs_mul, mul_comm L H]
    have := mul_le_mul hSL hM7 (abs_nonneg _) (by positivity)
    linarith only [this, hσ]
  refine ⟨?_, by linarith only [Bw, hσ], by linarith only [b10, hσ]⟩
  rw [key]
  have Ew' : |w + we - hs * z| ≤ 1 / 2 ^ 106 * |SH| + 1 / 2 ^ 199 := by
    have : 1 / 2 ^ 106 * (1 / 12798 * |SH|) ≤ 1 / 2 ^ 106 * |SH| := by linarith only [hσ]
    linarith only [this, Ew]
  have e10' : |tc - (SH * pcs + a3)| ≤ 1 / 2 ^ 80 * |SH| + 1 / 2 ^ 190 := by
    linarith only [e10, hσ]
  have e9' : |a3 - (hs * ze + a2)| ≤ 1 / 2 ^ 100 * |SH| + 1 / 2 ^ 190 := by linarith only [e9, hσ]
  have e8' : |a2 - (-SH * b + a1)| ≤ 1 / 2 ^ 100 * |SH| + 1 / 2 ^ 190 := by linarith only [e8, hσ]
  have e6' : |a1 - (a0 * z + we)| ≤ 1 / 2 ^ 100 * |SH| + 1 / 2 ^ 190 := by linarith only [e6, hσ]
  exact fk_cos_sum Ew' t2 t3 e10' e9' e8' e6' t8 t9 t10 t11 t12 t13

/-! ## The sine block: `v + ts ≈ (ch + cl)·(sin(rh + rl) - (rh + rl))` -/

/-- `sin(h + l)` against its expansion at `h`. -/
private theorem fk_sin_add (h l : ℝ) :
    |Real.sin (h + l) - Real.sin h - l * Real.cos h| ≤ l ^ 2 / 2 + |l| ^ 3 / 6 := by
  have hc := abs_cos_sub_one_le l
  have hs := abs_sin_sub_self_le l
  have e : Real.sin (h + l) - Real.sin h - l * Real.cos h =
      Real.sin h * (Real.cos l - 1) + Real.cos h * (Real.sin l - l) := by
    rw [Real.sin_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one h)).trans hc
  · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one h)).trans hs

/-- The polynomial part of the sine block: `m + me ≈ rh·z`, `m ≈ rh·X`, and
`pss ≈ rh·X²·Q` with `Q = S2 + X(S3 + X·S4)`, `X = rh²`, `XX = X²`. -/
private theorem fk_sin_poly {H X XX Q z m me yd1 d1 yd2 d2 zz pss S2 S3 S4 : ℝ}
    (hH : |H| ≤ 1 / 80) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 80 * |H|) (hXXd : XX = X * X)
    (hQ : Q = S2 + X * (S3 + X * S4))
    (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200)
    (em : |m - H * z| ≤ 1 / 9007199254740992 * |H * z| + 1 / 2 ^ 200)
    (eme : |me - (H * z - m)| ≤ 1 / 9007199254740992 * |H * z - m| + 1 / 2 ^ 200)
    (hyd1 : |yd1 - z * S4| ≤ 1 / 9007199254740992 * |z * S4| + 1 / 2 ^ 200)
    (ed1 : |d1 - (yd1 + S3)| ≤ 1 / 9007199254740992 * |yd1 + S3| + 1 / 2 ^ 200)
    (hyd2 : |yd2 - z * d1| ≤ 1 / 9007199254740992 * |z * d1| + 1 / 2 ^ 200)
    (ed2 : |d2 - (yd2 + S2)| ≤ 1 / 9007199254740992 * |yd2 + S2| + 1 / 2 ^ 200)
    (ezz : |zz - z * d2| ≤ 1 / 9007199254740992 * |z * d2| + 1 / 2 ^ 200)
    (eps : |pss - m * zz| ≤ 1 / 9007199254740992 * |m * zz| + 1 / 2 ^ 200)
    (hS2 : |S2| ≤ 1 / 119) (hS3 : |S3| ≤ 1 / 5039) (hS4 : |S4| ≤ 1 / 360000) :
    |m + me - H * z| ≤ 1 / 2 ^ 106 * (1 / 6399 * |H|) + 1 / 2 ^ 199 ∧
      |me| ≤ 1 / 2 ^ 52 * (1 / 6399 * |H|) + 1 / 2 ^ 198 ∧
      |m - H * X| ≤ 1 / 2 ^ 64 * |H| + 1 / 2 ^ 199 ∧ |m| ≤ 1 / 6398 * |H| + 1 / 2 ^ 199 ∧
      |pss - H * XX * Q| ≤ 1 / 2 ^ 77 * |H| + 1 / 2 ^ 190 ∧
      |pss| ≤ 1 / 2 ^ 32 * |H| + 1 / 2 ^ 189 ∧ |Q| ≤ 1 / 118 := by
  have hρ := abs_nonneg H
  have hX2 : X ≤ 1 / 6400 := by linarith only [hX1, hH]
  obtain ⟨hzb, -, -⟩ := fk_zz hX0 hX2 hz
  have hXX0 : 0 ≤ XX := by rw [hXXd]; exact mul_nonneg hX0 hX0
  have hXX1 : XX ≤ 1 / 6400 * X := by rw [hXXd]; exact mul_le_mul_of_nonneg_right hX2 hX0
  have hXa : |X| ≤ 1 / 6400 := by rw [abs_of_nonneg hX0]; exact hX2
  -- `m + me ≈ rh·z`
  have hMm : |H * z| ≤ 1 / 6399 * |H| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hzb hρ; linarith only [this]
  obtain ⟨Em, Bme, em', Bm⟩ := fk_eft em eme hMm
  -- `m ≈ rh·X`
  have hmX : |m - H * X| ≤ 1 / 2 ^ 64 * |H| + 1 / 2 ^ 199 := by
    have h1 : |H * (z - X)| ≤ |H| * (1 / 2 ^ 53 * (1 / 6400) + 1 / 2 ^ 200) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left (hz.trans ?_) hρ; linarith only [hX2]
    rw [show m - H * X = (m - H * z) + H * (z - X) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [em', h1, hρ]
  have hm1 : |m| ≤ 1 / 6398 * |H| + 1 / 2 ^ 199 := by linarith only [Bm, hρ]
  -- the polynomial `Q = S2 + X(S3 + X·S4)`
  obtain ⟨Q1, hQ1⟩ : ∃ Q1, Q1 = S3 + X * S4 := ⟨_, rfl⟩
  rw [← hQ1] at hQ
  have hQ1b : |Q1| ≤ 1 / 5038 := by
    rw [hQ1]
    have h1 := pm hXa hS4; have h2 := abs_add_le S3 (X * S4); linarith only [h1, h2, hS3]
  have hQb : |Q| ≤ 1 / 118 := by
    rw [hQ]
    have h1 := pm hXa hQ1b; have h2 := abs_add_le S2 (X * Q1); linarith only [h1, h2, hS2]
  have hM1 : |z * S4 + S3| ≤ 1 / 5038 := by
    have h1 := pm hzb hS4; have h2 := abs_add_le (z * S4) S3; linarith only [h1, h2, hS3]
  obtain ⟨e1, b1⟩ := fk_err2 hyd1 ed1 (pm hzb hS4) hM1
  have dd1 : |d1 - Q1| ≤ 1 / 2 ^ 64 := by
    have h := fk_mul (a := z) (b := S4) (A := X) (B := S4) (eb := 0) hzb hS4 hz (by simp)
    rw [show d1 - Q1 = (d1 - (z * S4 + S3)) + (z * S4 - X * S4) by rw [hQ1]; ring]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 1 / 360000 * (1 / 2 ^ 53))
    linarith only [e1, h, this]
  have hM2 : |z * d1 + S2| ≤ 1 / 118 := by
    have h1 := pm hzb b1; have h2 := abs_add_le (z * d1) S2; linarith only [h1, h2, hS2]
  obtain ⟨e2, b2⟩ := fk_err2 hyd2 ed2 (pm hzb b1) hM2
  have dd2 : |d2 - Q| ≤ 1 / 2 ^ 59 := by
    have h := fk_mul (a := z) (b := d1) (A := X) (B := Q1) hzb hQ1b hz dd1
    rw [show d2 - Q = (d2 - (z * d1 + S2)) + (z * d1 - X * Q1) by rw [hQ]; ring]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 1 / 5038 * (1 / 2 ^ 53))
    linarith only [e2, h, this]
  have hzX : |z| ≤ X + 1 / 2 ^ 53 * X + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hz; rw [abs_of_nonneg hX0] at this; linarith only [this]
  have hM3 : |z * d2| ≤ (X + 1 / 2 ^ 53 * X + 1 / 2 ^ 200) * (1 / 117) :=
    pm hzX (by linarith only [b2])
  obtain ⟨e3, b3⟩ := fk_err ezz hM3
  have dd3 : |zz - X * Q| ≤ 1 / 2 ^ 70 + 1 / 2 ^ 198 := by
    have h := fk_mul (a := z) (b := d2) (A := X) (B := Q) hzX hQb hz dd2
    rw [show zz - X * Q = (zz - z * d2) + (z * d2 - X * Q) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e3, h, hX2, hX0]
  have bzz : |zz| ≤ 1 / 2 ^ 19 := by linarith only [b3, hX2, hX0]
  -- `pss ≈ rh·X²·Q`
  have hMp : |m * zz| ≤ (1 / 6398 * |H| + 1 / 2 ^ 199) * (1 / 2 ^ 19) := pm hm1 bzz
  obtain ⟨e4, -⟩ := fk_err eps hMp
  have hXQ : |X * Q| ≤ 1 / 6400 * (1 / 118) := pm hXa hQb
  have d4 : |pss - H * XX * Q| ≤ 1 / 2 ^ 77 * |H| + 1 / 2 ^ 190 := by
    have h := fk_mul (a := m) (b := zz) (A := H * X) (B := X * Q) hm1 hXQ hmX dd3
    rw [show pss - H * XX * Q = (pss - m * zz) + (m * zz - H * X * (X * Q)) by rw [hXXd]; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e4, h, hρ]
  have bpss : |pss| ≤ 1 / 2 ^ 32 * |H| + 1 / 2 ^ 189 := by
    have h1 : |H * XX * Q| ≤ |H| * (1 / 6400 * (1 / 6400) * (1 / 118)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hXX0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      exact mul_le_mul (hXX1.trans (by linarith only [hX2])) hQb (abs_nonneg _) (by positivity)
    have := abs_le_of_sub d4; linarith only [this, h1, d4, hρ]
  exact ⟨Em, Bme, hmX, hm1, d4, bpss, hQb⟩

/-- The `rh·rl`-term of the sine block: `ch·(g6 + X/2·rl)`, `g6 ≈ zh·rl`, `zh ≈ -z/2`. -/
private theorem fk_sin_t15 {CH H L X z zh g6 t : ℝ} (hCH : |CH| ≤ 1) (ht0 : 0 ≤ t) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t)
    (hX2 : X ≤ 1 / 6400) (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200)
    (ezh : |zh - -1 / 2 * z| ≤ 1 / 9007199254740992 * (1 / 12798) + 1 / 2 ^ 200)
    (eg6' : |g6 - zh * L| ≤
      1 / 9007199254740992 * (1 / 12797 * (1 / 2 ^ 51 * |H| + t)) + 1 / 2 ^ 200) :
    |CH * (g6 + X / 2 * L)| ≤ 1 / 2 ^ 110 * |H| + (1 / 2 ^ 57 * t + 1 / 2 ^ 190) := by
  have hρ := abs_nonneg H
  have hzh2 : |zh + X / 2| ≤ 1 / 2 ^ 65 := by
    have a := abs_sub (zh - -1 / 2 * z) (1 / 2 * (z - X))
    have b : |1 / 2 * (z - X)| = 1 / 2 * |z - X| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [show zh + X / 2 = (zh - -1 / 2 * z) - 1 / 2 * (z - X) by ring]
    linarith only [a, b, ezh, hz, hX2]
  have h2 := pm hzh2 hL
  rw [show g6 + X / 2 * L = (g6 - zh * L) + (zh + X / 2) * L by ring]
  have h3 := abs_add_le (g6 - zh * L) ((zh + X / 2) * L)
  have := pm hCH (show |(g6 - zh * L) + (zh + X / 2) * L| ≤
    1 / 2 ^ 110 * |H| + (1 / 2 ^ 57 * t + 1 / 2 ^ 190) by linarith only [h2, h3, eg6', hρ, ht0])
  linarith only [this]

/-- The terms of the sine block that carry the small factor `cl`. -/
private theorem fk_sin_cl {CL H L X XX Q n m S1h S1l t : ℝ} (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hS1h : |S1h| ≤ 1 / 5) (hS1l : |S1l| ≤ 1 / 2 ^ 55)
    (ht0 : 0 ≤ t) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t) (hXa : |X| ≤ 1 / 6400) (hXX0 : 0 ≤ XX)
    (hXX2 : XX ≤ 1 / 6400 * (1 / 6400)) (hQb : |Q| ≤ 1 / 118)
    (hmX : |m - H * X| ≤ 1 / 2 ^ 64 * |H| + 1 / 2 ^ 199)
    (en' : |n - m * S1h| ≤ 1 / 9007199254740992 * (1 / 31990 * |H| + 1 / 2 ^ 199) + 1 / 2 ^ 200) :
    |CL * (n - H * X * (S1h + S1l))| ≤ 1 / 2 ^ 110 * |H| + 1 / 2 ^ 190 ∧
      |CL * (H * XX * Q)| ≤ 1 / 2 ^ 84 * |H| ∧
      |CL * (L * X / 2)| ≤ 1 / 2 ^ 110 * |H| + 1 / 2 ^ 57 * t := by
  have hρ := abs_nonneg H
  refine ⟨?_, ?_, ?_⟩
  · have h1 : |n - H * X * (S1h + S1l)| ≤ 1 / 2 ^ 60 * |H| + 1 / 2 ^ 197 := by
      rw [show n - H * X * (S1h + S1l) = (n - m * S1h) + (m - H * X) * S1h - H * X * S1l by ring]
      have a1 := pm hmX hS1h
      have a2 : |H * X * S1l| ≤ |H| * (1 / 6400) * (1 / 2 ^ 55) :=
        pm (pm (le_refl |H|) hXa) hS1l
      have a3 := abs_sub ((n - m * S1h) + (m - H * X) * S1h) (H * X * S1l)
      have a4 := abs_add_le (n - m * S1h) ((m - H * X) * S1h)
      linarith only [a1, a2, a3, a4, en', hρ]
    have := pm hCL h1; linarith only [this, hρ]
  · have h1 : |H * XX * Q| ≤ |H| * (1 / 6400 * (1 / 6400) * (1 / 118)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hXX0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      exact mul_le_mul hXX2 hQb (abs_nonneg _) (by positivity)
    have := pm hCL h1; linarith only [this, hρ]
  · have h1 : |L * X / 2| ≤ (1 / 2 ^ 51 * |H| + t) * (1 / 6400) := by
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul hL hXa (abs_nonneg _) (by positivity)
      linarith only [this, mul_nonneg (abs_nonneg L) (abs_nonneg X)]
    have := pm hCL h1; linarith only [this, hρ, ht0]

/-- The Taylor remainders of the sine block: `sin rh` at order `rh⁷`, `sin(rh + rl)` at `rh`, and
`cos rh` at order 4, each times `ch + cl`. -/
private theorem fk_sin_rem {CH CL H L X XX Q S1h S1l t : ℝ} (hH : |H| ≤ 1 / 80)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 75) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t) (hCH : |CH| ≤ 1) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hXd : X = H * H) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 80 * |H|) (hXXd : XX = X * X)
    (hps : |Real.sin H - (H + H * X * (S1h + S1l) + H * XX * Q)| ≤
      1 / 2 ^ 57 * (|H| * XX) + 1 / 2 ^ 100 * (|H| * X)) :
    |(CH + CL) * (Real.sin H - (H + H * X * (S1h + S1l) + H * XX * Q))| ≤ 1 / 2 ^ 80 * |H| ∧
      |(CH + CL) * (Real.sin (H + L) - Real.sin H - L * Real.cos H)| ≤
        1 / 2 ^ 105 * |H| + 1 / 2 ^ 56 * t ∧
      |(CH + CL) * L * (Real.cos H - (1 - X / 2))| ≤ 1 / 2 ^ 79 * |H| := by
  have hρ := abs_nonneg H
  have hX2 : X ≤ 1 / 6400 := by linarith only [hX1, hH]
  have hXX0 : 0 ≤ XX := by rw [hXXd]; exact mul_nonneg hX0 hX0
  have hXX1 : XX ≤ 1 / 6400 * X := by rw [hXXd]; exact mul_le_mul_of_nonneg_right hX2 hX0
  have hXXρ : XX ≤ 1 / 512000 * |H| := by linarith only [hXX1, hX1]
  have hLb : |L| ≤ 1 / 2 ^ 57 := by linarith only [hL, hH, hρ, ht1]
  have hL0 := abs_nonneg L
  have hCC : |CH + CL| ≤ 2 := by have := abs_add_le CH CL; linarith only [this, hCH, hCL]
  refine ⟨?_, ?_, ?_⟩
  · have h2 : XX ≤ 1 / 6400 * (1 / 6400) := hXX1.trans (by linarith only [hX2])
    have := pm hCC hps
    have h3 := mul_le_mul_of_nonneg_left h2 hρ
    have h4 := mul_le_mul_of_nonneg_left
      (hX1.trans (by linarith only [hH] : 1 / 80 * |H| ≤ 1 / 6400)) hρ
    linarith only [this, h3, h4, hρ]
  · have hsin := fk_sin_add H L
    have e1 : L ^ 2 = |L| * |L| := by rw [← sq_abs]; ring
    have e2 : |L| ^ 3 = |L| * (|L| * |L|) := by ring
    rw [e1, e2] at hsin
    have a1 := mul_le_mul hLb hL (by positivity) (by norm_num)
    have a2 := mul_le_mul hLb a1 (by positivity) (by norm_num)
    have := pm hCC hsin
    linarith only [this, a1, a2, hρ, hL0, ht0]
  · have hcos : |Real.cos H - (1 - H ^ 2 / 2)| ≤ |H| ^ 4 * (5 / 96) :=
      Real.cos_bound (hH.trans (by norm_num))
    have e : |H| ^ 4 = XX := by rw [hXXd, hXd, ← abs_mul_abs_self H]; ring
    rw [e, show H ^ 2 / 2 = X / 2 by rw [hXd]; ring] at hcos
    have := pm (pm hCC hLb) hcos
    linarith only [this, hXXρ, hXX0]

/-- The sum of the twenty-one error terms of the sine block. -/
private theorem fk_sin_sum {H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 t : ℝ}
    (h1 : |a1| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 198)
    (ht0 : 0 ≤ t) (h2 : |a2| ≤ 1 / 2 ^ 80 * |H| + (1 / 2 ^ 63 * t + 1 / 2 ^ 190))
    (h3 : |a3| ≤ 1 / 2 ^ 82 * |H| + (1 / 2 ^ 64 * t + 1 / 2 ^ 190)) (h4 : |a4| ≤ 1 / 2 ^ 83 * |H| + 1 / 2 ^ 180)
    (h5 : |a5| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190) (h6 : |a6| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190)
    (h7 : |a7| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190) (h8 : |a8| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190)
    (h9 : |a9| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190)
    (h10 : |a10| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190) (h11 : |a11| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190)
    (h12 : |a12| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190) (h13 : |a13| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190)
    (h14 : |a14| ≤ 1 / 2 ^ 77 * |H| + 1 / 2 ^ 190) (h15 : |a15| ≤ 1 / 2 ^ 110 * |H| + (1 / 2 ^ 57 * t + 1 / 2 ^ 190))
    (h16 : |a16| ≤ 1 / 2 ^ 110 * |H| + 1 / 2 ^ 190) (h17 : |a17| ≤ 1 / 2 ^ 80 * |H|)
    (h18 : |a18| ≤ 1 / 2 ^ 105 * |H| + 1 / 2 ^ 56 * t) (h19 : |a19| ≤ 1 / 2 ^ 79 * |H|)
    (h20 : |a20| ≤ 1 / 2 ^ 84 * |H|) (h21 : |a21| ≤ 1 / 2 ^ 110 * |H| + 1 / 2 ^ 57 * t) :
    |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 -
        a17 - a18 - a19 - a20 + a21| ≤ 1 / 2 ^ 75 * |H| + (1 / 2 ^ 54 * t + 1 / 2 ^ 178) := by
  have := fk_abs_add (fk_abs_sub (fk_abs_sub (fk_abs_sub (fk_abs_sub (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21
  linarith only [this, (abs_nonneg _).trans h17, ht0]

/-- **The sine block.** `v + ts` against `(ch + cl)·(sin(rh + rl) - (rh + rl))`; with `X = rh²`. -/
private theorem fk_sin {CH CL H L X z ze m me n ne v ve yd1 d1 yd2 d2 zz pss g1 g2 yg3 g3 yg4 g4 g5 zh
      g6 g7 yg8 g8 yts ts S1h S1l S2 S3 S4 t : ℝ}
    (hH : |H| ≤ 1 / 80) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 75) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t)
    (hCH : |CH| ≤ 1) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hXd : X = H * H) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 80 * |H|)
    (hz : |z - X| ≤ 1 / 2 ^ 53 * X + 1 / 2 ^ 200)
    (hzz : |z + ze - X| ≤ 1 / 2 ^ 106 * X + 1 / 2 ^ 199) (hze : |ze| ≤ 1 / 2 ^ 52 * X + 1 / 2 ^ 198)
    (em : |m - H * z| ≤ 1 / 9007199254740992 * |H * z| + 1 / 2 ^ 200)
    (eme : |me - (H * z - m)| ≤ 1 / 9007199254740992 * |H * z - m| + 1 / 2 ^ 200)
    (en : |n - m * S1h| ≤ 1 / 9007199254740992 * |m * S1h| + 1 / 2 ^ 200)
    (ene : |ne - (m * S1h - n)| ≤ 1 / 9007199254740992 * |m * S1h - n| + 1 / 2 ^ 200)
    (ev : |v - CH * n| ≤ 1 / 9007199254740992 * |CH * n| + 1 / 2 ^ 200)
    (eve : |ve - (CH * n - v)| ≤ 1 / 9007199254740992 * |CH * n - v| + 1 / 2 ^ 200)
    (hyd1 : |yd1 - z * S4| ≤ 1 / 9007199254740992 * |z * S4| + 1 / 2 ^ 200)
    (ed1 : |d1 - (yd1 + S3)| ≤ 1 / 9007199254740992 * |yd1 + S3| + 1 / 2 ^ 200)
    (hyd2 : |yd2 - z * d1| ≤ 1 / 9007199254740992 * |z * d1| + 1 / 2 ^ 200)
    (ed2 : |d2 - (yd2 + S2)| ≤ 1 / 9007199254740992 * |yd2 + S2| + 1 / 2 ^ 200)
    (ezz : |zz - z * d2| ≤ 1 / 9007199254740992 * |z * d2| + 1 / 2 ^ 200)
    (eps : |pss - m * zz| ≤ 1 / 9007199254740992 * |m * zz| + 1 / 2 ^ 200)
    (eg1 : |g1 - H * ze| ≤ 1 / 9007199254740992 * |H * ze| + 1 / 2 ^ 200)
    (eg2 : |g2 - (me + g1)| ≤ 1 / 9007199254740992 * |me + g1| + 1 / 2 ^ 200)
    (hyg3 : |yg3 - m * S1l| ≤ 1 / 9007199254740992 * |m * S1l| + 1 / 2 ^ 200)
    (eg3 : |g3 - (yg3 + ne)| ≤ 1 / 9007199254740992 * |yg3 + ne| + 1 / 2 ^ 200)
    (hyg4 : |yg4 - g2 * S1h| ≤ 1 / 9007199254740992 * |g2 * S1h| + 1 / 2 ^ 200)
    (eg4 : |g4 - (yg4 + g3)| ≤ 1 / 9007199254740992 * |yg4 + g3| + 1 / 2 ^ 200)
    (eg5 : |g5 - (pss + g4)| ≤ 1 / 9007199254740992 * |pss + g4| + 1 / 2 ^ 200)
    (ehz : |zh - -1 / 2 * z| ≤ 1 / 9007199254740992 * |-1 / 2 * z| + 1 / 2 ^ 200)
    (eg6 : |g6 - zh * L| ≤ 1 / 9007199254740992 * |zh * L| + 1 / 2 ^ 200)
    (eg7 : |g7 - (g5 + g6)| ≤ 1 / 9007199254740992 * |g5 + g6| + 1 / 2 ^ 200)
    (hyg8 : |yg8 - CL * n| ≤ 1 / 9007199254740992 * |CL * n| + 1 / 2 ^ 200)
    (eg8 : |g8 - (yg8 + ve)| ≤ 1 / 9007199254740992 * |yg8 + ve| + 1 / 2 ^ 200)
    (hyts : |yts - CH * g7| ≤ 1 / 9007199254740992 * |CH * g7| + 1 / 2 ^ 200)
    (ets : |ts - (yts + g8)| ≤ 1 / 9007199254740992 * |yts + g8| + 1 / 2 ^ 200)
    (hS1h : |S1h| ≤ 1 / 5) (hS1l : |S1l| ≤ 1 / 2 ^ 55) (hS2 : |S2| ≤ 1 / 119)
    (hS3 : |S3| ≤ 1 / 5039) (hS4 : |S4| ≤ 1 / 360000)
    (hps : |Real.sin H - (H + H * X * (S1h + S1l) + H * (X * X) * (S2 + X * (S3 + X * S4)))| ≤
      1 / 2 ^ 57 * (|H| * (X * X)) + 1 / 2 ^ 100 * (|H| * X)) :
    |v + ts - (CH + CL) * (Real.sin (H + L) - (H + L))| ≤ 1 / 2 ^ 75 * |H| + (1 / 2 ^ 54 * t + 1 / 2 ^ 178) ∧
      |v| ≤ 1 / 29000 * |H| + 1 / 2 ^ 197 ∧ |ts| ≤ 1 / 2 ^ 29 * |H| + (1 / 2 ^ 11 * t + 1 / 2 ^ 180) := by
  have hρ := abs_nonneg H
  have hX2 : X ≤ 1 / 6400 := by linarith only [hX1, hH]
  obtain ⟨hzb, -, -⟩ := fk_zz hX0 hX2 hz
  -- `XX = X²` and `Q = S2 + X(S3 + X·S4)` as names
  obtain ⟨XX, hXXd⟩ : ∃ XX, XX = X * X := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = S2 + X * (S3 + X * S4) := ⟨_, rfl⟩
  rw [← hQ, ← hXXd] at hps
  have hXX0 : 0 ≤ XX := by rw [hXXd]; exact mul_nonneg hX0 hX0
  have hXX1 : XX ≤ 1 / 6400 * X := by rw [hXXd]; exact mul_le_mul_of_nonneg_right hX2 hX0
  have hXX2 : XX ≤ 1 / 6400 * (1 / 6400) := hXX1.trans (by linarith only [hX2])
  have hXa : |X| ≤ 1 / 6400 := by rw [abs_of_nonneg hX0]; exact hX2
  -- `m + me ≈ rh·z`, `m ≈ rh·X`, `pss ≈ rh·X²·Q`
  obtain ⟨Em, Bme, hmX, hm1, d4, bpss, hQb⟩ :=
    fk_sin_poly hH hX0 hX1 hXXd hQ hz em eme hyd1 ed1 hyd2 ed2 ezz eps hS2 hS3 hS4
  -- `n + ne ≈ m·S1h`, `v + ve ≈ ch·n`
  have hMn : |m * S1h| ≤ 1 / 31990 * |H| + 1 / 2 ^ 199 := by
    have := pm hm1 hS1h; linarith only [this, hρ]
  obtain ⟨En, Bne, en', Bn⟩ := fk_eft en ene hMn
  have hMv : |CH * n| ≤ 1 / 31980 * |H| + 1 / 2 ^ 198 := by
    have := pm hCH Bn; linarith only [this, hρ]
  obtain ⟨Ev, Bve, -, Bv⟩ := fk_eft ev eve hMv
  -- the error terms' chain
  have hMg1 : |H * ze| ≤ 1 / 2 ^ 64 * |H| := by
    rw [abs_mul]
    have h1 : |ze| ≤ 1 / 2 ^ 64 := by linarith only [hze, hX2]
    have := mul_le_mul_of_nonneg_left h1 hρ
    linarith only [this]
  obtain ⟨eg1', bg1⟩ := fk_err eg1 hMg1
  have hMg2 : |me + g1| ≤ 1 / 2 ^ 62 * |H| + 1 / 2 ^ 197 := by
    have := abs_add_le me g1; linarith only [this, Bme, bg1, hρ]
  obtain ⟨eg2', bg2⟩ := fk_err eg2 hMg2
  have hMg3 : |m * S1l + ne| ≤ 1 / 2 ^ 65 * |H| + 1 / 2 ^ 197 := by
    have h1 := pm hm1 hS1l; have h2 := abs_add_le (m * S1l) ne; linarith only [h1, h2, Bne, hρ]
  obtain ⟨eg3', bg3⟩ := fk_err2 hyg3 eg3 (pm hm1 hS1l) hMg3
  have hMg4 : |g2 * S1h + g3| ≤ 1 / 2 ^ 63 * |H| + 1 / 2 ^ 196 := by
    have h1 := pm bg2 hS1h; have h2 := abs_add_le (g2 * S1h) g3; linarith only [h1, h2, bg3, hρ]
  obtain ⟨eg4', bg4⟩ := fk_err2 hyg4 eg4 (pm bg2 hS1h) hMg4
  have hMg5 : |pss + g4| ≤ 1 / 2 ^ 31 * |H| + 1 / 2 ^ 188 := by
    have := abs_add_le pss g4; linarith only [this, bpss, bg4, hρ]
  obtain ⟨eg5', bg5⟩ := fk_err eg5 hMg5
  have hMzh : |-1 / 2 * z| ≤ 1 / 12798 := by
    rw [abs_mul]; norm_num; linarith only [hzb]
  obtain ⟨ezh, bzh⟩ := fk_err ehz hMzh
  have hLb : |L| ≤ 1 / 2 ^ 57 := by linarith only [hL, hH, hρ, ht1]
  have hMg6 : |zh * L| ≤ 1 / 12797 * (1 / 2 ^ 51 * |H| + t) :=
    pm (by linarith only [bzh]) hL
  obtain ⟨eg6', bg6⟩ := fk_err eg6 hMg6
  have hMg7 : |g5 + g6| ≤ 1 / 2 ^ 30 * |H| + (1 / 2 ^ 13 * t + 1 / 2 ^ 186) := by
    have := abs_add_le g5 g6; linarith only [this, bg5, bg6, hρ, ht0]
  obtain ⟨eg7', bg7⟩ := fk_err eg7 hMg7
  have hMg8 : |CL * n + ve| ≤ 1 / 2 ^ 65 * |H| + 1 / 2 ^ 196 := by
    have h1 := pm hCL Bn; have h2 := abs_add_le (CL * n) ve; linarith only [h1, h2, Bve, hρ]
  obtain ⟨eg8', bg8⟩ := fk_err2 hyg8 eg8 (pm hCL Bn) hMg8
  have hMts : |CH * g7 + g8| ≤ (1 / 2 ^ 30 + 1 / 2 ^ 60) * |H| + (1 / 2 ^ 12 * t + 1 / 2 ^ 184) := by
    have h1 := pm hCH bg7; have h2 := abs_add_le (CH * g7) g8; linarith only [h1, h2, bg8, hρ, ht0]
  obtain ⟨ets', bts⟩ := fk_err2 hyts ets (pm hCH bg7) hMts
  -- the decomposition of the error
  have key : v + ts - (CH + CL) * (Real.sin (H + L) - (H + L)) =
      (v + ve - CH * n) + (ts - (CH * g7 + g8)) + CH * (g7 - (g5 + g6)) +
      CH * (g5 - (pss + g4)) + CH * (g4 - (g2 * S1h + g3)) + CH * (g2 - (me + g1)) * S1h +
      CH * (g1 - H * ze) * S1h + CH * (g3 - (m * S1l + ne)) + (g8 - (CL * n + ve)) +
      CH * (n + ne - m * S1h) + CH * (m + me - H * z) * S1h + CH * H * (z + ze - X) * S1h +
      CH * (m - H * X) * S1l + CH * (pss - H * XX * Q) + CH * (g6 + X / 2 * L) +
      CL * (n - H * X * (S1h + S1l)) -
      (CH + CL) * (Real.sin H - (H + H * X * (S1h + S1l) + H * XX * Q)) -
      (CH + CL) * (Real.sin (H + L) - Real.sin H - L * Real.cos H) -
      (CH + CL) * L * (Real.cos H - (1 - X / 2)) -
      CL * (H * XX * Q) + CL * (L * X / 2) := by
    ring
  -- the terms
  have t1 : |CH * (g7 - (g5 + g6))| ≤ 1 / 2 ^ 82 * |H| + (1 / 2 ^ 64 * t + 1 / 2 ^ 190) := by
    have := pm hCH eg7'; linarith only [this, hρ, ht0]
  have t4 : |CH * (g5 - (pss + g4))| ≤ 1 / 2 ^ 83 * |H| + 1 / 2 ^ 180 := by
    have := pm hCH eg5'; linarith only [this, hρ]
  have t5 : |CH * (g4 - (g2 * S1h + g3))| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm hCH eg4'; linarith only [this, hρ]
  have t6 : |CH * (g2 - (me + g1)) * S1h| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm (pm hCH eg2') hS1h; linarith only [this, hρ]
  have t7 : |CH * (g1 - H * ze) * S1h| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm (pm hCH eg1') hS1h; linarith only [this, hρ]
  have t8 : |CH * (g3 - (m * S1l + ne))| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm hCH eg3'; linarith only [this, hρ]
  have t10 : |CH * (n + ne - m * S1h)| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm hCH En; linarith only [this, hρ]
  have t11 : |CH * (m + me - H * z) * S1h| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm (pm hCH Em) hS1h; linarith only [this, hρ]
  have t12 : |CH * H * (z + ze - X) * S1h| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have h1 : |z + ze - X| ≤ 1 / 2 ^ 118 := by linarith only [hzz, hX2]
    have := pm (pm (pm hCH (le_refl |H|)) h1) hS1h
    linarith only [this, hρ]
  have t13 : |CH * (m - H * X) * S1l| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    have := pm (pm hCH hmX) hS1l; linarith only [this, hρ]
  have t14 : |CH * (pss - H * XX * Q)| ≤ 1 / 2 ^ 77 * |H| + 1 / 2 ^ 190 := by
    have := pm hCH d4; linarith only [this, hρ]
  have t15 := fk_sin_t15 hCH ht0 hL hX2 hz ezh eg6'
  obtain ⟨t16, t20, t21⟩ := fk_sin_cl hCL hS1h hS1l ht0 hL hXa hXX0 hXX2 hQb hmX en'
  obtain ⟨t17, t18, t19⟩ := fk_sin_rem hH ht0 ht1 hL hCH hCL hXd hX0 hX1 hXXd hps
  have Ev' : |v + ve - CH * n| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 198 := by linarith only [Ev, hρ]
  refine ⟨?_, by linarith only [Bv, hρ], by linarith only [bts, hρ, ht0]⟩
  rw [key]
  have ets'' : |ts - (CH * g7 + g8)| ≤ 1 / 2 ^ 80 * |H| + (1 / 2 ^ 63 * t + 1 / 2 ^ 190) := by
    linarith only [ets', hρ, ht0]
  have eg8'' : |g8 - (CL * n + ve)| ≤ 1 / 2 ^ 115 * |H| + 1 / 2 ^ 190 := by
    linarith only [eg8', hρ]
  exact fk_sin_sum Ev' ht0 ets'' t1 t4 t5 t6 t7 t8 eg8'' t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
    t21

/-! ## The leading part and the final sums -/

/-- **The leading block.** `s0 + t0` against `sh + sl + (ch + cl)·rh + ch·rl`. -/
private theorem fk_lead {SH SL CH CL H L p pe s0 se k1 yk2 k2 k3 k4 t0 t : ℝ}
    (ht0 : 0 ≤ t) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCH : |CH| ≤ 1) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (ep : |p - CH * H| ≤ 1 / 9007199254740992 * |CH * H| + 1 / 2 ^ 200) (hpe : pe = CH * H - p)
    (es0 : |s0 - (SH + p)| ≤ 1 / 9007199254740992 * |SH + p| + 1 / 2 ^ 200)
    (hse : se = SH + p - s0)
    (ek1 : |k1 - (SL + se)| ≤ 1 / 9007199254740992 * |SL + se| + 1 / 2 ^ 200)
    (hyk2 : |yk2 - CL * H| ≤ 1 / 9007199254740992 * |CL * H| + 1 / 2 ^ 200)
    (ek2 : |k2 - (yk2 + pe)| ≤ 1 / 9007199254740992 * |yk2 + pe| + 1 / 2 ^ 200)
    (ek3 : |k3 - (k1 + k2)| ≤ 1 / 9007199254740992 * |k1 + k2| + 1 / 2 ^ 200)
    (ek4 : |k4 - CH * L| ≤ 1 / 9007199254740992 * |CH * L| + 1 / 2 ^ 200)
    (et0 : |t0 - (k3 + k4)| ≤ 1 / 9007199254740992 * |k3 + k4| + 1 / 2 ^ 200) :
    |s0 + t0 - (SH + SL + (CH + CL) * H + CH * L)| ≤ 1 / 2 ^ 100 * (|SH| + |H|) + (1 / 2 ^ 51 * t + 1 / 2 ^ 185) ∧
      |t0| ≤ 1 / 2 ^ 48 * (|SH| + |H|) + (2 * t + 1 / 2 ^ 185) ∧
      |s0| ≤ (1 + 1 / 2 ^ 51) * (|SH| + |H|) + 1 / 2 ^ 198 ∧
      |p| ≤ (1 + 1 / 2 ^ 53) * |H| + 1 / 2 ^ 200 := by
  have hσ := abs_nonneg SH
  have hρ := abs_nonneg H
  have hMp : |CH * H| ≤ |H| := by
    rw [abs_mul]; exact mul_le_of_le_one_left hρ hCH
  obtain ⟨-, bp⟩ := fk_err ep hMp
  have hMs0 : |SH + p| ≤ |SH| + ((1 + 1 / 2 ^ 53) * |H| + 1 / 2 ^ 200) := by
    have := abs_add_le SH p; linarith only [this, bp]
  obtain ⟨es0', bs0⟩ := fk_err es0 hMs0
  have bse : |se| ≤ 1 / 2 ^ 52 * (|SH| + |H|) + 1 / 2 ^ 199 := by
    rw [hse, show SH + p - s0 = -(s0 - (SH + p)) by ring, abs_neg]
    linarith only [es0', hσ, hρ]
  have bpe : |pe| ≤ 1 / 2 ^ 52 * |H| + 1 / 2 ^ 199 := by
    rw [hpe, show CH * H - p = -(p - CH * H) by ring, abs_neg]
    have := mul_le_mul_of_nonneg_left hMp (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this, hρ]
  have hM1 : |SL + se| ≤ 1 / 2 ^ 51 * (|SH| + |H|) + 1 / 2 ^ 199 := by
    have := abs_add_le SL se; linarith only [this, hSL, bse, hσ, hρ]
  obtain ⟨e1, b1⟩ := fk_err ek1 hM1
  have hM2 : |CL * H + pe| ≤ 1 / 2 ^ 51 * |H| + 1 / 2 ^ 199 := by
    have h1 := pm hCL (le_refl |H|); have h2 := abs_add_le (CL * H) pe
    linarith only [h1, h2, bpe, hρ]
  obtain ⟨e2, b2⟩ := fk_err2 hyk2 ek2 (pm hCL (le_refl |H|)) hM2
  have hM3 : |k1 + k2| ≤ 1 / 2 ^ 49 * (|SH| + |H|) + 1 / 2 ^ 196 := by
    have := abs_add_le k1 k2; linarith only [this, b1, b2, hσ, hρ]
  obtain ⟨e3, b3⟩ := fk_err ek3 hM3
  have hM4 : |CH * L| ≤ 1 / 2 ^ 51 * |H| + t := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hL
  obtain ⟨e4, b4⟩ := fk_err ek4 hM4
  have hM5 : |k3 + k4| ≤ (1 / 2 ^ 49 + 1 / 2 ^ 100) * (|SH| + |H|) + 1 / 2 ^ 51 * |H| +
      (1 + 1 / 2 ^ 50) * t + 1 / 2 ^ 190 := by
    have := abs_add_le k3 k4; linarith only [this, b3, b4, hσ, hρ, ht0]
  obtain ⟨e5, b5⟩ := fk_err et0 hM5
  have key : s0 + t0 - (SH + SL + (CH + CL) * H + CH * L) =
      (t0 - (k3 + k4)) + (k3 - (k1 + k2)) + (k1 - (SL + se)) + (k2 - (CL * H + pe)) +
        (k4 - CH * L) := by
    rw [hse, hpe]; ring
  refine ⟨?_, by linarith only [b5, hσ, hρ, ht0], by linarith only [bs0, hσ, hρ], by linarith only [bp]⟩
  rw [key]
  have := fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add e5 e3) e1) e2) e4
  linarith only [this, hσ, hρ, ht0]

/-- **The final sums.** The two Fast2Sums (their subtractions exact) and the sum of the tails. -/
private theorem fk_final {s0 w v t0 tc ts h1 l1 h2 l2 q1 q2 q3 l σ ρ t : ℝ} (ht0 : 0 ≤ t) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (bs0 : |s0| ≤ (1 + 1 / 2 ^ 51) * (σ + ρ) + 1 / 2 ^ 198) (bw : |w| ≤ 1 / 12000 * σ + 1 / 2 ^ 199)
    (bv : |v| ≤ 1 / 29000 * ρ + 1 / 2 ^ 197) (bt0 : |t0| ≤ 1 / 2 ^ 48 * (σ + ρ) + (2 * t + 1 / 2 ^ 185))
    (btc : |tc| ≤ 1 / 2 ^ 28 * σ + 1 / 2 ^ 180) (bts : |ts| ≤ 1 / 2 ^ 29 * ρ + (1 / 2 ^ 11 * t + 1 / 2 ^ 180))
    (eh1 : |h1 - (s0 + w)| ≤ 1 / 9007199254740992 * |s0 + w| + 1 / 2 ^ 200)
    (el1 : |l1 - (s0 - h1 + w)| ≤ 1 / 9007199254740992 * |s0 - h1 + w| + 1 / 2 ^ 200)
    (eh2 : |h2 - (h1 + v)| ≤ 1 / 9007199254740992 * |h1 + v| + 1 / 2 ^ 200)
    (el2 : |l2 - (h1 - h2 + v)| ≤ 1 / 9007199254740992 * |h1 - h2 + v| + 1 / 2 ^ 200)
    (eq1 : |q1 - (l1 + l2)| ≤ 1 / 9007199254740992 * |l1 + l2| + 1 / 2 ^ 200)
    (eq2 : |q2 - (tc + ts)| ≤ 1 / 9007199254740992 * |tc + ts| + 1 / 2 ^ 200)
    (eq3 : |q3 - (t0 + q2)| ≤ 1 / 9007199254740992 * |t0 + q2| + 1 / 2 ^ 200)
    (el : |l - (q1 + q3)| ≤ 1 / 9007199254740992 * |q1 + q3| + 1 / 2 ^ 200) :
    |h2 + l - (s0 + w + v + t0 + tc + ts)| ≤ 1 / 2 ^ 78 * (σ + ρ) + (5 / 2 ^ 53 * t + 1 / 2 ^ 180) ∧
      |l| ≤ 1 / 2 ^ 25 * (σ + ρ) + (3 * t + 1 / 2 ^ 170) ∧
      |h1 - (s0 + w)| ≤ 1 / 2 ^ 53 * (2 * (σ + ρ)) + 1 / 2 ^ 196 := by
  -- the Fast2Sums
  have hM1 : |s0 + w| ≤ 2 * (σ + ρ) + 1 / 2 ^ 197 := by
    have := abs_add_le s0 w; linarith only [this, bs0, bw, hσ, hρ, ht0]
  obtain ⟨E1, B1⟩ := fk_eft (X := s0 + w) eh1
    (by rw [show s0 + w - h1 = s0 - h1 + w by ring]; exact el1) hM1
  obtain ⟨eh1', -⟩ := fk_err eh1 hM1
  have hM2 : |h1 + v| ≤ 3 * (σ + ρ) + 1 / 2 ^ 195 := by
    have h2 := abs_add_le h1 v; have h3 := abs_le_of_sub eh1'
    linarith only [h2, h3, hM1, bv, hσ, hρ, ht0]
  obtain ⟨E2, B2, eh2', -⟩ := fk_eft (X := h1 + v) eh2
    (by rw [show h1 + v - h2 = h1 - h2 + v by ring]; exact el2) hM2
  -- the tails
  have hMq1 : |l1 + l2| ≤ 1 / 2 ^ 49 * (σ + ρ) + 1 / 2 ^ 194 := by
    have := abs_add_le l1 l2; linarith only [this, B1, B2, hσ, hρ, ht0]
  obtain ⟨Eq1, Bq1⟩ := fk_err eq1 hMq1
  have hMq2 : |tc + ts| ≤ 1 / 2 ^ 28 * (σ + ρ) + (1 / 2 ^ 10 * t + 1 / 2 ^ 178) := by
    have := abs_add_le tc ts; linarith only [this, btc, bts, hσ, hρ, ht0]
  obtain ⟨Eq2, Bq2⟩ := fk_err eq2 hMq2
  have hMq3 : |t0 + q2| ≤ 1 / 2 ^ 27 * (σ + ρ) + (9 / 4 * t + 1 / 2 ^ 177) := by
    have := abs_add_le t0 q2; linarith only [this, bt0, Bq2, hσ, hρ, ht0]
  obtain ⟨Eq3, Bq3⟩ := fk_err eq3 hMq3
  have hMl : |q1 + q3| ≤ 1 / 2 ^ 26 * (σ + ρ) + (5 / 2 * t + 1 / 2 ^ 176) := by
    have := abs_add_le q1 q3; linarith only [this, Bq1, Bq3, hσ, hρ, ht0]
  obtain ⟨El, Bl⟩ := fk_err el hMl
  have key : h2 + l - (s0 + w + v + t0 + tc + ts) =
      (h2 + l2 - (h1 + v)) + (h1 + l1 - (s0 + w)) + (l - (q1 + q3)) + (q1 - (l1 + l2)) +
        (q3 - (t0 + q2)) + (q2 - (tc + ts)) := by ring
  refine ⟨?_, ?_, by linarith only [eh1', hM1, hσ, hρ, ht0]⟩
  · rw [key]
    have := fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add (fk_abs_add E2 E1) El) Eq1) Eq3) Eq2
    linarith only [this, hσ, hρ, ht0]
  · linarith only [Bl, hMl, hσ, hρ, ht0]

/-- **The total**: the blocks add up to `S·cos(H + L) + C·sin(H + L)`. -/
private theorem fk_total {SH SL CH CL H L s0 w v t0 tc ts h2 l cHL sHL t : ℝ}
    (hCL : |CL| ≤ 1 / 2 ^ 52) (ht0 : 0 ≤ t) (hL : |L| ≤ 1 / 2 ^ 51 * |H| + t)
    (Ecos : |w + tc - (SH + SL) * (cHL - 1)| ≤ 1 / 2 ^ 75 * |SH| + 1 / 2 ^ 180)
    (Esin : |v + ts - (CH + CL) * (sHL - (H + L))| ≤ 1 / 2 ^ 75 * |H| + (1 / 2 ^ 54 * t + 1 / 2 ^ 178))
    (Elead : |s0 + t0 - (SH + SL + (CH + CL) * H + CH * L)| ≤
      1 / 2 ^ 100 * (|SH| + |H|) + (1 / 2 ^ 51 * t + 1 / 2 ^ 185))
    (Efin : |h2 + l - (s0 + w + v + t0 + tc + ts)| ≤
      1 / 2 ^ 78 * (|SH| + |H|) + (5 / 2 ^ 53 * t + 1 / 2 ^ 180)) :
    |h2 + l - ((SH + SL) * cHL + (CH + CL) * sHL)| ≤ 1 / 2 ^ 74 * (|SH| + |H|) + (9 / 10 / 2 ^ 49 * t + 1 / 2 ^ 170) := by
  have hσ := abs_nonneg SH
  have hρ := abs_nonneg H
  have hCLt := pm hCL hL
  have key : h2 + l - ((SH + SL) * cHL + (CH + CL) * sHL) =
      (h2 + l - (s0 + w + v + t0 + tc + ts)) + (w + tc - (SH + SL) * (cHL - 1)) +
        (v + ts - (CH + CL) * (sHL - (H + L))) + (s0 + t0 - (SH + SL + (CH + CL) * H + CH * L)) -
          CL * L := by ring
  rw [key]
  have := fk_abs_sub (fk_abs_add (fk_abs_add (fk_abs_add Efin Ecos) Esin) Elead) hCLt
  linarith only [this, hσ, hρ, ht0]

/-! ## The polynomials -/

/-- `cos v` to degree 8, with its degree-10 remainder. -/
private theorem cos_taylor8 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320)| ≤
      |v| ^ 10 / 3628800 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 9
  rw [show 9 + 1 = 2 * 4 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- `sin v` to degree 9, with its degree-11 remainder. -/
private theorem sin_taylor9 (v : ℝ) :
    |Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 + v ^ 9 / 362880)| ≤
      |v| ^ 11 / 39916800 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le v 10
  rw [Finset.sum_range_succ, show 10 = 2 * 4 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h10 : iteratedDeriv (2 * 4 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h10] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

/-- The cosine polynomial of the kernel, from coefficients near `1/4!`, `-1/6!`, `1/8!`. -/
theorem fk_pc {H C2 C3 C4 : ℝ} (hH : |H| ≤ 1 / 80) (d2 : |C2 - 1 / 24| ≤ 1 / 2 ^ 58)
    (d3 : |C3 + 1 / 720| ≤ 1 / 2 ^ 60) (d4 : |C4 - 1 / 40320| ≤ 1 / 2 ^ 60) :
    |Real.cos H - (1 - H * H / 2 + H * H * (H * H) * (C2 + H * H * (C3 + H * H * C4)))| ≤
      1 / 2 ^ 57 * (H * H * (H * H)) := by
  have ht := cos_taylor8 H
  set X := H * H with hX
  have hX0 : 0 ≤ X := mul_self_nonneg H
  have hX1 : X ≤ 1 / 6400 := by
    rw [hX, ← abs_mul_abs_self]; nlinarith only [hH, abs_nonneg H]
  have hr : |H| ^ 10 = X * X * (X * X * X) := by
    rw [hX, show |H| ^ 10 = (|H| * |H|) ^ 5 by ring, abs_mul_abs_self]; ring
  have key : Real.cos H - (1 - X / 2 + X * X * (C2 + X * (C3 + X * C4))) =
      (Real.cos H - (1 - H ^ 2 / 2 + H ^ 4 / 24 - H ^ 6 / 720 + H ^ 8 / 40320)) -
        X * X * ((C2 - 1 / 24) + X * (C3 + 1 / 720) + X * X * (C4 - 1 / 40320)) := by
    rw [hX]; ring
  rw [key]
  rw [hr] at ht
  have hXX0 : 0 ≤ X * X := mul_nonneg hX0 hX0
  have e : |(C2 - 1 / 24) + X * (C3 + 1 / 720) + X * X * (C4 - 1 / 40320)| ≤
      1 / 2 ^ 58 + 1 / 6400 * (1 / 2 ^ 60) + 1 / 6400 * (1 / 6400) * (1 / 2 ^ 60) := by
    have a := abs_add_le ((C2 - 1 / 24) + X * (C3 + 1 / 720)) (X * X * (C4 - 1 / 40320))
    have b := abs_add_le (C2 - 1 / 24) (X * (C3 + 1 / 720))
    have c := pm (show |X| ≤ 1 / 6400 by rwa [abs_of_nonneg hX0]) d3
    have hXXa : |X * X| ≤ 1 / 6400 * (1 / 6400) := by
      rw [abs_of_nonneg hXX0]; nlinarith only [hX0, hX1]
    have d := pm hXXa d4
    linarith only [a, b, c, d, d2]
  have f := mul_le_mul_of_nonneg_left e hXX0
  rw [← abs_of_nonneg hXX0, ← abs_mul, abs_of_nonneg hXX0] at f
  have g : X * X * (X * X * X) / 3628800 ≤ X * X * (1 / 6400 * (1 / 6400) * (1 / 6400) / 3628800) := by
    have : X * X * X ≤ 1 / 6400 * (1 / 6400) * (1 / 6400) := by
      have := mul_le_mul hX1 hX1 hX0 (by norm_num)
      exact mul_le_mul this hX1 hX0 (by norm_num)
    have := mul_le_mul_of_nonneg_left this hXX0
    linarith only [this]
  have := abs_sub (Real.cos H - (1 - H ^ 2 / 2 + H ^ 4 / 24 - H ^ 6 / 720 + H ^ 8 / 40320))
    (X * X * ((C2 - 1 / 24) + X * (C3 + 1 / 720) + X * X * (C4 - 1 / 40320)))
  nlinarith only [this, ht, f, g, hXX0]

/-- The sine polynomial of the kernel, from coefficients near `-1/3!`, `1/5!`, `-1/7!`, `1/9!`. -/
theorem fk_ps {H S1 S2 S3 S4 : ℝ} (hH : |H| ≤ 1 / 80) (d1 : |S1 + 1 / 6| ≤ 1 / 2 ^ 100)
    (d2 : |S2 - 1 / 120| ≤ 1 / 2 ^ 58) (d3 : |S3 + 1 / 5040| ≤ 1 / 2 ^ 60)
    (d4 : |S4 - 1 / 362880| ≤ 1 / 2 ^ 60) :
    |Real.sin H - (H + H * (H * H) * S1 + H * (H * H * (H * H)) * (S2 + H * H * (S3 + H * H * S4)))| ≤
      1 / 2 ^ 57 * (|H| * (H * H * (H * H))) + 1 / 2 ^ 100 * (|H| * (H * H)) := by
  have ht := sin_taylor9 H
  set X := H * H with hX
  have hX0 : 0 ≤ X := mul_self_nonneg H
  have hX1 : X ≤ 1 / 6400 := by
    rw [hX, ← abs_mul_abs_self]; nlinarith only [hH, abs_nonneg H]
  have hρ := abs_nonneg H
  have hr : |H| ^ 11 = |H| * (X * X * (X * X * X)) := by
    rw [hX, show |H| ^ 11 = |H| * (|H| * |H|) ^ 5 by ring, abs_mul_abs_self]; ring
  have key : Real.sin H - (H + H * X * S1 + H * (X * X) * (S2 + X * (S3 + X * S4))) =
      (Real.sin H - (H - H ^ 3 / 6 + H ^ 5 / 120 - H ^ 7 / 5040 + H ^ 9 / 362880)) -
        H * X * (S1 + 1 / 6) -
        H * (X * X) * ((S2 - 1 / 120) + X * (S3 + 1 / 5040) + X * X * (S4 - 1 / 362880)) := by
    rw [hX]; ring
  rw [key]
  rw [hr] at ht
  have hXX0 : 0 ≤ X * X := mul_nonneg hX0 hX0
  have e : |(S2 - 1 / 120) + X * (S3 + 1 / 5040) + X * X * (S4 - 1 / 362880)| ≤
      1 / 2 ^ 58 + 1 / 6400 * (1 / 2 ^ 60) + 1 / 6400 * (1 / 6400) * (1 / 2 ^ 60) := by
    have a := abs_add_le ((S2 - 1 / 120) + X * (S3 + 1 / 5040)) (X * X * (S4 - 1 / 362880))
    have b := abs_add_le (S2 - 1 / 120) (X * (S3 + 1 / 5040))
    have c := pm (show |X| ≤ 1 / 6400 by rwa [abs_of_nonneg hX0]) d3
    have hXXa : |X * X| ≤ 1 / 6400 * (1 / 6400) := by
      rw [abs_of_nonneg hXX0]; nlinarith only [hX0, hX1]
    have d := pm hXXa d4
    linarith only [a, b, c, d, d2]
  have hHXX : 0 ≤ |H| * (X * X) := mul_nonneg hρ hXX0
  have f := mul_le_mul_of_nonneg_left e hHXX
  have f' : |H * (X * X) * ((S2 - 1 / 120) + X * (S3 + 1 / 5040) + X * X * (S4 - 1 / 362880))| =
      |H| * (X * X) * |(S2 - 1 / 120) + X * (S3 + 1 / 5040) + X * X * (S4 - 1 / 362880)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hXX0]
  have f1 : |H * X * (S1 + 1 / 6)| ≤ |H| * X * (1 / 2 ^ 100) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hX0]
    exact mul_le_mul_of_nonneg_left d1 (mul_nonneg hρ hX0)
  have g : |H| * (X * X * (X * X * X)) / 39916800 ≤
      |H| * (X * X) * (1 / 6400 * (1 / 6400) * (1 / 6400) / 39916800) := by
    have : X * X * X ≤ 1 / 6400 * (1 / 6400) * (1 / 6400) := by
      have := mul_le_mul hX1 hX1 hX0 (by norm_num)
      exact mul_le_mul this hX1 hX0 (by norm_num)
    have := mul_le_mul_of_nonneg_left this hHXX
    linarith only [this]
  have a1 := abs_sub (Real.sin H - (H - H ^ 3 / 6 + H ^ 5 / 120 - H ^ 7 / 5040 + H ^ 9 / 362880) -
    H * X * (S1 + 1 / 6))
    (H * (X * X) * ((S2 - 1 / 120) + X * (S3 + 1 / 5040) + X * X * (S4 - 1 / 362880)))
  have a2 := abs_sub (Real.sin H - (H - H ^ 3 / 6 + H ^ 5 / 120 - H ^ 7 / 5040 + H ^ 9 / 362880))
    (H * X * (S1 + 1 / 6))
  rw [f'] at a1
  nlinarith only [a1, a2, ht, f, f1, g, hHXX]

/-! ## The binary64 program -/

/-- A product with a zero is zero. -/
private theorem fk_mul_zero {a b : Binary64} (h : Fin64 (a * b)) (h0 : val a = 0 ∨ val b = 0) :
    val (a * b) = 0 := by
  rw [mul_val h]
  rcases h0 with h0 | h0 <;> rw [h0] <;> simp [roundAt_of_onGrid onGrid_zero]

/-- `-a/2` is exact for `a` zero or not tiny. -/
private theorem fk_half {a NH : Binary64} (fa : Fin64 a) (fNH : Fin64 NH) (hNH : val NH = -1 / 2)
    (ha1 : |val a| ≤ 1) (h0 : val a = 0 ∨ 1 / 2 ^ 1000 ≤ |val a|) :
    Fin64 (NH * a) ∧ val (NH * a) = -1 / 2 * val a := by
  have hf : Fin64 (NH * a) := mul_fin fNH fa (by
    rw [hNH, abs_mul]
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    norm_num; linarith)
  have hg : OnGrid (val NH * val a) := by
    rw [hNH]
    rcases h0 with h0 | h0
    · rw [h0, mul_zero]; exact onGrid_zero
    obtain ⟨m, e, hme, hm, he⟩ := onGrid_val fa
    have he' : -1073 ≤ e := by
      by_contra hc
      have : e = -1074 := by omega
      rw [hme, this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ))] at h0
      have hm' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
      have : |(m : ℝ)| * 2 ^ (-1074 : ℤ) < 1 / 2 ^ 1000 := by
        calc |(m : ℝ)| * 2 ^ (-1074 : ℤ) < 2 ^ 53 * 2 ^ (-1074 : ℤ) :=
              mul_lt_mul_of_pos_right hm' (by positivity)
          _ ≤ 1 / 2 ^ 1000 := by norm_num
      linarith
    refine ⟨-m, e - 1, ?_, by rwa [abs_neg], by omega⟩
    rw [hme, zpow_sub₀ (by norm_num)]; push_cast; ring
  exact ⟨hf, by rw [mul_exact hf hg, hNH]⟩

/-- **Fast2Sum** with the subtraction exact (Sterbenz): `a - (a + b)` for `|b| ≤ |a|/4`. -/
theorem fk_f2s {a b : Binary64} (fab : Fin64 (a + b)) (fa : Fin64 a)
    (fd : Fin64 (a - (a + b))) (hb : |val b| ≤ |val a| / 4)
    (ha : val a = 0 ∨ 1 / 2 ^ 1000 ≤ |val a|) :
    val (a - (a + b)) = val a - val (a + b) := by
  have hs := add_val fab
  rcases ha with h0 | ha
  · have hb0 : val b = 0 := by rw [h0, abs_zero] at hb; exact abs_nonpos_iff.1 (by linarith)
    rw [sub_exact fd]; rw [hs, h0, hb0, add_zero, roundAt_of_onGrid onGrid_zero, sub_zero]
    exact onGrid_zero
  rw [sub_val fd]
  set A := val a
  set S := val (a + b)
  have he : |S - (A + val b)| ≤ u * |A + val b| + η := by rw [hs]; exact roundAt_err _
  have hu := u_eq
  have hη : η ≤ 1 / 2 ^ 1075 := by
    rw [show (1 : ℝ) / 2 ^ 1075 = 2 ^ (-1075 : ℤ) by norm_num]
  have hsA : |S - A| ≤ |A| / 2 := by
    have h1 : |A + val b| ≤ |A| + |A| / 4 := (abs_add_le _ _).trans (by linarith)
    have h2 : |S - A| ≤ |S - (A + val b)| + |val b| := by
      have := abs_add_le (S - (A + val b)) (val b)
      rw [show S - (A + val b) + val b = S - A by ring] at this; exact this
    have : η ≤ |A| / 8 := by
      have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 / 8 := by norm_num
      linarith
    rw [hu] at he
    nlinarith [abs_nonneg A]
  have hsg : 0 ≤ A * S := by
    rcases le_or_gt 0 A with hA | hA
    · have : 0 ≤ S := by
        have := (abs_le.1 hsA).1; rw [abs_of_nonneg hA] at this; linarith
      exact mul_nonneg hA this
    · have : S ≤ 0 := by
        have := (abs_le.1 hsA).2; rw [abs_of_neg hA] at this; linarith
      exact mul_nonneg_of_nonpos_of_nonpos hA.le this
  have h1 : |A| ≤ 2 * |S| := by
    have := abs_sub_abs_le_abs_sub A S; rw [abs_sub_comm] at hsA; linarith
  have h2 : |S| ≤ 2 * |A| := by have := abs_le_of_sub hsA; linarith
  exact Model.roundAt_sub_eq_of_sterbenz_of_same_sign fmt ((onGrid_iff _).2 (onGrid_val fa))
    ((onGrid_iff _).2 (onGrid_val fab)) hsg h1 h2

/-- **The subtractions of the two Fast2Sums are exact** (`s0 - h1` and `h1 - h2`), by Sterbenz: the
first because `|w|` is small against `|s0|` and `s0` is not tiny, the second likewise for `v`. -/
private theorem fk_exact {sh ch rh w v : Binary64} (fp : Fin64 (ch * rh)) (fs0 : Fin64 (sh + ch * rh))
    (fh1 : Fin64 (sh + ch * rh + w)) (fdd1 : Fin64 (sh + ch * rh - (sh + ch * rh + w)))
    (fh2 : Fin64 (sh + ch * rh + w + v))
    (fdd2 : Fin64 (sh + ch * rh + w - (sh + ch * rh + w + v)))
    (hSH : |val sh| ≤ 1) (hh : |val rh| ≤ 1 / 80) (hCH : |val ch| ≤ 1)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hrh1 : val sh = 0 → val rh = 0 ∨ 1 / 2 ^ 170 ≤ |val rh|)
    (hw0 : val sh = 0 → val w = 0) (hv0 : (val ch = 0 ∨ val rh = 0) → val v = 0)
    (ep : |val (ch * rh) - val ch * val rh| ≤ u * |val ch * val rh| + η)
    (hp80 : |val (ch * rh)| ≤ 1 / 80 + 1 / 2 ^ 59)
    (es0 : |val (sh + ch * rh) - (val sh + val (ch * rh))| ≤
      1 / 9007199254740992 * |val sh + val (ch * rh)| + 1 / 2 ^ 200)
    (eh1 : |val (sh + ch * rh + w) - (val (sh + ch * rh) + val w)| ≤
      1 / 9007199254740992 * |val (sh + ch * rh) + val w| + 1 / 2 ^ 200)
    (Bs0 : |val (sh + ch * rh)| ≤ (1 + 1 / 2 ^ 51) * (|val sh| + |val rh|) + 1 / 2 ^ 198)
    (Bw : |val w| ≤ 1 / 12000 * |val sh| + 1 / 2 ^ 199)
    (Bv : |val v| ≤ 1 / 29000 * |val rh| + 1 / 2 ^ 197) :
    val (sh + ch * rh - (sh + ch * rh + w)) = val (sh + ch * rh) - val (sh + ch * rh + w) ∧
      val (sh + ch * rh + w - (sh + ch * rh + w + v)) =
        val (sh + ch * rh + w) - val (sh + ch * rh + w + v) := by
  have hη := η_le
  have hu := u_eq
  have hρ := abs_nonneg (val rh)
  -- `ch·rh` is zero or not tiny when `sh = 0`
  have hp0 : val sh = 0 → val (ch * rh) = 0 ∨ 1 / 2 ^ 180 ≤ |val (ch * rh)| := fun hs0 => by
    rcases hch0 with h0 | hc
    · exact Or.inl (fk_mul_zero fp (Or.inl h0))
    rcases hrh1 hs0 with h0 | hr
    · exact Or.inl (fk_mul_zero fp (Or.inr h0))
    right
    have h1 : 1 / 2 ^ 178 ≤ |val ch * val rh| := by
      rw [abs_mul]
      calc (1 : ℝ) / 2 ^ 178 = 1 / 256 * (1 / 2 ^ 170) := by norm_num
        _ ≤ _ := mul_le_mul hc hr (by norm_num) (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub (val ch * val rh) (val (ch * rh))
    rw [abs_sub_comm] at this
    rw [hu] at ep
    generalize η = E at ep hη
    linarith only [h1, this, ep, hη]
  have hs0p : val sh = 0 → val (sh + ch * rh) = val (ch * rh) := fun h0 => by
    rw [add_val fs0, h0, zero_add, roundAt_of_onGrid (onGrid_val fp)]
  -- `s0` when `sh ≠ 0`
  have hs0big : 1 / 64 ≤ |val sh| → 3 / 1000 ≤ |val (sh + ch * rh)| := fun hs => by
    have h4 := abs_sub_abs_le_abs_sub (val sh) (-val (ch * rh))
    rw [abs_neg, sub_neg_eq_add] at h4
    have h2 : |val sh + val (ch * rh)| ≤ 2 := by
      have := abs_add_le (val sh) (val (ch * rh)); linarith only [this, hSH, hp80]
    have h3 := abs_sub_abs_le_abs_sub (val sh + val (ch * rh)) (val (sh + ch * rh))
    rw [abs_sub_comm] at h3
    linarith only [hs, es0, h4, h2, h3, hp80]
  refine ⟨?_, ?_⟩
  · refine fk_f2s fh1 fs0 fdd1 (by
        rcases hsh0 with h0 | hs
        · rw [hw0 h0, abs_zero]; positivity
        · have := hs0big hs; linarith only [this, Bw, hSH])
      (by
        rcases hsh0 with h0 | hs
        · rw [hs0p h0]
          rcases hp0 h0 with h | h
          · exact Or.inl h
          · right; exact (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 180).trans h
        · right; exact (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 3 / 1000).trans (hs0big hs))
  -- the second Fast2Sum
  have hh1p : val sh = 0 → val (sh + ch * rh + w) = val (ch * rh) := fun h0 => by
    rw [add_val fh1, hs0p h0, hw0 h0, add_zero, roundAt_of_onGrid (onGrid_val fp)]
  have F2 : (|val v| ≤ |val (sh + ch * rh + w)| / 4) ∧
      (val (sh + ch * rh + w) = 0 ∨ 1 / 2 ^ 1000 ≤ |val (sh + ch * rh + w)|) := by
    rcases hsh0 with h0 | hs
    · rw [hh1p h0]
      by_cases hz0 : val ch = 0 ∨ val rh = 0
      · rw [hv0 hz0, fk_mul_zero fp hz0]; simp
      push Not at hz0
      have hc := hch0.resolve_left hz0.1
      have hr := (hrh1 h0).resolve_left hz0.2
      have hpl : 1 / 256 * |val rh| ≤ |val ch * val rh| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc hρ
      have hpu : |val ch * val rh| ≤ |val rh| := by
        rw [abs_mul]; exact mul_le_of_le_one_left hρ hCH
      have epu := ep
      rw [hu] at epu
      have := abs_sub_abs_le_abs_sub (val ch * val rh) (val (ch * rh))
      rw [abs_sub_comm (val ch * val rh)] at this
      have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 170 / 2000 := by norm_num
      have h2 : (1 : ℝ) / 2 ^ 197 ≤ 1 / 2 ^ 170 / 2000 := by norm_num
      generalize η = E at epu hη
      constructor
      · linarith only [Bv, hpl, this, epu, hpu, hr, h2, hη]
      · right; linarith only [hpl, this, epu, hr, h1, hη]
    · have := hs0big hs
      have h3 : |val (sh + ch * rh) + val w| ≤ 3 := by
        have := abs_add_le (val (sh + ch * rh)) (val w)
        have h6 : |val (sh + ch * rh)| ≤ 2 + 1 / 2 ^ 100 := by linarith only [Bs0, hSH, hh]
        have h7 : (1 : ℝ) / 12000 * |val sh| ≤ 1 / 12000 := by linarith only [hSH]
        linarith only [this, h6, h7, Bw]
      have h4 := abs_sub_abs_le_abs_sub (val (sh + ch * rh)) (-val w)
      rw [abs_neg, sub_neg_eq_add] at h4
      have h5 := abs_sub_abs_le_abs_sub (val (sh + ch * rh) + val w) (val (sh + ch * rh + w))
      rw [abs_sub_comm] at h5
      have h7 : (1 : ℝ) / 12000 * |val sh| ≤ 1 / 12000 := by linarith only [hSH]
      have h8 : (1 : ℝ) / 29000 * |val rh| ≤ 1 / 29000 / 80 := by linarith only [hh]
      have h9 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 1000 := by norm_num
      constructor
      · linarith only [Bv, this, h3, h4, h5, eh1, Bw, h7, h8]
      · right; linarith only [this, h3, h4, h5, eh1, Bw, h7, h9]
  exact fk_f2s fh2 fh1 fdd2 F2.1 F2.2

/-- `ab - RN(ab)` by `fmsN`, within `2^-53·|ab - RN(ab)| + 2^-200` of it however small `a` and
`b` (Dekker's product is exact unless its error terms underflow). -/
private theorem fk_fms (nf : Bool) {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hA1 : A ≤ 2 ^ 64) (hB1 : B ≤ 2 ^ 64)
    (hAB : A * B ≤ 2 ^ 11) :
    Fin64 (fmsN nf a b (a * b)) ∧
      |val (fmsN nf a b (a * b)) - (val a * val b - val (a * b))| ≤
        1 / 9007199254740992 * |val a * val b - val (a * b)| + 1 / 2 ^ 200 ∧
      |val (fmsN nf a b (a * b))| ≤ 2 * (A * B + (2 * (A * B) + 1)) + 1 := by
  have hAB' : |val a * val b| ≤ A * B := pm hA hB
  have e64 : (2 : ℝ) ^ (64 : ℤ) = 2 ^ 64 := by norm_num
  have e11 : (2 : ℝ) ^ (11 : ℤ) = 2 ^ 11 := by norm_num
  obtain ⟨fp, -, bp⟩ := rn_mul fa fb hA hB (by linarith only [hAB])
  obtain ⟨-, fd, ed⟩ := fmsN_near nf fa fb (by rw [e64]; linarith only [hA, hA1])
    (by rw [e64]; linarith only [hB, hB1]) (by rw [e11]; linarith only [hAB', hAB])
  have e := ed.trans (add_le_add le_rfl (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200))
  rw [u_eq] at e
  refine ⟨fd, e, ?_⟩
  have hX : |val a * val b - val (a * b)| ≤ A * B + (2 * (A * B) + 1) := by
    have := abs_sub (val a * val b) (val (a * b)); linarith only [this, hAB', bp]
  have hX0 : 0 ≤ A * B + (2 * (A * B) + 1) := (abs_nonneg _).trans hX
  have := abs_le_of_sub e
  linarith only [this, hX, hX0]

/-- `ab + c` by `fmaN`: `P + c` rounded, with `P` within `2^-53·|ab|` of `ab` (`ab` itself with
FMA). -/
private theorem fk_fmaN (nf : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C)
    (hAB : 2 * (A * B) + 1 + C ≤ 2 ^ 64) :
    Fin64 (fmaN nf a b c) ∧ (∃ P : ℝ,
      |P - val a * val b| ≤ 1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 200 ∧
      |val (fmaN nf a b c) - (P + val c)| ≤ 1 / 9007199254740992 * |P + val c| + 1 / 2 ^ 200) ∧
      |val (fmaN nf a b c)| ≤ 2 * (2 * (A * B) + 1 + C) + 1 := by
  have hAB' : |val a * val b| ≤ A * B := pm hA hB
  have hA0 : 0 ≤ A * B := (abs_nonneg _).trans hAB'
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1000 : ℤ) := by norm_num
  obtain ⟨ff, P, eP, ex⟩ := fmaN_spec nf fa fb fc (by linarith only [hAB', hAB, big, hC0])
    (by linarith only [hC, hAB, big, hA0])
  have eP' := weaken_η eP
  have ex' := weaken_η ex
  refine ⟨ff, ⟨P, eP', ex'⟩, ?_⟩
  have h1 := abs_le_of_sub eP'
  have hPc : |P + val c| ≤ 2 * (A * B) + 1 + C := by
    have := abs_add_le P (val c); linarith only [this, h1, hAB', hC, hA0]
  have h2 := abs_le_of_sub ex'
  have hM0 : 0 ≤ 2 * (A * B) + 1 + C := by linarith only [hA0, hC0]
  linarith only [h2, hPc, hM0]

/-- **The kernel program**, with FMA or without (`nf`), against `sin(a + rh + rl) = S·cos(rh + rl) + C·sin(rh + rl)` with the
table's `S ≈ sh + sl`, `C ≈ ch + cl`, on a reduction with `|rl| ≤ 2^-51·|rh| + t`: finite, within
`2^-74·(|sh| + |rh|) + 0.9·2^-49·t + 2^-170`, and the tail `l` small. -/
theorem c64FKN_specT (nf : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 75) {NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64}
    (fNH : Fin64 NH) (fS1h : Fin64 S1h) (fS1l : Fin64 S1l) (fS2 : Fin64 S2) (fS3 : Fin64 S3)
    (fS4 : Fin64 S4) (fC2 : Fin64 C2) (fC3 : Fin64 C3) (fC4 : Fin64 C4)
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (frl : Fin64 rl)
    (hNH : val NH = -1 / 2) (hS1h : |val S1h| ≤ 1 / 5) (hS1l : |val S1l| ≤ 1 / 2 ^ 55)
    (hS2 : |val S2| ≤ 1 / 119) (hS3 : |val S3| ≤ 1 / 5039) (hS4 : |val S4| ≤ 1 / 360000)
    (hC2 : |val C2| ≤ 1 / 24) (hC3 : |val C3| ≤ 1 / 719) (hC4 : |val C4| ≤ 1 / 40000)
    (hpc : |Real.cos (val rh) - (1 - val rh * val rh / 2 + val rh * val rh * (val rh * val rh) *
      (val C2 + val rh * val rh * (val C3 + val rh * val rh * val C4)))| ≤
        1 / 2 ^ 57 * (val rh * val rh * (val rh * val rh)))
    (hps : |Real.sin (val rh) - (val rh + val rh * (val rh * val rh) * (val S1h + val S1l) +
      val rh * (val rh * val rh * (val rh * val rh)) *
        (val S2 + val rh * val rh * (val S3 + val rh * val rh * val S4)))| ≤
        1 / 2 ^ 57 * (|val rh| * (val rh * val rh * (val rh * val rh))) +
          1 / 2 ^ 100 * (|val rh| * (val rh * val rh)))
    (hSH : |val sh| ≤ 1) (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCH : |val ch| ≤ 1)
    (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + t)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hrh1 : val sh = 0 → val rh = 0 ∨ 1 / 2 ^ 170 ≤ |val rh|) :
    Fin64 (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 ∧
      Fin64 (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 ∧
      |val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 +
          val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 -
        ((val sh + val sl) * Real.cos (val rh + val rl) +
          (val ch + val cl) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 74 * (|val sh| + |val rh|) + (9 / 10 / 2 ^ 49 * t + 1 / 2 ^ 170) ∧
      |val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2| ≤
        1 / 2 ^ 25 * (|val sh| + |val rh|) + (3 * t + 1 / 2 ^ 170) := by
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 51 * |val rh| ≤ 1 / 2 ^ 51 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith only [this, hl, ht1]
  have b1 : |val S1h| ≤ 1 := hS1h.trans (by norm_num)
  have b1l : |val S1l| ≤ 1 := hS1l.trans (by norm_num)
  have b2 : |val S2| ≤ 1 := hS2.trans (by norm_num)
  have b3 : |val S3| ≤ 1 := hS3.trans (by norm_num)
  have b4 : |val S4| ≤ 1 := hS4.trans (by norm_num)
  have c2 : |val C2| ≤ 1 := hC2.trans (by norm_num)
  have c3 : |val C3| ≤ 1 := hC3.trans (by norm_num)
  have c4 : |val C4| ≤ 1 := hC4.trans (by norm_num)
  have mh : |val NH| ≤ 1 := by rw [hNH]; norm_num
  have hSL1 : |val sl| ≤ 1 := hSL.trans (by
    have := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52) hSH; linarith only [this])
  have hCL1 : |val cl| ≤ 1 := hCL.trans (by norm_num)
  have nb : ∀ {x : Binary64} {X : ℝ}, Fin64 x → |val x| ≤ X → Fin64 (-x) ∧ |val (-x)| ≤ X :=
    fun hx h => ⟨neg_fin hx, by rw [val_neg hx, abs_neg]; exact h⟩
  -- `z`, `ze`
  obtain ⟨fz, ez, bz⟩ := rn_mul frh frh h1 h1 (by norm_num)
  obtain ⟨fze, eze, bze⟩ := fk_fms nf frh frh h1 h1 (by norm_num) (by norm_num) (by norm_num)
  -- `p`, `pe`, `s0`, `se`
  obtain ⟨fp, ep, bp⟩ := rn_mul fch frh hCH h1 (by norm_num)
  obtain ⟨fnp, bnp⟩ := nb fp bp
  obtain ⟨fpeF, -, -⟩ := rn_fma fch frh fnp hCH h1 bnp (by norm_num)
  obtain ⟨fs0, es0, bs0⟩ := rn_add fsh fp hSH bp (by norm_num)
  obtain ⟨fd, -, bd⟩ := rn_sub fsh fs0 hSH bs0 (by norm_num)
  obtain ⟨fse, -, bse⟩ := rn_add fd fp bd bp (by norm_num)
  have hchrh : |val ch * val rh| ≤ 1 / 80 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hh
  have hp80 : |val (ch * rh)| ≤ 1 / 80 + 1 / 2 ^ 59 := by
    have := abs_le_of_sub ep
    have hη := η_le
    rw [u_eq] at this
    generalize η = E at this hη
    linarith only [this, hη, hchrh]
  have hsmall : |val (ch * rh)| < 1 / 64 := by linarith only [hp80]
  obtain ⟨-, hse⟩ := d1_eft fsh fch frh fp fpeF fs0 fd fse hch0 hrh0 hsh0 hsmall
  obtain ⟨-, fpe, hpe⟩ := fmsN_exact0 nf fch frh
    (hch0.imp_right fun h => le_trans (by norm_num) h) hCH
    (hrh0.imp_right fun h => le_trans (by norm_num) h) h1
  have bpe : |val (fmsN nf ch rh (ch * rh))| ≤ 1 := by
    have := weaken_η ep
    rw [hpe, abs_sub_comm]; linarith only [this, hchrh]
  -- `hs = -sh/2`, `w`, `we`
  have hsh0' : val sh = 0 ∨ 1 / 2 ^ 1000 ≤ |val sh| := by
    rcases hsh0 with h | h
    · exact Or.inl h
    · right; exact (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 64).trans h
  obtain ⟨fhs, vhs⟩ := fk_half fsh fNH hNH hSH hsh0'
  have bhs : |val (NH * sh)| ≤ 1 := by rw [vhs, abs_mul]; norm_num; linarith only [hSH]
  obtain ⟨fw, ew, bw⟩ := rn_mul fhs fz bhs bz (by norm_num)
  obtain ⟨fwe, ewe, bwe⟩ := fk_fms nf fhs fz bhs bz (by norm_num) (by norm_num) (by norm_num)
  -- `m`, `me`, `n`, `ne`, `v`, `ve`
  obtain ⟨fm, em, bm⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fme, eme, bme⟩ := fk_fms nf frh fz h1 bz (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fn, en, bn⟩ := rn_mul fm fS1h bm b1 (by norm_num)
  obtain ⟨fne, ene, bne⟩ := fk_fms nf fm fS1h bm b1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fv, ev, bv⟩ := rn_mul fch fn hCH bn (by norm_num)
  obtain ⟨fve, eve, bve⟩ := fk_fms nf fch fn hCH bn (by norm_num) (by norm_num) (by norm_num)
  -- the polynomials
  obtain ⟨fz2, ez2, bz2⟩ := rn_mul fz fz bz bz (by norm_num)
  obtain ⟨fc1, ⟨yc1, hyc1, ec1⟩, bc1⟩ := fk_fmaN nf fz fC4 fC3 bz c4 c3 (by norm_num)
  obtain ⟨fc2, ⟨yc2, hyc2, ec2⟩, bc2⟩ := fk_fmaN nf fz fc1 fC2 bz bc1 c2 (by norm_num)
  obtain ⟨fpcs, epcs, bpcs⟩ := rn_mul fz2 fc2 bz2 bc2 (by norm_num)
  obtain ⟨fd1, ⟨yd1, hyd1, ed1⟩, bd1⟩ := fk_fmaN nf fz fS4 fS3 bz b4 b3 (by norm_num)
  obtain ⟨fd2, ⟨yd2, hyd2, ed2⟩, bd2⟩ := fk_fmaN nf fz fd1 fS2 bz bd1 b2 (by norm_num)
  obtain ⟨fzz, ezz, bzz⟩ := rn_mul fz fd2 bz bd2 (by norm_num)
  obtain ⟨fpss, epss, bpss⟩ := rn_mul fm fzz bm bzz (by norm_num)
  -- `tc`
  obtain ⟨fa0, ea0, ba0⟩ := rn_mul fNH fsl mh hSL1 (by norm_num)
  obtain ⟨fa1, ⟨ya1, hya1, ea1⟩, ba1⟩ := fk_fmaN nf fa0 fz fwe ba0 bz bwe (by norm_num)
  obtain ⟨fb, eb, bb⟩ := rn_mul frh frl h1 hl1 (by norm_num)
  obtain ⟨fnsh, bnsh⟩ := nb fsh hSH
  obtain ⟨fa2, ⟨ya2, hya2, ea2⟩, ba2⟩ := fk_fmaN nf fnsh fb fa1 bnsh bb ba1 (by norm_num)
  rw [val_neg fsh] at hya2
  obtain ⟨fa3, ⟨ya3, hya3, ea3⟩, ba3⟩ := fk_fmaN nf fhs fze fa2 bhs bze ba2 (by norm_num)
  obtain ⟨ftc, ⟨ytc, hytc, etc⟩, btc⟩ := fk_fmaN nf fsh fpcs fa3 hSH bpcs ba3 (by norm_num)
  -- `ts`
  obtain ⟨fg1, eg1, bg1⟩ := rn_mul frh fze h1 bze (by norm_num)
  obtain ⟨fg2, eg2, bg2⟩ := rn_add fme fg1 bme bg1 (by norm_num)
  obtain ⟨fg3, ⟨yg3, hyg3, eg3⟩, bg3⟩ := fk_fmaN nf fm fS1l fne bm b1l bne (by norm_num)
  obtain ⟨fg4, ⟨yg4, hyg4, eg4⟩, bg4⟩ := fk_fmaN nf fg2 fS1h fg3 bg2 b1 bg3 (by norm_num)
  obtain ⟨fg5, eg5, bg5⟩ := rn_add fpss fg4 bpss bg4 (by norm_num)
  obtain ⟨fzh, ezh, bzh⟩ := rn_mul fNH fz mh bz (by norm_num)
  obtain ⟨fg6, eg6, bg6⟩ := rn_mul fzh frl bzh hl1 (by norm_num)
  obtain ⟨fg7, eg7, bg7⟩ := rn_add fg5 fg6 bg5 bg6 (by norm_num)
  obtain ⟨fg8, ⟨yg8, hyg8, eg8⟩, bg8⟩ := fk_fmaN nf fcl fn fve hCL1 bn bve (by norm_num)
  obtain ⟨fts, ⟨yts, hyts, ets⟩, bts⟩ := fk_fmaN nf fch fg7 fg8 hCH bg7 bg8 (by norm_num)
  -- `t0`
  obtain ⟨fk1, ek1, bk1⟩ := rn_add fsl fse hSL1 bse (by norm_num)
  obtain ⟨fk2, ⟨yk2, hyk2, ek2⟩, bk2⟩ := fk_fmaN nf fcl frh fpe hCL1 h1 bpe (by norm_num)
  obtain ⟨fk3, ek3, bk3⟩ := rn_add fk1 fk2 bk1 bk2 (by norm_num)
  obtain ⟨fk4, ek4, bk4⟩ := rn_mul fch frl hCH hl1 (by norm_num)
  obtain ⟨ft0, et0, bt0⟩ := rn_add fk3 fk4 bk3 bk4 (by norm_num)
  -- the Fast2Sums
  obtain ⟨fh1, eh1, bh1⟩ := rn_add fs0 fw bs0 bw (by norm_num)
  obtain ⟨fdd1, -, bdd1⟩ := rn_sub fs0 fh1 bs0 bh1 (by norm_num)
  obtain ⟨fl1, el1, bl1⟩ := rn_add fdd1 fw bdd1 bw (by norm_num)
  obtain ⟨fh2, eh2, bh2⟩ := rn_add fh1 fv bh1 bv (by norm_num)
  obtain ⟨fdd2, -, bdd2⟩ := rn_sub fh1 fh2 bh1 bh2 (by norm_num)
  obtain ⟨fl2, el2, bl2⟩ := rn_add fdd2 fv bdd2 bv (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_add fl1 fl2 bl1 bl2 (by norm_num)
  obtain ⟨fq2, eq2, bq2⟩ := rn_add ftc fts btc bts (by norm_num)
  obtain ⟨fq3, eq3, bq3⟩ := rn_add ft0 fq2 bt0 bq2 (by norm_num)
  obtain ⟨fl, el, -⟩ := rn_add fq1 fq3 bq1 bq3 (by norm_num)
  dsimp only [c64FKSN]
  refine ⟨fh2, fl, ?_⟩
  -- the blocks
  obtain ⟨hX0, hX1, hz, hzz, hze, -⟩ := fk_z hh (weaken_η ez) eze
  obtain ⟨Ecos, Bw, Btc⟩ := fk_cos hh ht1 hl hSL rfl hX0 hX1 hz hzz hze vhs (weaken_η ew)
    ewe (weaken_η ez2) hyc1 ec1 hyc2 ec2 (weaken_η epcs)
    (by have := weaken_η ea0; rwa [hNH] at this) hya1 ea1 (weaken_η eb) hya2 ea2 hya3 ea3 hytc etc
    hC2 hC3 hC4 hpc
  obtain ⟨Esin, Bv, Bts⟩ := fk_sin hh ht0 ht1 hl hCH hCL rfl hX0 hX1 hz hzz hze (weaken_η em)
    eme (weaken_η en) ene (weaken_η ev) eve hyd1 ed1 hyd2 ed2 (weaken_η ezz) (weaken_η epss)
    (weaken_η eg1) (weaken_η eg2) hyg3 eg3 hyg4 eg4 (weaken_η eg5)
    (by have := weaken_η ezh; rwa [hNH] at this) (weaken_η eg6) (weaken_η eg7) hyg8 eg8 hyts ets
    hS1h hS1l hS2 hS3 hS4 hps
  obtain ⟨Elead, Bt0, Bs0, Bp⟩ := fk_lead ht0 hl hSL hCH hCL (weaken_η ep) hpe (weaken_η es0)
    hse (weaken_η ek1) hyk2 ek2 (weaken_η ek3) (weaken_η ek4) (weaken_η et0)
  -- the subtractions of the Fast2Sums are exact
  have hη := η_le
  have hu := u_eq
  have hw0 : val sh = 0 → val (NH * sh * (rh * rh)) = 0 := fun h0 =>
    fk_mul_zero fw (Or.inl (by rw [vhs, h0, mul_zero]))
  have hv0 : (val ch = 0 ∨ val rh = 0) → val (ch * (rh * (rh * rh) * S1h)) = 0 := fun h => by
    rcases h with h | h
    · exact fk_mul_zero fv (Or.inl h)
    · exact fk_mul_zero fv (Or.inr (fk_mul_zero fn (Or.inl (fk_mul_zero fm (Or.inl h)))))
  have hσ := abs_nonneg (val sh)
  have hρ := abs_nonneg (val rh)
  obtain ⟨d1e, d2e⟩ := fk_exact fp fs0 fh1 fdd1 fh2 fdd2 hSH hh hCH hch0 hsh0 hrh1 hw0 hv0 ep hp80
    (weaken_η es0) (weaken_η eh1) Bs0 Bw Bv
  rw [d1e] at el1
  rw [d2e] at el2
  obtain ⟨Efin, Bl, -⟩ := fk_final ht0 hσ hρ Bs0 Bw Bv Bt0 Btc Bts (weaken_η eh1)
    (weaken_η el1) (weaken_η eh2) (weaken_η el2) (weaken_η eq1) (weaken_η eq2) (weaken_η eq3)
    (weaken_η el)
  exact ⟨fk_total hCL ht0 hl Ecos Esin Elead Efin, Bl⟩

/-- **The kernel program**, with FMA or without (`nf`), against `sin(a + rh + rl) = S·cos(rh + rl) + C·sin(rh + rl)` with the
table's `S ≈ sh + sl`, `C ≈ ch + cl`: finite, within `2^-74·(|sh| + |rh|) + 2^-125`, and the tail
`l` small. -/
theorem c64FKN_spec (nf : Bool) {NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64}
    (fNH : Fin64 NH) (fS1h : Fin64 S1h) (fS1l : Fin64 S1l) (fS2 : Fin64 S2) (fS3 : Fin64 S3)
    (fS4 : Fin64 S4) (fC2 : Fin64 C2) (fC3 : Fin64 C3) (fC4 : Fin64 C4)
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (frl : Fin64 rl)
    (hNH : val NH = -1 / 2) (hS1h : |val S1h| ≤ 1 / 5) (hS1l : |val S1l| ≤ 1 / 2 ^ 55)
    (hS2 : |val S2| ≤ 1 / 119) (hS3 : |val S3| ≤ 1 / 5039) (hS4 : |val S4| ≤ 1 / 360000)
    (hC2 : |val C2| ≤ 1 / 24) (hC3 : |val C3| ≤ 1 / 719) (hC4 : |val C4| ≤ 1 / 40000)
    (hpc : |Real.cos (val rh) - (1 - val rh * val rh / 2 + val rh * val rh * (val rh * val rh) *
      (val C2 + val rh * val rh * (val C3 + val rh * val rh * val C4)))| ≤
        1 / 2 ^ 57 * (val rh * val rh * (val rh * val rh)))
    (hps : |Real.sin (val rh) - (val rh + val rh * (val rh * val rh) * (val S1h + val S1l) +
      val rh * (val rh * val rh * (val rh * val rh)) *
        (val S2 + val rh * val rh * (val S3 + val rh * val rh * val S4)))| ≤
        1 / 2 ^ 57 * (|val rh| * (val rh * val rh * (val rh * val rh))) +
          1 / 2 ^ 100 * (|val rh| * (val rh * val rh)))
    (hSH : |val sh| ≤ 1) (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCH : |val ch| ≤ 1)
    (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hrh1 : val sh = 0 → val rh = 0 ∨ 1 / 2 ^ 170 ≤ |val rh|) :
    Fin64 (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 ∧
      Fin64 (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 ∧
      |val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 +
          val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 -
        ((val sh + val sl) * Real.cos (val rh + val rl) +
          (val ch + val cl) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 74 * (|val sh| + |val rh|) + 1 / 2 ^ 125 ∧
      |val (c64FKSN nf NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2| ≤
        1 / 2 ^ 25 * (|val sh| + |val rh|) + 1 / 2 ^ 74 := by
  obtain ⟨h1, h2, h3, h4⟩ := c64FKN_specT nf (t := 1 / 2 ^ 76) (by norm_num) (by norm_num) fNH fS1h fS1l fS2
    fS3 fS4 fC2 fC3 fC4 fsh fsl fch fcl frh frl hNH hS1h hS1l hS2 hS3 hS4 hC2 hC3 hC4 hpc hps hSH hSL
    hCH hCL hch0 hsh0 hh hl hrh0 hrh1
  exact ⟨h1, h2, h3.trans (add_le_add le_rfl (by norm_num)), h4.trans (add_le_add le_rfl (by norm_num))⟩

/-- **The kernel program** with FMA (`c64FKSN false`). -/
theorem c64FK_spec {NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl : Binary64}
    (fNH : Fin64 NH) (fS1h : Fin64 S1h) (fS1l : Fin64 S1l) (fS2 : Fin64 S2) (fS3 : Fin64 S3)
    (fS4 : Fin64 S4) (fC2 : Fin64 C2) (fC3 : Fin64 C3) (fC4 : Fin64 C4)
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (frl : Fin64 rl)
    (hNH : val NH = -1 / 2) (hS1h : |val S1h| ≤ 1 / 5) (hS1l : |val S1l| ≤ 1 / 2 ^ 55)
    (hS2 : |val S2| ≤ 1 / 119) (hS3 : |val S3| ≤ 1 / 5039) (hS4 : |val S4| ≤ 1 / 360000)
    (hC2 : |val C2| ≤ 1 / 24) (hC3 : |val C3| ≤ 1 / 719) (hC4 : |val C4| ≤ 1 / 40000)
    (hpc : |Real.cos (val rh) - (1 - val rh * val rh / 2 + val rh * val rh * (val rh * val rh) *
      (val C2 + val rh * val rh * (val C3 + val rh * val rh * val C4)))| ≤
        1 / 2 ^ 57 * (val rh * val rh * (val rh * val rh)))
    (hps : |Real.sin (val rh) - (val rh + val rh * (val rh * val rh) * (val S1h + val S1l) +
      val rh * (val rh * val rh * (val rh * val rh)) *
        (val S2 + val rh * val rh * (val S3 + val rh * val rh * val S4)))| ≤
        1 / 2 ^ 57 * (|val rh| * (val rh * val rh * (val rh * val rh))) +
          1 / 2 ^ 100 * (|val rh| * (val rh * val rh)))
    (hSH : |val sh| ≤ 1) (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCH : |val ch| ≤ 1)
    (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hrh1 : val sh = 0 → val rh = 0 ∨ 1 / 2 ^ 170 ≤ |val rh|) :
    Fin64 (c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 ∧
      Fin64 (c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 ∧
      |val (c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).1 +
          val (c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2 -
        ((val sh + val sl) * Real.cos (val rh + val rl) +
          (val ch + val cl) * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 74 * (|val sh| + |val rh|) + 1 / 2 ^ 125 ∧
      |val (c64FKS NH S1h S1l S2 S3 S4 C2 C3 C4 sh sl ch cl rh rl).2| ≤
        1 / 2 ^ 25 * (|val sh| + |val rh|) + 1 / 2 ^ 74 :=
  c64FKN_spec false fNH fS1h fS1l fS2 fS3 fS4 fC2 fC3 fC4 fsh fsl fch fcl frh frl hNH hS1h hS1l hS2 hS3 hS4 hC2 hC3 hC4 hpc hps hSH hSL hCH hCL hch0 hsh0 hh hl hrh0 hrh1

end Mathri.Sin
