/-
The kernel of the binary64 `jincpi` of huge arguments, in any rounding mode, with FMA: for `1 ≤ B ≤ 4` the pair `(q, c)` is
`2/π²/(B·√B)` to about `2^-90` (`bigK_spec`), from one square root and one division:

    s = √B,   r = B - s²,   D = B·s,   d = (B·s - D) + r·s/2        D + d ≈ B·√B
    q = C/D,  c = ((C - q·D) + (Cl - q·d))·q/C                      C + Cl = 2/π²
-/
module

public import Mathri.F64.Mode
public import Mathri.IR.Mode
public import Mathri.Special.F64.Pair
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64

set_option exponentiation.threshold 2000

/-- `2/π²` as a pair, and `π²/2`. -/
def kCh : Binary64 := ExecFloat.Binary.ofNatBits 0x3fc9f02f6222c720
def kCl : Binary64 := ExecFloat.Binary.ofNatBits 0xbc624a918f92ba3d
def kCi : Binary64 := ExecFloat.Binary.ofNatBits 0x4013bd3cc9be45de
def kHf : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe0000000000000

/-- `(q, c)`. -/
def bigK (m : Mode) (B : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.sqrt B m
  let r := fma64M m (-s) s B
  let D := mul64M m B s
  let d := fma64M m r (mul64M m s kHf) (fma64M m B s (-D))
  let q := div64M m kCh D
  let e := add64M m (fma64M m (-q) D kCh) (fma64M m (-q) d kCl)
  (q, mul64M m e (mul64M m q kCi))

/-! ## The operations -/

private theorem rE (m : Mode) {v A : ℝ} (h : |v| ≤ A) : |Model.roundAt fmt v m - v| ≤ A / 2 ^ 52 + 1 / 2 ^ 200 := by
  have h1 := roundAtM_err m v
  rw [u_val] at h1
  have h2 : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have h3 : 2 * (1 / 2 ^ 53) * |v| = |v| / 2 ^ 52 := by ring
  have h4 : |v| / 2 ^ 52 ≤ A / 2 ^ 52 := div_le_div_of_nonneg_right h (by positivity)
  linarith only [h1, h2, h3, h4]

private theorem big {v A : ℝ} (h : |v| ≤ A) (hA : A ≤ 64) : |v| ≤ 2 ^ (1023 : ℤ) := (h.trans hA).trans (by norm_num)

private theorem mE (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {A : ℝ} (h : |val a * val b| ≤ A) (hA : A ≤ 64) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - val a * val b| ≤ A / 2 ^ 52 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (big h hA)
  exact ⟨f, by rw [v]; exact rE m h⟩

private theorem aE (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {A : ℝ} (h : |val a + val b| ≤ A) (hA : A ≤ 64) :
    Fin64 (add64M m a b) ∧ |val (add64M m a b) - (val a + val b)| ≤ A / 2 ^ 52 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (big h hA)
  exact ⟨f, by rw [v]; exact rE m h⟩

private theorem fE (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A : ℝ} (h : |val a * val b + val c| ≤ A) (hA : A ≤ 64) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c) - (val a * val b + val c)| ≤ A / 2 ^ 52 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := fmaM_val m fa fb fc (big h hA)
  exact ⟨f, by rw [v]; exact rE m h⟩

private theorem dE (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (b0 : val b ≠ 0) {A : ℝ} (h : |val a / val b| ≤ A) (hA : A ≤ 64) :
    Fin64 (div64M m a b) ∧ |val (div64M m a b) - val a / val b| ≤ A / 2 ^ 52 + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := divM_spec m fa fb b0 (big h hA)
  exact ⟨f, by rw [v]; exact rE m h⟩

/-- `|ab - a'b'|` from the differences. -/
private theorem mulD {a a' b b' x y X Y : ℝ} (h1 : |a - a'| ≤ x) (h2 : |b - b'| ≤ y) (hX : |a'| ≤ X) (hY : |b| ≤ Y) : |a * b - a' * b'| ≤ x * Y + X * y := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul h1 hY (abs_nonneg _) ((abs_nonneg _).trans h1)
  · exact mul_le_mul hX h2 (abs_nonneg _) ((abs_nonneg _).trans hX)

private theorem mulB {a b X Y : ℝ} (h1 : |a| ≤ X) (h2 : |b| ≤ Y) : |a * b| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

private theorem tri {a b x y : ℝ} (h1 : |a - b| ≤ x) (h2 : |b| ≤ y) : |a| ≤ x + y := by
  have := abs_sub_abs_le_abs_sub a b
  linarith only [this, h1, h2]

private theorem add3 {a b c x y z : ℝ} (h1 : |a| ≤ x) (h2 : |b| ≤ y) (h3 : |c| ≤ z) : |a + b + c| ≤ x + y + z :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

theorem kC_ok : Fin64 kCh ∧ Fin64 kCl ∧ Fin64 kCi ∧ val kCh = 228155022448185 / 2 ^ 50 ∧ |val kCl| ≤ 1 / 2 ^ 56 ∧ val kCi = 2778046668940015 / 2 ^ 49 ∧
    |val kCh + val kCl - 2 / Real.pi ^ 2| ≤ 1 / 2 ^ 90 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x3fc9f02f6222c720) (q := (228155022448185 / 2 ^ 50 : ℚ)) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbc624a918f92ba3d) (q := (-5148538620262973 / 2 ^ 109 : ℚ)) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x4013bd3cc9be45de) (q := (2778046668940015 / 2 ^ 49 : ℚ)) (by decide +kernel)
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  push_cast at v0 v1 v2
  change val kCh = _ at v0
  change val kCl = _ at v1
  change val kCi = _ at v2
  refine ⟨f0, f1, f2, v0, by rw [v1, abs_le]; constructor <;> norm_num, v2, ?_⟩
  have hπ := Real.pi_pos
  have a := pow_le_pow_left₀ (by norm_num) p0 2
  have b := pow_le_pow_left₀ hπ.le p1 2
  have c : 2 / Real.pi ^ 2 ≤ 2 / (248902613312231085230521944621 / 79228162514264337593543950336) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) a
  have d : 2 / (248902613312231085230521944624 / 79228162514264337593543950336) ^ 2 ≤ 2 / Real.pi ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) b
  rw [v0, v1, abs_le]
  norm_num at c d ⊢
  constructor <;> linarith only [c, d]

private theorem num3 {R e : ℝ} (hR : |R| ≤ 2) (he : |e| ≤ 1 / 2 ^ 50) :
    |R * R * (R - e) + (R * R - (R - e) * (R - e)) * ((R - e) / 2) - R * R * R| ≤ 1 / 2 ^ 97 := by
  rw [show R * R * (R - e) + (R * R - (R - e) * (R - e)) * ((R - e) / 2) - R * R * R = e * e * (e / 2 - 3 / 2 * R) by ring]
  have a := mulB (mulB he he) (show |e / 2 - 3 / 2 * R| ≤ 4 by
    have := abs_le.1 hR; have := abs_le.1 he
    rw [abs_le]; constructor <;> norm_num at * <;> linarith)
  exact a.trans (by norm_num)

/-- **The pair.** -/
theorem bigK_spec (m : Mode) {B : Binary64} (fB : Fin64 B) (B1 : 1 ≤ val B) (B4 : val B ≤ 4) :
    Fin64 (bigK m B).1 ∧ Fin64 (bigK m B).2 ∧ |val (bigK m B).2| ≤ 1 / 2 ^ 38 ∧
      |val (bigK m B).1 + val (bigK m B).2 - 2 / Real.pi ^ 2 / (val B * √(val B))| ≤ 1 / 2 ^ 78 := by
  obtain ⟨fCh, fCl, fCi, vCh, bCl, vCi, eC⟩ := kC_ok
  obtain ⟨fH, vH⟩ : Fin64 kHf ∧ val kHf = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    push_cast at v; exact ⟨f, v⟩
  have B0 : 0 ≤ val B := by linarith only [B1]
  have R1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 B1
  have R2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [B4]⟩
  have hR : √(val B) * √(val B) = val B := Real.mul_self_sqrt B0
  obtain ⟨fs, vs⟩ := sqrtM_spec m fB B0
  have es := rE m (v := √(val B)) (A := 2) (by rw [abs_of_nonneg (by linarith only [R1])]; exact R2)
  rw [← vs] at es
  unfold bigK
  dsimp only
  generalize ExecFloat.Binary.sqrt B m = s at *
  generalize hRR : √(val B) = R at *
  have aR : |R| ≤ 2 := by rw [abs_of_nonneg (by linarith only [R1])]; exact R2
  have es : |val s - R| ≤ 1 / 2 ^ 50 := es.trans (by norm_num)
  have as : |val s| ≤ 3 := (tri es aR).trans (by norm_num)
  have aB : |val B| ≤ 4 := by rw [abs_of_nonneg B0]; exact B4
  -- the residual of the root
  have b1 : |val B - val s * val s| ≤ 1 / 2 ^ 47 := by
    rw [← hR, show R * R - val s * val s = (val s - R) * -(R + val s) by ring]
    refine (mulB es ((abs_neg _).trans_le ((abs_add_le _ _).trans (add_le_add aR as)))).trans (by norm_num)
  have ns := val_neg fs
  obtain ⟨fr, er⟩ := fE m (neg_fin fs) fs fB (A := 1 / 2 ^ 47) (by rw [ns, show -val s * val s + val B = val B - val s * val s by ring]; exact b1) (by norm_num)
  rw [ns, show -val s * val s + val B = val B - val s * val s by ring] at er
  generalize fma64M m (-s) s B = r at *
  have er : |val r - (val B - val s * val s)| ≤ 1 / 2 ^ 98 := er.trans (by norm_num)
  have ar : |val r| ≤ 1 / 2 ^ 46 := (tri er b1).trans (by norm_num)
  -- `B·s`
  obtain ⟨fD, eD⟩ := mE m fB fs (mulB aB as) (by norm_num)
  generalize mul64M m B s = D at *
  have eD : |val D - val B * val s| ≤ 1 / 2 ^ 48 := eD.trans (by norm_num)
  have nD := val_neg fD
  obtain ⟨ff, ef⟩ := fE m fB fs (neg_fin fD) (A := 1 / 2 ^ 48) (by rw [nD, ← sub_eq_add_neg, abs_sub_comm]; exact eD) (by norm_num)
  rw [nD, ← sub_eq_add_neg] at ef
  generalize fma64M m B s (-D) = f at *
  have ef : |val f - (val B * val s - val D)| ≤ 1 / 2 ^ 99 := ef.trans (by norm_num)
  have af : |val f| ≤ 1 / 2 ^ 47 := (tri ef ((abs_sub_comm _ _).trans_le eD)).trans (by norm_num)
  obtain ⟨fh, eh⟩ := mE m fs fH (A := 2) (by rw [vH]; exact (mulB as (by rw [abs_of_pos (by norm_num)] : |(1 : ℝ) / 2| ≤ 1 / 2)).trans (by norm_num)) (by norm_num)
  rw [vH] at eh
  generalize mul64M m s kHf = h at *
  have eh : |val h - val s / 2| ≤ 1 / 2 ^ 50 := by rw [show val s / 2 = val s * (1 / 2) by ring]; exact eh.trans (by norm_num)
  have ah : |val h| ≤ 2 := (tri eh (show |val s / 2| ≤ 3 / 2 by rw [abs_div, abs_two]; linarith only [as])).trans (by norm_num)
  obtain ⟨fd, ed⟩ := fE m fr fh ff (A := 1 / 2 ^ 44) ((abs_add_le _ _).trans ((add_le_add (mulB ar ah) af).trans (by norm_num))) (by norm_num)
  generalize fma64M m r h f = d at *
  have ed : |val d - (val r * val h + val f)| ≤ 1 / 2 ^ 95 := ed.trans (by norm_num)
  have ad : |val d| ≤ 1 / 2 ^ 43 := (tri ed ((abs_add_le _ _).trans (add_le_add (mulB ar ah) af))).trans (by norm_num)
  -- the denominator
  have eT : |val D + val d - R * R * R| ≤ 1 / 2 ^ 93 := by
    have t1 := mulD er eh b1 ah
    have t2 := num3 aR (e := R - val s) (by rw [abs_sub_comm]; exact es)
    rw [hR, show R - (R - val s) = val s by ring] at t2
    rw [hR, show val D + val d - val B * R = (val d - (val r * val h + val f)) + (val f - (val B * val s - val D)) +
      ((val r * val h - (val B - val s * val s) * (val s / 2)) + (val B * val s + (val B - val s * val s) * (val s / 2) - val B * R)) by ring]
    exact (add3 ed ef ((abs_add_le _ _).trans (add_le_add t1 t2))).trans (by norm_num)
  have T1 : 1 ≤ R * R * R := by rw [hR]; exact one_le_mul_of_one_le_of_one_le B1 R1
  have T8 : R * R * R ≤ 8 := by rw [hR]; exact (mul_le_mul B4 R2 (by linarith only [R1]) (by norm_num)).trans (by norm_num)
  have eV : val B * R = R * R * R := by rw [hR]
  rw [eV]
  clear eV hR hRR b1 er eD ef eh ed
  generalize R * R * R = T at *
  have D0 : 9 / 10 ≤ val D := by
    have a := abs_le.1 eT; have b := abs_le.1 ad; norm_num at a b; linarith only [a.1, b.2, T1]
  have D9 : val D ≤ 9 := by
    have a := abs_le.1 eT; have b := abs_le.1 ad; norm_num at a b; linarith only [a.2, b.1, T8]
  have aD : |val D| ≤ 9 := by rw [abs_of_nonneg (by linarith only [D0])]; exact D9
  have D00 : val D ≠ 0 := by intro h; rw [h] at D0; norm_num at D0
  -- the quotient
  have Ch0 : |val kCh| ≤ 1 / 4 := by rw [vCh, abs_of_pos (by norm_num)]; norm_num
  have q1 : |val kCh / val D| ≤ 1 / 3 := by
    rw [abs_div, abs_of_pos (show 0 < val D by linarith only [D0]), div_le_iff₀ (by linarith only [D0])]; linarith only [D0, Ch0]
  obtain ⟨fq, eq⟩ := dE m fCh fD D00 q1 (by norm_num)
  generalize div64M m kCh D = q at *
  have eq : |val q - val kCh / val D| ≤ 1 / 2 ^ 53 := eq.trans (by norm_num)
  have aq : |val q| ≤ 1 / 2 := (tri eq q1).trans (by norm_num)
  have nq := val_neg fq
  have b2 : |-val q * val D + val kCh| ≤ 1 / 2 ^ 49 := by
    rw [show -val q * val D + val kCh = -((val q - val kCh / val D) * val D) by field_simp; ring, abs_neg]
    exact (mulB eq aD).trans (by norm_num)
  obtain ⟨f1, e1⟩ := fE m (neg_fin fq) fD fCh (show |val (-q) * val D + val kCh| ≤ 1 / 2 ^ 49 by rw [nq]; exact b2) (by norm_num)
  rw [nq] at e1
  have b3 : |-val q * val d + val kCl| ≤ 1 / 2 ^ 43 := (abs_add_le _ _).trans ((add_le_add (mulB ((abs_neg _).trans_le aq) ad) bCl).trans (by norm_num))
  obtain ⟨f2, e2⟩ := fE m (neg_fin fq) fd fCl (show |val (-q) * val d + val kCl| ≤ 1 / 2 ^ 43 by rw [nq]; exact b3) (by norm_num)
  rw [nq] at e2
  generalize fma64M m (-q) D kCh = x1 at *
  generalize fma64M m (-q) d kCl = x2 at *
  have a1 : |val x1| ≤ 1 / 2 ^ 48 := (tri e1 b2).trans (by norm_num)
  have a2 : |val x2| ≤ 1 / 2 ^ 42 := (tri e2 b3).trans (by norm_num)
  obtain ⟨fe, ee⟩ := aE m f1 f2 ((abs_add_le _ _).trans (add_le_add a1 a2)) (by norm_num)
  generalize add64M m x1 x2 = e at *
  have ae : |val e| ≤ 1 / 2 ^ 41 := (tri ee ((abs_add_le _ _).trans (add_le_add a1 a2))).trans (by norm_num)
  have eR : |val e - (val kCh + val kCl - val q * (val D + val d))| ≤ 1 / 2 ^ 92 := by
    rw [show val e - (val kCh + val kCl - val q * (val D + val d)) = (val e - (val x1 + val x2)) + (val x1 - (-val q * val D + val kCh)) + (val x2 - (-val q * val d + val kCl)) by ring]
    exact (add3 ee e1 e2).trans (by norm_num)
  -- the inverse
  have Ci0 : |val kCi| ≤ 5 := by rw [vCi, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fg, eg⟩ := mE m fq fCi (mulB aq Ci0) (by norm_num)
  generalize mul64M m q kCi = g at *
  have T0 : 0 < T := by linarith only [T1]
  have eg2 : |val g - 1 / T| ≤ 1 / 2 ^ 40 := by
    have t1 : |(val q - val kCh / val D) * val kCi| ≤ 1 / 2 ^ 53 * 5 := mulB eq Ci0
    have t2 : |(val kCh * val kCi - 1) * (1 / val D)| ≤ 1 / 2 ^ 48 * 2 := by
      refine mulB (by rw [vCh, vCi, abs_le]; constructor <;> norm_num) ?_
      rw [abs_of_pos (by have : 0 < val D := by linarith only [D0]
                         positivity), div_le_iff₀ (by linarith only [D0])]; linarith only [D0]
    have t3 : |1 / val D - 1 / T| ≤ 1 / 2 ^ 41 := by
      rw [show 1 / val D - 1 / T = (T - val D) / (val D * T) by field_simp, abs_div, abs_of_pos (mul_pos (by linarith only [D0]) T0 : 0 < val D * T),
        div_le_iff₀ (mul_pos (by linarith only [D0]) T0)]
      have k1 : |T - val D| ≤ 1 / 2 ^ 42 := by
        rw [show T - val D = -(val D + val d - T) + val d by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; exact (add_le_add eT ad).trans (by norm_num)
      have k2 : 9 / 10 * 1 ≤ val D * T := mul_le_mul D0 T1 (by norm_num) (by linarith only [D0])
      norm_num at k1 k2 ⊢; linarith only [k1, k2]
    rw [show val g - 1 / T = (val g - val q * val kCi) + ((val q - val kCh / val D) * val kCi) + ((val kCh * val kCi - 1) * (1 / val D) + (1 / val D - 1 / T)) by field_simp; ring]
    exact (add3 eg t1 ((abs_add_le _ _).trans (add_le_add t2 t3))).trans (by norm_num)
  have i1 : |1 / T| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one T0]; exact T1
  have ag : |val g| ≤ 2 := (tri eg2 i1).trans (by norm_num)
  obtain ⟨fc, ec⟩ := mE m fe fg (mulB ae ag) (by norm_num)
  generalize mul64M m e g = c at *
  refine ⟨fq, fc, (tri ec (mulB ae ag)).trans (by norm_num), ?_⟩
  have u1 := mulD (a := val g) (a' := 1 / T) (b := val e) (b' := val kCh + val kCl - val q * (val D + val d)) eg2 eR i1 ae
  have u2 : |(val q * (T - (val D + val d)) + (val kCh + val kCl - 2 / Real.pi ^ 2)) * (1 / T)| ≤ 1 / 2 ^ 89 * 1 := by
    refine mulB ((abs_add_le _ _).trans ((add_le_add (mulB aq ((abs_sub_comm _ _).trans_le eT)) eC).trans (by norm_num))) i1
  rw [show val q + val c - 2 / Real.pi ^ 2 / T = (val c - val e * val g) + (val g * val e - 1 / T * (val kCh + val kCl - val q * (val D + val d))) +
    (val q * (T - (val D + val d)) + (val kCh + val kCl - 2 / Real.pi ^ 2)) * (1 / T) by field_simp; ring]
  exact (add3 ec u1 u2).trans (by norm_num)

end Mathri.Special.Jincpi.F64
