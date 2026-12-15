/-
The tail of the CellPoly `tanf` (docs/cellpoly.md, docs/tanf.md) against `tan` or `-cot` of `πW/2`:
from a reduced argument `u` near `W`, with `S̃ = rnd(u·u)`,

    sn = rnd(u·Ps(S̃)) ≈ sin(πu/2),   c = Pc(S̃) ≈ cos(πu/2)       (Estrin's scheme, `scpEstM`)
    y = rnd(sn/c)  (N even)  or  rnd(c/sn)  (N odd)

lies within `(2^-47 - 2^-60)·|T| + 2η` of `T = sin(πW/2)/cos(πW/2)` or `cos(πW/2)/sin(πW/2)`
(`tcpTail_err`).

The domain `[0, Smax]` of `S = u²` is cut at the points `bs`; on each piece `[s0, s1]` a rational
check (`tcpPieceOK`) bounds both Estrin's schemes (`scpEstChk`), and turns the polynomials'
accuracy (`Ps` against the Taylor polynomial of `sin(pu)/u`, `Pc` against that of `cos(pu)`, with
`p` near `π/2`, proved by an instance with `interval`) and the roundings into relative errors of
the numerator and the denominator against `sin(πW/2)` and `cos(πW/2)`, the reduction's included
(`tcp_sin_red`, `tcp_cos_red`); `tcp_quot` and `tcp_round` give the bound.
-/
module

public import Mathri.Tan.F32.CR.CellPoly.Poly
public import Mathri.Tan.F32.CR.CellPoly.Err
public import Mathri.Sin.F32.CR.CellPoly.Core
import Mathri.F64.Exact
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin FloatLib.Floats
open Mathri.IR (Mode)

/-- The bound on `|u|`. -/
def tcpB : ℚ := 50782 / 100000

/-- The parameters of the accuracy of `Ps` and `Pc`: `|π/2 - p| ≤ ep`,
`|Ps(S) - scpTaylor p N S| ≤ d0 + d1·S` and `|Pc(S) - tcpTaylorC p Nc S| ≤ dc` on `[0, tcpB²]`. -/
structure TcpAcc where
  p : ℚ
  ep : ℚ
  N : ℕ
  d0 : ℚ
  d1 : ℚ
  Nc : ℕ
  dc : ℚ

/-- The Taylor remainder of `sin(pu)` on `|u| ≤ tcpB`, over `|u|`. -/
def TcpAcc.remS (a : TcpAcc) : ℚ :=
  |a.p| ^ (2 * a.N + 3) * tcpB ^ (2 * a.N + 2) / (2 * a.N + 3).factorial

/-- The bound on `|Pc(u²) - cos(πu/2)|`. -/
def TcpAcc.Dc (a : TcpAcc) : ℚ :=
  a.dc + (|a.p| * tcpB) ^ (2 * a.Nc + 2) / (2 * a.Nc + 2).factorial + a.ep * tcpB

/-- The relative error of the numerator `sn` against `sin(πW/2)`, from the polynomial's `ds` and
the kernel's `ks` relative to `u·Ps(u²)`. -/
def tcpAlphaS (ds ks : ℚ) : ℚ := 7 / 2 ^ 53 + (ds + ks) / (1 - ds) * (1 + 7 / 2 ^ 53) + 1 / 2 ^ 160

/-- The relative error of the denominator `c` against `cos(πW/2)`. -/
def tcpAlphaC (E D : ℚ) : ℚ := 1 / 2 ^ 50 + (E + D) / (68 / 100)

/-- The total relative error from those of the numerator and the denominator. -/
def tcpTot (αs αc : ℚ) : ℚ :=
  let e1 := (αs + αc) / (1 - max αs αc)
  e1 + scpE * (1 + e1)

/-- The check of one piece `[s0, s1]`: both Estrin's schemes stay below `2^60`, `Ps ≥ lo > 0`,
`Pc ≥ loc > 0`, and the total relative error is below `2^-47 - 2^-60`. -/
def tcpPieceOK (cq pc : List ℚ) (a : TcpAcc) (s0 s1 : ℚ) : Bool :=
  let c := scpEstChk s0 s1 cq
  let cc := scpEstChk s0 s1 pc
  let lo := c.1
  let E := c.2.2.1
  let ks := E / lo + scpE * (1 + E / lo)
  let D := a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.remS + a.ep
  let ds := D / lo
  let αs := tcpAlphaS ds ks
  let αc := tcpAlphaC cc.2.2.1 a.Dc
  c.2.2.2 && cc.2.2.2 && decide (0 ≤ s0) && decide (0 < lo) && decide (0 < cc.1) &&
    decide (c.2.1 + E ≤ 2 ^ 60) && decide (cc.2.1 + cc.2.2.1 ≤ 2 ^ 60) && decide (0 ≤ D) &&
    decide (ds < 1) && decide (0 ≤ a.Dc) && decide (max αs αc < 1) &&
    decide (tcpTot αs αc ≤ 1 / 2 ^ 47 - 1 / 2 ^ 60)

/-- Every piece between consecutive points passes. -/
def tcpPiecesOK (cq pc : List ℚ) (a : TcpAcc) : List ℚ → Bool
  | s0 :: s1 :: rest => tcpPieceOK cq pc a s0 s1 && tcpPiecesOK cq pc a (s1 :: rest)
  | _ => true

/-- A point of `[b, last]` lies in a piece. -/
theorem tcpPieces_find (cq pc : List ℚ) (a : TcpAcc) :
    ∀ (b : ℚ) (rest : List ℚ), rest ≠ [] → tcpPiecesOK cq pc a (b :: rest) = true →
      ∀ S : ℝ, (b : ℝ) ≤ S → S ≤ (((b :: rest).getLast (by simp)) : ℝ) →
        ∃ s0 s1 : ℚ, tcpPieceOK cq pc a s0 s1 = true ∧ (s0 : ℝ) ≤ S ∧ S ≤ s1
  | _, [], h, _, _, _, _ => absurd rfl h
  | b, s1 :: rest, _, hok, S, h0, h1 => by
    simp only [tcpPiecesOK, Bool.and_eq_true] at hok
    by_cases hS : S ≤ s1
    · exact ⟨b, s1, hok.1, h0, hS⟩
    · cases rest with
      | nil => simp at h1; exact absurd h1 hS
      | cons s2 rest =>
        refine tcpPieces_find cq pc a s1 (s2 :: rest) (by simp) hok.2 S (le_of_not_ge hS) ?_
        simpa using h1

/-- The numerator and the denominator against `sin(πW/2)` and `cos(πW/2)`, on reals. -/
private theorem tcp_parts {sn Ys sa sb c Pc ca cb ks ds E D rs : ℝ}
    (hsn : |sn - Ys| ≤ ks * |Ys| + 2 * η) (hYs : |Ys - sa| ≤ ds * |Ys|)
    (hsab : |sa - sb| ≤ rs * |sb|) (hsb : 1 / 2 ^ 31 ≤ |sb|) (hds : ds < 1) (hds0 : 0 ≤ ds)
    (hks0 : 0 ≤ ks) (hrs : rs = 7 / 2 ^ 53)
    (hc : |c - Pc| ≤ E) (hPc : |Pc - ca| ≤ D) (hcab : |ca - cb| ≤ 1 / 2 ^ 50 * cb)
    (hcb : 68 / 100 ≤ cb) (hE0 : 0 ≤ E) (hD0 : 0 ≤ D) :
    |sn - sb| ≤ (7 / 2 ^ 53 + (ds + ks) / (1 - ds) * (1 + 7 / 2 ^ 53) + 1 / 2 ^ 160) * |sb| ∧
      |c - cb| ≤ (1 / 2 ^ 50 + (E + D) / (68 / 100)) * |cb| := by
  subst hrs
  constructor
  · have ht := scp_total hds hds0 hks0 hsab hYs hsn
    have hη := two_eta
    have h1 : ((scpEta2 : ℚ) : ℝ) ≤ 1 / 2 ^ 160 * |sb| := by
      rw [scpEta2]; push_cast
      have : (1 : ℝ) / 2 ^ 160 * (1 / 2 ^ 31) ≤ 1 / 2 ^ 160 * |sb| :=
        mul_le_mul_of_nonneg_left hsb (by norm_num)
      have h2 : (2 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 160 * (1 / 2 ^ 31) := by norm_num
      linarith only [this, h2]
    have e : (7 / 2 ^ 53 + (ds + ks) / (1 - ds) * (1 + 7 / 2 ^ 53) + 1 / 2 ^ 160) * |sb| =
        (7 / 2 ^ 53 + (ds + ks) * (1 + 7 / 2 ^ 53) / (1 - ds)) * |sb| + 1 / 2 ^ 160 * |sb| := by
      ring
    rw [e]
    linarith only [ht, hη, h1]
  · have hcb0 : 0 < cb := by linarith only [hcb]
    rw [abs_of_pos hcb0]
    have e : c - cb = (c - Pc) + (Pc - ca) + (ca - cb) := by ring
    have k := abs_add_three (c - Pc) (Pc - ca) (ca - cb)
    rw [← e] at k
    have h1 : E + D ≤ (E + D) / (68 / 100) * cb := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hcb (add_nonneg hE0 hD0)
      linarith only [this]
    have e2 : (1 / 2 ^ 50 + (E + D) / (68 / 100)) * cb = 1 / 2 ^ 50 * cb + (E + D) / (68 / 100) * cb := by
      ring
    rw [e2]
    linarith only [k, hc, hPc, hcab, h1]

/-- The relative errors are at most `1/2` when the total is small. -/
private theorem tcp_alpha_half {αs αc : ℝ} (hαs0 : 0 ≤ αs) (hαc0 : 0 ≤ αc) (hmax : max αs αc < 1)
    (htot : (αs + αc) / (1 - max αs αc) + (scpE : ℝ) * (1 + (αs + αc) / (1 - max αs αc)) ≤
      1 / 2 ^ 47 - 1 / 2 ^ 60) : αs ≤ 1 / 2 ∧ αc ≤ 1 / 2 := by
  have hm1 : 0 < 1 - max αs αc := by linarith only [hmax]
  have he0 : 0 ≤ (αs + αc) / (1 - max αs αc) := div_nonneg (by linarith only [hαs0, hαc0]) hm1.le
  have h : (αs + αc) / (1 - max αs αc) ≤ 1 := by
    have : (0 : ℝ) ≤ (scpE : ℝ) * (1 + (αs + αc) / (1 - max αs αc)) := by unfold scpE; positivity
    have h47 : (1 : ℝ) / 2 ^ 47 - 1 / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [htot, this, h47]
  rw [div_le_one hm1] at h
  rcases le_total αs αc with k | k
  · rw [max_eq_right k] at h; constructor <;> linarith only [h, k, hαs0, hαc0]
  · rw [max_eq_left k] at h; constructor <;> linarith only [h, k, hαs0, hαc0]

/-- One branch: `rnd(n/d)` against `N/D`. -/
private theorem tcp_branch (m : Mode) {n d : Binary64} {N Dn αn αd e1 : ℝ} (hnf : Fin64 n)
    (hdf : Fin64 d) (hD : Dn ≠ 0) (hn : |val n - N| ≤ αn * |N|) (hd : |val d - Dn| ≤ αd * |Dn|)
    (hαn0 : 0 ≤ αn) (hαd : αd < 1) (hnb : |val n| ≤ 2) (hdb : 1 / 2 ^ 33 ≤ |val d|)
    (hle : (αn + αd) / (1 - αd) ≤ e1)
    (htot : e1 + (scpE : ℝ) * (1 + e1) ≤ 1 / 2 ^ 47 - 1 / 2 ^ 60) :
    Fin64 (ExecFloat.Binary.div n d m) ∧
      |val (ExecFloat.Binary.div n d m) - N / Dn| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |N / Dn| + 2 * η := by
  have hd0 : val d ≠ 0 := by intro h; rw [h, abs_zero] at hdb; linarith only [hdb]
  have hq : |val n / val d| ≤ 2 ^ (1023 : ℤ) := by
    refine big64 ?_
    rw [abs_div, div_le_iff₀ (by linarith only [hdb])]
    have : (2 : ℝ) ^ 64 * (1 / 2 ^ 33) ≤ 2 ^ 64 * |val d| :=
      mul_le_mul_of_nonneg_left hdb (by norm_num)
    have h2 : (2 : ℝ) ≤ 2 ^ 64 * (1 / 2 ^ 33) := by norm_num
    linarith only [this, h2, hnb]
  obtain ⟨hyf, hye⟩ := divM_err m hnf hdf hd0 hq
  refine ⟨hyf, ?_⟩
  have hqq := tcp_quot hD hαd hαn0 hn hd
  have hqq' : |val n / val d - N / Dn| ≤ e1 * |N / Dn| :=
    hqq.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  rw [two_u] at hye
  have ht := tcp_round (by unfold scpE; positivity) hqq' hye
  have := mul_le_mul_of_nonneg_right htot (abs_nonneg (N / Dn))
  linarith only [ht, this]

/-- Both branches, from the numerator's and the denominator's relative errors. -/
private theorem tcp_final (m : Mode) {sn Ct : Binary64} {Sb Cb αs αc : ℝ} (hsf : Fin64 sn)
    (hcf : Fin64 Ct) (hns : |val sn - Sb| ≤ αs * |Sb|) (hdc : |val Ct - Cb| ≤ αc * |Cb|)
    (hsb : 1 / 2 ^ 31 ≤ |Sb|) (hSb1 : |Sb| ≤ 1) (hcb : 68 / 100 ≤ Cb) (hCb1 : Cb ≤ 1)
    (hαs0 : 0 ≤ αs) (hαc0 : 0 ≤ αc) (hmax : max αs αc < 1)
    (htot : (αs + αc) / (1 - max αs αc) + (scpE : ℝ) * (1 + (αs + αc) / (1 - max αs αc)) ≤
      1 / 2 ^ 47 - 1 / 2 ^ 60) (odd : Bool) :
    Fin64 (ExecFloat.Binary.div (if odd then Ct else sn) (if odd then sn else Ct) m) ∧
      |val (ExecFloat.Binary.div (if odd then Ct else sn) (if odd then sn else Ct) m) -
        (if odd then Cb / Sb else Sb / Cb)| ≤
        (1 / 2 ^ 47 - 1 / 2 ^ 60) * |(if odd then Cb / Sb else Sb / Cb)| + 2 * η := by
  obtain ⟨hs2, hc2⟩ := tcp_alpha_half hαs0 hαc0 hmax htot
  have hm1 : 0 < 1 - max αs αc := by linarith only [hmax]
  have hCb0 : 0 < Cb := by linarith only [hcb]
  have hCa : |Cb| = Cb := abs_of_pos hCb0
  have hSb0 : Sb ≠ 0 := by intro h; rw [h, abs_zero] at hsb; linarith only [hsb]
  have hsnb : |val sn| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val sn) Sb
    have h3 : αs * |Sb| ≤ 1 / 2 * 1 := mul_le_mul hs2 hSb1 (abs_nonneg _) (by norm_num)
    linarith only [this, hns, hSb1, h3]
  have hsnlo : 1 / 2 ^ 33 ≤ |val sn| := by
    have := abs_sub_abs_le_abs_sub Sb (val sn); rw [abs_sub_comm] at this
    have h3 : αs * |Sb| ≤ 1 / 2 * |Sb| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
    linarith only [this, hns, h3, hsb]
  have hctb : |val Ct| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val Ct) Cb
    have h3 : αc * |Cb| ≤ 1 / 2 * 1 := mul_le_mul hc2 (by rw [hCa]; exact hCb1) (abs_nonneg _)
      (by norm_num)
    rw [hCa] at this h3; rw [hCa] at hdc
    linarith only [this, hdc, hCb1, h3]
  have hctlo : 1 / 2 ^ 33 ≤ |val Ct| := by
    have := abs_sub_abs_le_abs_sub Cb (val Ct); rw [abs_sub_comm, hCa] at this
    have h3 : αc * Cb ≤ 1 / 2 * Cb := mul_le_mul_of_nonneg_right hc2 hCb0.le
    rw [hCa] at hdc
    linarith only [this, hdc, h3, hcb]
  have e1le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → y ≤ max αs αc → x + y = αs + αc →
      (x + y) / (1 - y) ≤ (αs + αc) / (1 - max αs αc) := by
    intro x y hx hy hym hs
    rw [hs]
    exact div_le_div_of_nonneg_left (by linarith only [hαs0, hαc0]) hm1 (by linarith only [hym])
  cases odd
  · simp only [Bool.false_eq_true, ite_false]
    exact tcp_branch m hsf hcf hCb0.ne' hns hdc hαs0 (by linarith only [hc2]) hsnb hctlo
      (e1le hαs0 hαc0 (le_max_right _ _) rfl) htot
  · simp only [ite_true]
    exact tcp_branch m hcf hsf hSb0 hdc hns hαc0 (by linarith only [hs2]) hctb hsnlo
      (e1le hαc0 hαs0 (le_max_left _ _) (add_comm _ _)) htot

set_option maxHeartbeats 1000000 in
/-- **The tail against `tan` or `cot` of `πW/2`.** -/
theorem tcpTail_err (m : Mode) (ws : List Binary64) (cq : List ℚ)
    (hws : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ)) ws cq)
    (wc : List Binary64) (pc : List ℚ)
    (hwc : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ)) wc pc)
    (a : TcpAcc) (hp : |Real.pi / 2 - a.p| ≤ a.ep)
    (hpoly : ∀ S : ℝ, 0 ≤ S → S ≤ (tcpB : ℝ) ^ 2 →
      |scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor a.p a.N S| ≤ a.d0 + a.d1 * S)
    (hpolyc : ∀ S : ℝ, 0 ≤ S → S ≤ (tcpB : ℝ) ^ 2 →
      |scpHornR S (pc.map (fun c : ℚ => (c : ℝ))) - tcpTaylorC a.p a.Nc S| ≤ a.dc)
    (b : ℚ) (rest : List ℚ) (hrest : rest ≠ []) (hpcs : tcpPiecesOK cq pc a (b :: rest) = true)
    (hb : b = 0) (hlast : tcpB ^ 2 ≤ (b :: rest).getLast (by simp))
    {u : Binary64} (hu : Fin64 u) (hub : |val u| ≤ tcpB) {W : ℝ}
    (hW : |W| ≤ 65 / 128 + 1 / 2 ^ 56) (hWlo : 1 / 2 ^ 30 ≤ Real.pi / 2 * |W|)
    (hred : |val u - W| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * |W| + 1 / 2 ^ 88) (odd : Bool) :
    Fin64 (ExecFloat.Binary.div
        (if odd then scpEstM m (ExecFloat.Binary.mul u u m) wc
          else ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m)
        (if odd then ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m
          else scpEstM m (ExecFloat.Binary.mul u u m) wc) m) ∧
      |val (ExecFloat.Binary.div
          (if odd then scpEstM m (ExecFloat.Binary.mul u u m) wc
            else ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m)
          (if odd then ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m
            else scpEstM m (ExecFloat.Binary.mul u u m) wc) m) -
        (if odd then Real.cos (Real.pi / 2 * W) / Real.sin (Real.pi / 2 * W)
          else Real.sin (Real.pi / 2 * W) / Real.cos (Real.pi / 2 * W))| ≤
        (1 / 2 ^ 47 - 1 / 2 ^ 60) *
          |(if odd then Real.cos (Real.pi / 2 * W) / Real.sin (Real.pi / 2 * W)
            else Real.sin (Real.pi / 2 * W) / Real.cos (Real.pi / 2 * W))| + 2 * η := by
  have hσ := two_u
  have hB : (tcpB : ℝ) = 50782 / 100000 := by unfold tcpB; push_cast; ring
  -- the piece of S = u²
  set S := val u ^ 2 with hSd
  have hS0 : 0 ≤ S := sq_nonneg _
  have hSB : S ≤ (tcpB : ℝ) ^ 2 := by
    rw [hSd, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hub 2
  obtain ⟨s0, s1, hpc, h0, h1⟩ := tcpPieces_find cq pc a b rest hrest hpcs S
    (by rw [hb]; push_cast; exact hS0)
    (hSB.trans (by exact_mod_cast hlast))
  unfold tcpPieceOK at hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok, hokc⟩, hs00⟩, hlo0⟩, hloc0⟩, hhiE⟩, hhiEc⟩, hD0⟩, hd1⟩, hDc0⟩, hmax⟩,
    htot⟩ := hpc
  -- S̃ = rnd(u·u)
  have hu1 : |val u| ≤ 1 := hub.trans (by rw [hB]; norm_num)
  have huu : |val u * val u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu1 hu1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨hSf, hSe⟩ := mulM_err m hu hu (big64 (huu.trans (by norm_num)))
  have hSe' : |val (ExecFloat.Binary.mul u u m) - S| ≤ ((scpES s1 : ℚ) : ℝ) := by
    rw [hSd, sq, scpES]; push_cast
    rw [hσ] at hSe
    have huS : |val u * val u| = S := by rw [abs_mul_self, hSd, sq]
    have : (scpE : ℝ) * |val u * val u| ≤ scpE * s1 := by
      apply mul_le_mul_of_nonneg_left _ (by unfold scpE; positivity)
      rw [huS]; exact h1
    linarith only [this, hSe, two_eta]
  obtain ⟨hPf, hPlo, hPhi, hPe⟩ := scpEst_spec m h0 h1 hSf hSe' ws cq hws hok
  obtain ⟨hCf, hClo, hChi, hCe⟩ := scpEst_spec m h0 h1 hSf hSe' wc pc hwc hokc
  generalize scpEstChk s0 s1 cq = c at hPlo hPhi hPe hlo0 hhiE hd1 htot hok hmax
  generalize scpEstChk s0 s1 pc = cc at hClo hChi hCe hloc0 hhiEc htot hokc hmax
  set P := scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) with hP
  set Pc := scpHornR S (pc.map (fun c : ℚ => (c : ℝ))) with hPcd
  set Pt := scpEstM m (ExecFloat.Binary.mul u u m) ws
  set Ct := scpEstM m (ExecFloat.Binary.mul u u m) wc
  have hloR : (0 : ℝ) < c.1 := by exact_mod_cast hlo0
  have hlocR : (0 : ℝ) < cc.1 := by exact_mod_cast hloc0
  have hhiER : (c.2.1 : ℝ) + c.2.2.1 ≤ 2 ^ 60 := by exact_mod_cast hhiE
  have hP0 : 0 < P := hloR.trans_le hPlo
  have hPt : |val Pt| ≤ 2 ^ 60 := by
    have := abs_sub_abs_le_abs_sub (val Pt) P
    rw [abs_of_pos hP0] at this
    linarith only [this, hPe, hPhi, hhiER]
  -- sn = rnd(u·P̃)
  obtain ⟨hqf, hqe⟩ := mulM_err m hu hPf (big64 (by
    rw [abs_mul]
    calc |val u| * |val Pt| ≤ 1 * 2 ^ 60 :=
          mul_le_mul hu1 hPt (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 64 := by norm_num))
  set sn := ExecFloat.Binary.mul u Pt m with hsnd
  set Y := val u * P with hY
  have huY := div_lo hY hloR hPlo
  set E : ℝ := (c.2.2.1 : ℝ)
  set lo : ℝ := (c.1 : ℝ)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hPe
  have hk : |val sn - Y| ≤ (E / lo + (scpE : ℝ) * (1 + E / lo)) * |Y| + 2 * η := by
    rw [hσ] at hqe
    exact scp_k hY hqe hPe huY hE0 (by unfold scpE; positivity)
  -- the polynomials' errors
  have hpe := tcpPolyS_err (cq.map (fun c : ℚ => (c : ℝ))) a.N (p := (a.p : ℝ)) (ep := a.ep)
    (B := tcpB) (δ := a.d0 + a.d1 * S) hp hub (by rw [← hSd]; exact hpoly S hS0 hSB)
  rw [← hSd] at hpe
  have hrem : (|(a.p : ℝ)| ^ (2 * a.N + 3) * (tcpB : ℝ) ^ (2 * a.N + 2) /
      ((2 * a.N + 3).factorial : ℝ)) = ((a.remS : ℚ) : ℝ) := by
    unfold TcpAcc.remS; push_cast; ring
  rw [hrem] at hpe
  have hδ : (a.d0 : ℝ) + a.d1 * S ≤ a.d0 + max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) := by
    have : (a.d1 : ℝ) * S ≤ max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) := by
      rcases le_total 0 (a.d1 : ℝ) with h | h
      · exact (mul_le_mul_of_nonneg_left h1 h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h0 h).trans (le_max_left _ _)
    linarith only [this]
  set D : ℝ := (a.d0 : ℝ) + max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) + a.remS + a.ep with hD
  have hD0R : 0 ≤ D := by rw [hD]; exact_mod_cast hD0
  have hpe' : |Y - Real.sin (Real.pi / 2 * val u)| ≤ D / lo * |Y| := by
    have k1 : |val u| * ((a.d0 : ℝ) + a.d1 * S + a.remS + a.ep) ≤ |val u| * D :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith only [hδ]) (abs_nonneg _)
    have k2 : |val u| * D ≤ |Y| / lo * D := mul_le_mul_of_nonneg_right huY hD0R
    have k3 : |Y| / lo * D = D / lo * |Y| := by ring
    linarith only [hpe, k1, k2, k3]
  have hpc := tcpPolyC_err (pc.map (fun c : ℚ => (c : ℝ))) a.Nc (p := (a.p : ℝ)) (ep := a.ep)
    (B := tcpB) (δ := a.dc) hp hub (by rw [← hSd]; exact hpolyc S hS0 hSB)
  rw [← hSd] at hpc
  have hDcR : (a.dc : ℝ) + (|(a.p : ℝ)| * tcpB) ^ (2 * a.Nc + 2) / ((2 * a.Nc + 2).factorial : ℝ) +
      a.ep * tcpB = ((a.Dc : ℚ) : ℝ) := by
    unfold TcpAcc.Dc; push_cast; ring
  rw [hDcR] at hpc
  -- the parts
  have hsb := tcp_sin_lo hW
  have hsb' : 1 / 2 ^ 31 ≤ |Real.sin (Real.pi / 2 * W)| := by
    have : 893 / 1000 * (1 / 2 ^ 30) ≤ 893 / 1000 * (Real.pi / 2 * |W|) :=
      mul_le_mul_of_nonneg_left hWlo (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 31 ≤ 893 / 1000 * (1 / 2 ^ 30) := by norm_num
    linarith only [this, h2, hsb]
  have hds0 : 0 ≤ D / lo := div_nonneg hD0R hloR.le
  have hks0 : 0 ≤ E / lo + (scpE : ℝ) * (1 + E / lo) := by
    have := div_nonneg hE0 hloR.le; unfold scpE; positivity
  have hdsR : D / lo < 1 := by
    have : ((D / lo : ℝ)) = (((a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.remS + a.ep) / c.1 : ℚ) : ℝ) := by
      rw [hD]; push_cast; ring
    rw [this]; exact_mod_cast hd1
  have hcb := tcp_cos_lo hW
  have hEc0 : (0 : ℝ) ≤ (cc.2.2.1 : ℝ) := (abs_nonneg _).trans hCe
  obtain ⟨hns, hdc⟩ := tcp_parts hk hpe' (tcp_sin_red hW hWlo hred) hsb' hdsR hds0 hks0 rfl hCe hpc
    (tcp_cos_red hW hred) hcb hEc0 (by exact_mod_cast hDc0)
  -- the rational relative errors
  set αs : ℝ := ((tcpAlphaS ((a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.remS + a.ep) / c.1)
    (c.2.2.1 / c.1 + scpE * (1 + c.2.2.1 / c.1)) : ℚ) : ℝ) with hαs
  set αc : ℝ := ((tcpAlphaC cc.2.2.1 a.Dc : ℚ) : ℝ) with hαc
  have eαs : (7 / 2 ^ 53 + (D / lo + (E / lo + (scpE : ℝ) * (1 + E / lo))) / (1 - D / lo) *
      (1 + 7 / 2 ^ 53) + 1 / 2 ^ 160 : ℝ) = αs := by
    rw [hαs, tcpAlphaS, hD]; push_cast; ring
  have eαc : (1 / 2 ^ 50 + ((cc.2.2.1 : ℝ) + a.Dc) / (68 / 100) : ℝ) = αc := by
    rw [hαc, tcpAlphaC]; push_cast; ring
  rw [eαs] at hns
  rw [eαc] at hdc
  have hmaxR : max αs αc < 1 := by
    rw [hαs, hαc, ← Rat.cast_max]; exact_mod_cast hmax
  set Sb := Real.sin (Real.pi / 2 * W)
  set Cb := Real.cos (Real.pi / 2 * W)
  have hαc0 : 0 ≤ αc := by
    rw [← eαc]; have := div_nonneg (add_nonneg hEc0 (show (0 : ℝ) ≤ ((a.Dc : ℚ) : ℝ) by
      exact_mod_cast hDc0)) (by norm_num : (0 : ℝ) ≤ 68 / 100); positivity
  have hαs0 : 0 ≤ αs := by
    rw [← eαs]; have := div_nonneg (add_nonneg hds0 hks0) (by linarith only [hdsR] : (0 : ℝ) ≤ 1 - D / lo)
    positivity
  have htot' : (((tcpTot (tcpAlphaS ((a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.remS + a.ep) / c.1)
      (c.2.2.1 / c.1 + scpE * (1 + c.2.2.1 / c.1))) (tcpAlphaC cc.2.2.1 a.Dc)) : ℚ) : ℝ) ≤
      1 / 2 ^ 47 - 1 / 2 ^ 60 := by
    have := (Rat.cast_le (K := ℝ)).2 htot; push_cast at this ⊢; exact this
  have eT : (((tcpTot (tcpAlphaS ((a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.remS + a.ep) / c.1)
      (c.2.2.1 / c.1 + scpE * (1 + c.2.2.1 / c.1))) (tcpAlphaC cc.2.2.1 a.Dc)) : ℚ) : ℝ) =
      (αs + αc) / (1 - max αs αc) + (scpE : ℝ) * (1 + (αs + αc) / (1 - max αs αc)) := by
    rw [tcpTot, hαs, hαc]; push_cast; ring
  rw [eT] at htot'
  exact tcp_final m hqf hCf hns hdc hsb' (Real.abs_sin_le_one _) hcb (Real.cos_le_one _) hαs0 hαc0
    hmaxR htot' odd

end Mathri.Tan
