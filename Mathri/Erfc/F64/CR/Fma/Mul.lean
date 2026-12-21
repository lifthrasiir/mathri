/-
The product `(S + L)·(1 + t1 + wl)` of the fast path of the binary64 `erfc_cr` with FMA, in every
rounding mode (the FMA variant of `Mathri.Erfc.cfMul_spec`, with its statement):

    p = S·t1,  pe = fma(S, t1, -p)                    p + pe = S·t1 exactly (`twoProd400`)
    H = S + p,  e = (S - H) + p
    d = S·wl,  f = L·(t1 + wl)
    Lo = d + ((e + L) + (pe + f))

in place of the splits of `S` and `t1` and the three products `S1·t1h`, `S1·(t1 - t1h)`,
`(S - S1)·t1`.
-/
module

public import Mathri.Erfc.F64.CR.FastComb
public import Mathri.Erf.F64.Fma.TwoProd
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (twoProd400)

set_option exponentiation.threshold 2000

/-- `(S + L)·(1 + t1 + wl)` as `H + Lo`, with FMA. -/
noncomputable def cfMulF (m : Mode) (S L t1 wl : Binary64) : Binary64 × Binary64 :=
  let p := mul64M m S t1
  let H := add64M m S p
  let e := add64M m (sub64M m S H) p
  let d := mul64M m S wl
  let f := mul64M m L (add64M m t1 wl)
  (H, add64M m d (add64M m (add64M m e L) (add64M m (fma64M m S t1 (-p)) f)))

/-- The product on reals. -/
private theorem mul_realF {S L t1 wl p pe H e d tw f g h k Lo : ℝ}
    (hS0 : 1 / 2 ^ 11 ≤ S) (hL : |L| ≤ S / 2 ^ 22) (ht1 : |t1| ≤ 272 / 100000)
    (hwl : |wl| ≤ 50 / 2 ^ 20) (hp : Rd p (S * t1)) (hpe : pe = S * t1 - p)
    (hH : Rd H (S + p)) (he : Rd e (S - H + p))
    (hd : Rd d (S * wl)) (htw : Rd tw (t1 + wl)) (hf : Rd f (L * tw)) (hg : Rd g (e + L))
    (hh : Rd h (pe + f)) (hk : Rd k (g + h)) (hLo : Rd Lo (d + k)) :
    |H + Lo - (S + L) * (1 + t1 + wl)| ≤ S / 2 ^ 65 ∧ |Lo| ≤ S / 2 ^ 14 ∧
      S * (1 - 3 / 1000) ≤ H ∧ H ≤ S * (1 + 3 / 1000) := by
  have S0 : 0 ≤ S := by linarith only [hS0]
  have tiny : (1 : ℝ) / 2 ^ 199 ≤ S / 2 ^ 180 := by linarith only [hS0]
  have t0 := abs_nonneg t1
  -- `p = S·t1`
  have hSt : |S * t1| ≤ S * (272 / 100000) := by
    rw [abs_mul, abs_of_nonneg S0]; exact mul_le_mul_of_nonneg_left ht1 S0
  have ep := rd_le hp hSt
  have hP : |p| ≤ S * (2721 / 1000000) := by
    have := abs_sub_abs_le_abs_sub p (S * t1); linarith only [this, ep, hSt, tiny, S0]
  have hpe' : |pe| ≤ S / 2 ^ 60 := by
    rw [hpe, abs_sub_comm]; linarith only [ep, tiny, S0]
  have hSP : |S + p| ≤ S * (1 + 2721 / 1000000) := by
    have := abs_add_le S p; rw [abs_of_nonneg S0] at this; linarith only [this, hP]
  have eH := rd_le hH hSP
  have hSHP : |S - H + p| ≤ S / 2 ^ 51 := by
    have : S - H + p = -(H - (S + p)) := by ring
    rw [this, abs_neg]; linarith only [eH, tiny, S0]
  have ee := rd_le he hSHP
  have be : |e| ≤ S / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub e (S - H + p); linarith only [this, ee, hSHP, tiny, S0]
  -- `d`
  have hSw : |S * wl| ≤ S * (50 / 2 ^ 20) := by
    rw [abs_mul, abs_of_nonneg S0]; exact mul_le_mul_of_nonneg_left hwl S0
  have ed := rd_le hd hSw
  have bd : |d| ≤ S * (50 / 2 ^ 20) + S / 2 ^ 65 := by
    have := abs_sub_abs_le_abs_sub d (S * wl); linarith only [this, ed, hSw, tiny, S0]
  -- `f`
  have htw0 : |t1 + wl| ≤ 28 / 10000 := by
    have := abs_add_le t1 wl; linarith only [this, ht1, hwl]
  have etw := rd_le htw htw0
  have btw : |tw| ≤ 29 / 10000 := by
    have := abs_sub_abs_le_abs_sub tw (t1 + wl); linarith only [this, etw, htw0]
  have hLt : |L * tw| ≤ S / 2 ^ 30 := by
    rw [abs_mul]
    have := mul_le_mul hL btw (abs_nonneg _) (by positivity); linarith only [this, S0]
  have ef := rd_le hf hLt
  have bf : |f| ≤ S / 2 ^ 29 := by
    have := abs_sub_abs_le_abs_sub f (L * tw); linarith only [this, ef, hLt, tiny, S0]
  -- `g`, `h`, `k`
  have heL : |e + L| ≤ S / 2 ^ 21 := by
    have := abs_add_le e L; linarith only [this, be, hL, S0]
  have eg := rd_le hg heL
  have bg : |g| ≤ S / 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub g (e + L); linarith only [this, eg, heL, tiny, S0]
  have hcf : |pe + f| ≤ S / 2 ^ 28 := by
    have := abs_add_le pe f; linarith only [this, hpe', bf, S0]
  have eh := rd_le hh hcf
  have bh : |h| ≤ S / 2 ^ 27 := by
    have := abs_sub_abs_le_abs_sub h (pe + f); linarith only [this, eh, hcf, tiny, S0]
  have hgh : |g + h| ≤ S / 2 ^ 19 := by
    have := abs_add_le g h; linarith only [this, bg, bh, S0]
  have ek := rd_le hk hgh
  have bk : |k| ≤ S / 2 ^ 18 := by
    have := abs_sub_abs_le_abs_sub k (g + h); linarith only [this, ek, hgh, tiny, S0]
  have hdk : |d + k| ≤ S * (50 / 2 ^ 20) + S / 2 ^ 65 + S / 2 ^ 18 := by
    have := abs_add_le d k; linarith only [this, bd, bk]
  have eLo := rd_le hLo hdk
  have hLtw : |L * (tw - (t1 + wl))| ≤ S / 2 ^ 22 * (1 / 2 ^ 52 * (28 / 10000) + 1 / 2 ^ 199) := by
    rw [abs_mul]; exact mul_le_mul hL etw (abs_nonneg _) (by positivity)
  have key : H + Lo - (S + L) * (1 + t1 + wl) =
      (e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) + (g - (e + L)) +
        (h - (pe + f)) + (f - L * tw) + L * (tw - (t1 + wl)) := by
    have : pe = S * t1 - p := hpe
    subst this; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key]
    have a1 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (pe + f)) + (f - L * tw)) (L * (tw - (t1 + wl)))
    have a2 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L)) + (h - (pe + f))) (f - L * tw)
    have a3 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)) +
      (g - (e + L))) (h - (pe + f))
    have a4 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl) + (k - (g + h)))
      (g - (e + L))
    have a5 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k)) + (d - S * wl)) (k - (g + h))
    have a6 := abs_add_le ((e - (S - H + p)) + (Lo - (d + k))) (d - S * wl)
    have a7 := abs_add_le (e - (S - H + p)) (Lo - (d + k))
    linarith only [a1, a2, a3, a4, a5, a6, a7, ee, eLo, ed, ek, eg, eh, ef, hLtw, tiny, S0]
  · have := abs_sub_abs_le_abs_sub Lo (d + k); linarith only [this, eLo, hdk, tiny, S0]
  · linarith only [(abs_le.1 eH).1, (abs_le.1 hP).1, tiny, S0]
  · linarith only [(abs_le.1 eH).2, (abs_le.1 hP).2, tiny, S0]

/-- **The product with FMA**: the statement of `Mathri.Erfc.cfMul_spec`. -/
theorem cfMulF_spec (m : Mode) {S L t1 wl : Binary64} (fS : Fin64 S) (fL : Fin64 L) (ft1 : Fin64 t1)
    (fwl : Fin64 wl) (hS0 : 1 / 2 ^ 11 ≤ val S) (hS2 : val S ≤ 2) (hL : |val L| ≤ val S / 2 ^ 22)
    (ht1 : |val t1| ≤ 272 / 100000) (ht0 : val t1 = 0 ∨ 2 ^ (-400 : ℤ) ≤ |val t1|)
    (hwl : |val wl| ≤ 50 / 2 ^ 20) :
    Fin64 (cfMulF m S L t1 wl).1 ∧ Fin64 (cfMulF m S L t1 wl).2 ∧
      |val (cfMulF m S L t1 wl).1 + val (cfMulF m S L t1 wl).2 -
        (val S + val L) * (1 + val t1 + val wl)| ≤ val S / 2 ^ 65 ∧
      |val (cfMulF m S L t1 wl).2| ≤ val S / 2 ^ 14 ∧
      val S * (1 - 3 / 1000) ≤ val (cfMulF m S L t1 wl).1 ∧
      val (cfMulF m S L t1 wl).1 ≤ val S * (1 + 3 / 1000) := by
  have S0 : 0 ≤ val S := by linarith only [hS0]
  have b1023 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hSb : |val S| ≤ 2 := by rw [abs_of_nonneg S0]; exact hS2
  have ht1b : |val t1| ≤ 1 := by linarith only [ht1]
  unfold cfMulF
  dsimp only [add64M, sub64M, mul64M, fma64M]
  -- `p`, `pe`
  obtain ⟨-, fpe, vpe⟩ := twoProd400 m fS ft1 (by
    rw [abs_mul]; have := mul_le_mul hSb ht1b (abs_nonneg _) (by norm_num)
    exact (by linarith only [this] : |val S| * |val t1| ≤ 2).trans (by norm_num))
    (by
      rcases ht0 with h | h
      · exact Or.inl (by rw [h, mul_zero])
      · exact Or.inr ⟨by rw [abs_of_nonneg S0]; exact hS0.trans' (by norm_num),
          by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact h⟩)
  obtain ⟨fp, ep, bp⟩ := rm_mul (m := m) fS ft1 hSb ht1b (by norm_num)
  generalize hpd : ExecFloat.Binary.mul S t1 m = p at *
  generalize hped : ExecFloat.Binary.fma S t1 (-p) m = pe at *
  have hpS : |val p| ≤ |val S| := by
    have h1 : |val S * val t1| ≤ val S * (272 / 100000) := by
      rw [abs_mul, abs_of_nonneg S0]; exact mul_le_mul_of_nonneg_left ht1 S0
    have hη := η_le
    rw [u_eq] at ep
    have := abs_sub_abs_le_abs_sub (val p) (val S * val t1)
    rw [abs_of_nonneg S0]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
    have tiny : (1 : ℝ) / 2 ^ 199 ≤ val S / 2 ^ 180 := by linarith only [hS0]
    nlinarith only [this, ep, h1, h2, hη, tiny, S0]
  have hpb : |val p| ≤ 2 := hpS.trans hSb
  -- `H = S + p` and `D = S - H`, exactly
  obtain ⟨fH, eH, bH⟩ := rm_add (m := m) fS fp hSb hpb (by norm_num)
  have gSH : OnGrid (val S - val (ExecFloat.Binary.add S p m)) := by
    obtain ⟨-, vH⟩ := addM_spec m fS fp (by
      have := abs_add_le (val S) (val p); linarith only [this, hSb, hpb, b1023])
    rw [vH]
    refine f2s_first_onGrid m (onGrid_val fS) (onGrid_val fp) hpS ?_
    rw [abs_of_nonneg S0]; exact le_trans (by norm_num) hS0
  generalize hHd : ExecFloat.Binary.add S p m = H at *
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fS fH (by
    have := abs_sub (val S) (val H); linarith only [this, hSb, bH, b1023]) gSH
  generalize hDd : ExecFloat.Binary.sub S H m = D at *
  have hDb : |val D| ≤ 2 + (2 * (2 + 2) + 1) := by
    rw [vD]; have := abs_sub (val S) (val H); linarith only [this, hSb, bH]
  obtain ⟨fe, ee, be⟩ := rm_add (m := m) fD fp hDb hpb (by norm_num)
  generalize hed : ExecFloat.Binary.add D p m = e at *
  -- `d`, `f`
  have hwlb : |val wl| ≤ 1 := by linarith only [hwl]
  obtain ⟨fd, ed, bd⟩ := rm_mul (m := m) fS fwl hSb hwlb (by norm_num)
  generalize hdd : ExecFloat.Binary.mul S wl m = d at *
  obtain ⟨ftw, etw, btw⟩ := rm_add (m := m) ft1 fwl ht1b hwlb (by norm_num)
  generalize htwd : ExecFloat.Binary.add t1 wl m = tw at *
  have hLb : |val L| ≤ 1 := by linarith only [hL, hS2]
  obtain ⟨ff, ef, bf⟩ := rm_mul (m := m) fL ftw hLb btw (by norm_num)
  generalize hfd : ExecFloat.Binary.mul L tw m = f at *
  -- the sums
  obtain ⟨fg, eg, bg⟩ := rm_add (m := m) fe fL be hLb (by norm_num)
  generalize hgd : ExecFloat.Binary.add e L m = g at *
  have hpeb : |val pe| ≤ 4 := by
    rw [vpe]; have := abs_sub (val S * val t1) (val p)
    have h1 : |val S * val t1| ≤ 1 := by
      rw [abs_mul]; have := mul_le_mul hSb ht1 (abs_nonneg _) (by norm_num)
      linarith only [this]
    linarith only [this, h1, hpb]
  obtain ⟨fh, eh, bh⟩ := rm_add (m := m) fpe ff hpeb bf (by norm_num)
  generalize hhd : ExecFloat.Binary.add pe f m = h at *
  obtain ⟨fk, ek, bk⟩ := rm_add (m := m) fg fh bg bh (by norm_num)
  generalize hkd : ExecFloat.Binary.add g h m = k at *
  obtain ⟨fLo, eLo, -⟩ := rm_add (m := m) fd fk bd bk (by norm_num)
  generalize hLod : ExecFloat.Binary.add d k m = Lo at *
  rw [vD] at ee
  obtain ⟨r1, r2, r3, r4⟩ := mul_realF (S :=
      val S) hS0 hL ht1 hwl (rd_of ep) vpe (rd_of eH) (rd_of
    ee)
    (rd_of ed) (rd_of etw) (rd_of ef) (rd_of eg) (rd_of eh) (rd_of ek) (rd_of eLo)
  exact ⟨fH, fLo, r1, r2, r3, r4⟩

end Mathri.Erfc
