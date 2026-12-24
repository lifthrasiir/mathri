/-
**The pieces of `ddExp2N`'s error** (`Mathri.Exp2.ddExp2N_err`): FMA-free twins of `dd_step` and of
`Mathri.Exp2.F64.Dd.Parts`' `tail_err`, `head_err`, `scale_err`, `table_err` and `prod_err`, with
the same conclusions.
-/
module

public import Mathri.Exp2.F64.Dd.NoFma
public import Mathri.Exp2.F64.Table
import Mathri.F64.TwoProd
import Mathri.Exp2.F64.Dd.Coef
import Mathri.Exp2.F64.Dd.Parts
import Mathri.Exp2.F64.Err
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2.DdExp


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.fma ExecFloat.Binary.ofNatBits dkP ddStepN tabF

/-! ## A double-double step -/

/-- **`ddStepN`**: `sh + sl` is within `2^-101` of `ch + cl + z·(h + l)`. -/
theorem dd_stepN {ch cl z h l : Binary64} (fch : Fin64 ch) (fcl : Fin64 cl) (fz : Fin64 z)
    (fh : Fin64 h) (fl : Fin64 l) (c1 : 1 / 5 ≤ val ch) (c2 : val ch ≤ 1)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hz : |val z| ≤ 1 / 2 ^ 12) (hh : |val h| ≤ 1 / 4)
    (hl : |val l| ≤ 1 / 2 ^ 50) :
    Fin64 (ddStepN ch cl z h l).1 ∧ Fin64 (ddStepN ch cl z h l).2 ∧
      |val (ddStepN ch cl z h l).1 + val (ddStepN ch cl z h l).2 -
        (val ch + val cl + val z * (val h + val l))| ≤ 1 / 2 ^ 101 ∧
      |val (ddStepN ch cl z h l).1 - val ch| ≤ 1 / 2 ^ 13 ∧
      |val (ddStepN ch cl z h l).2| ≤ 1 / 2 ^ 50 := by
  unfold ddStepN
  simp only
  have hzh : |val z * val h| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hz hh (abs_nonneg _) (by norm_num)) (by norm_num)
  have hzl : |val z * val l| ≤ 1 / 2 ^ 62 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hz hl (abs_nonneg _) (by norm_num)) (by norm_num)
  have fph : Fin64 (z * h) := mul_fin fz fh (fin8 (hzh.trans (by norm_num)))
  have vph := mul_val fph
  have eph := rn_bound _ hzh
  rw [← vph] at eph
  have aph : |val (z * h)| ≤ 1 / 2 ^ 13 := by
    have := abs_le_of_sub eph; linarith only [this, hzh]
  set ph := z * h with hph
  have fnph : Fin64 (-ph) := neg_fin fph
  have hz8 : |val z| ≤ 8 := hz.trans (by norm_num)
  have hh8 : |val h| ≤ 8 := hh.trans (by norm_num)
  obtain ⟨-, fpl, epl⟩ := dkP_near fz fh (hz.trans (by norm_num))
    (hh.trans (by norm_num)) (hzh.trans (by norm_num))
  rw [← hph] at fpl epl
  have e0 : |val z * val h - val ph| ≤ 1 / 2 ^ 66 := by
    rw [abs_sub_comm]; exact eph.trans (by norm_num)
  have apl : |val (dkP z h ph)| ≤ 1 / 2 ^ 65 := by
    have := abs_le_of_sub epl
    have n : (1 / 2 ^ 66 + 1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 65 := by norm_num
    linarith only [this, e0, n]
  set pl := dkP z h ph with hpl
  obtain ⟨fm, em, am⟩ := Mathri.Exp2.DdExp.mul_b fz fl hzl (by norm_num)
  have am' : |val (z * l)| ≤ 1 / 2 ^ 62 + 1 / 2 ^ 100 := am.trans (by norm_num)
  have s0 : |val (z * l) + val pl| ≤ 1 / 2 ^ 61 :=
    (abs_add_le _ _).trans (by
      have n : (1 / 2 ^ 62 + 1 / 2 ^ 100 + 1 / 2 ^ 65 : ℝ) ≤ 1 / 2 ^ 61 := by norm_num
      linarith only [am', apl, n])
  obtain ⟨fpl2, em2, am2⟩ := Mathri.Exp2.DdExp.add_b fm fpl s0 (by norm_num)
  have apl2 : |val (z * l + pl)| ≤ 1 / 2 ^ 60 := am2.trans (by norm_num)
  have epl2 : |val (z * l + pl) - (val z * val l + val pl)| ≤ 1 / 2 ^ 112 := by
    have e : val (z * l + pl) - (val z * val l + val pl) =
        (val (z * l + pl) - (val (z * l) + val pl)) + (val (z * l) - val z * val l) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add em2 em).trans ?_)
    norm_num
  set pl2 := z * l + pl with hpl2
  have s1 : |val ch + val ph| ≤ 2 := by
    have h1 : |val ch| ≤ 1 := abs_le.2 ⟨by linarith only [c1], c2⟩
    exact (abs_add_le _ _).trans (by linarith only [h1, aph])
  have fsh : Fin64 (ch + ph) := add_fin fch fph (fin8 (s1.trans (by norm_num)))
  have vsh := add_val fsh
  have esh := rn_bound _ s1
  rw [← vsh] at esh
  set sh := ch + ph with hsh
  have bsh : |val sh - val ch| ≤ 1 / 2 ^ 13 + 1 / 2 ^ 50 := by
    have e : val sh - val ch = (val sh - (val ch + val ph)) + val ph := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [esh, aph]
  obtain ⟨b1, b2⟩ := abs_le.1 bsh
  have fd : Fin64 (ch - sh) := sub_fin fch fsh (fin8 (by
    rw [abs_sub_comm]; exact bsh.trans (by norm_num)))
  have vd : val (ch - sh) = val ch - val sh := by
    rw [sub_val fd]
    exact sterbenz (onGrid_val fch) (onGrid_val fsh) (by linarith only [b1, c1])
      (by linarith only [b2, c1])
  have s2 : |val (ch - sh) + val ph| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [vd]
    have e : val ch - val sh + val ph = -(val sh - (val ch + val ph)) := by ring
    rw [e, abs_neg]; exact esh.trans (by norm_num)
  have fe : Fin64 (ch - sh + ph) := add_fin fd fph (fin8 (s2.trans (by norm_num)))
  have ve := add_val fe
  have ee := rn_bound _ s2
  rw [← ve] at ee
  have ae : |val (ch - sh + ph)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    have := abs_le_of_sub ee; linarith only [this, s2]
  have s3 : |val cl + val pl2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 :=
    (abs_add_le _ _).trans (by linarith only [hcl, apl2])
  have ff : Fin64 (cl + pl2) := add_fin fcl fpl2 (fin8 (s3.trans (by norm_num)))
  have vf := add_val ff
  have ef := rn_bound _ s3
  rw [← vf] at ef
  have af : |val (cl + pl2)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 := by
    have := abs_le_of_sub ef; linarith only [this, s3]
  have s4 : |val (ch - sh + ph) + val (cl + pl2)| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 58 :=
    (abs_add_le _ _).trans (by linarith only [ae, af])
  have fsl : Fin64 (ch - sh + ph + (cl + pl2)) := add_fin fe ff (fin8 (s4.trans (by norm_num)))
  have vsl := add_val fsl
  have esl := rn_bound _ s4
  rw [← vsl] at esl
  have asl : |val (ch - sh + ph + (cl + pl2))| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub esl; linarith only [this, s4]
  refine ⟨fsh, fsl, ?_, ?_, asl⟩
  · have e : val sh + val (ch - sh + ph + (cl + pl2)) -
        (val ch + val cl + val z * (val h + val l)) =
        (val (ch - sh + ph + (cl + pl2)) - (val (ch - sh + ph) + val (cl + pl2))) +
        (val (ch - sh + ph) - (val (ch - sh) + val ph)) +
        (val (cl + pl2) - (val cl + val pl2)) + (val pl2 - (val z * val l + val pl)) +
        (val pl - (val z * val h - val ph)) := by rw [vd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) le_rfl).trans ?_)
    linarith only [esl, ee, ef, epl2, epl]
  · have e : val sh - val ch = (val sh - (val ch + val ph)) + val ph := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have aph' : |val ph| ≤ 1 / 2 ^ 14 + 1 / 2 ^ 50 := by
      have := abs_le_of_sub eph; linarith only [this, hzh]
    linarith only [esh, aph']

/-! ## The tail of the series -/

/-- `t = e3 + rh·(e4 + rh·(e5 + rh·e6))` in products and sums, against its exact value. -/
theorem tail_errN {rh e3 e4 e5 e6 : Binary64} (fr : Fin64 rh) (f3 : Fin64 e3)
    (f4 : Fin64 e4) (f5 : Fin64 e5) (f6 : Fin64 e6) (hr : |val rh| ≤ 1 / 8000)
    (b3 : 555 / 10000 ≤ val e3 ∧ val e3 ≤ 5551 / 100000)
    (b4 : |val e4| ≤ 963 / 100000) (b5 : |val e5| ≤ 134 / 100000)
    (b6 : |val e6| ≤ 16 / 100000) :
    let t := ((e6 * rh + e5) * rh + e4) * rh + e3
    Fin64 t ∧ |val t| ≤ 1 / 4 ∧
      |val t - (val e3 + val rh * (val e4 + val rh * (val e5 + val rh * val e6)))| ≤
        1 / 2 ^ 58 + 1 / 2 ^ 65 := by
  intro t
  have z0 : |val e6 * val rh| ≤ 1 / 2 ^ 25 := (abs_le_mul b6 hr).trans (by norm_num)
  obtain ⟨fm1, em1, am1⟩ := mul_b f6 fr z0 (by norm_num)
  have z1 : |val (e6 * rh) + val e5| ≤ 14 / 10000 := by
    refine (abs_le_add am1 b5).trans ?_
    norm_num
  obtain ⟨fv, ev0, av⟩ := add_b fm1 f5 z1 (by norm_num)
  have ev : |val (e6 * rh + e5) - (val e6 * val rh + val e5)| ≤ 1 / 2 ^ 62 := by
    have e : val (e6 * rh + e5) - (val e6 * val rh + val e5) =
        (val (e6 * rh + e5) - (val (e6 * rh) + val e5)) +
          (val (e6 * rh) - val e6 * val rh) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ev0 em1).trans ?_)
    norm_num
  set v := e6 * rh + e5 with hv
  have av' : |val v| ≤ 15 / 10000 := av.trans (by norm_num)
  have y0 : |val v * val rh| ≤ 1 / 2 ^ 22 := (abs_le_mul av' hr).trans (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := mul_b fv fr y0 (by norm_num)
  have z2 : |val (v * rh) + val e4| ≤ 97 / 10000 := by
    refine (abs_le_add am2 b4).trans ?_
    norm_num
  obtain ⟨fw, ew0, aw⟩ := add_b fm2 f4 z2 (by norm_num)
  have ew : |val (v * rh + e4) - (val v * val rh + val e4)| ≤ 1 / 2 ^ 59 := by
    have e : val (v * rh + e4) - (val v * val rh + val e4) =
        (val (v * rh + e4) - (val (v * rh) + val e4)) + (val (v * rh) - val v * val rh) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ew0 em2).trans ?_)
    norm_num
  set w := v * rh + e4 with hw
  have aw' : |val w| ≤ 98 / 10000 := aw.trans (by norm_num)
  have pr : |val w * val rh| ≤ 2 / 1000000 :=
    (abs_le_mul aw' hr).trans (by norm_num)
  obtain ⟨p1, p2⟩ := abs_le.1 pr
  obtain ⟨c1, c2⟩ := b3
  have y3 : |val w * val rh| ≤ 1 / 2 ^ 18 := pr.trans (by norm_num)
  obtain ⟨fm3, em3, -⟩ := mul_b fw fr y3 (by norm_num)
  have em3' : |val (w * rh) - val w * val rh| ≤ 1 / 2 ^ 70 := em3.trans (by norm_num)
  set m := w * rh with hm
  obtain ⟨u1, u2⟩ := abs_le.1 em3'
  set z := val m + val e3 with hz
  have n70 : (1 / 2 ^ 70 : ℝ) ≤ 1 / 100000 := by norm_num
  have zlo : 553 / 10000 ≤ z := by linarith only [p1, c1, u1, n70, hz]
  have zhi : z ≤ 557 / 10000 := by linarith only [p2, c2, u2, n70, hz]
  have za : |z| = z := abs_of_nonneg (by linarith only [zlo])
  obtain ⟨ft, -, -⟩ := add_b (B := 1) fm3 f3 (by rw [← hz, za]; linarith only [zhi])
    (by norm_num)
  have ht : val (m + e3) = Model.roundAt fmt z := add_val ft
  have h5 : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
  have h4 : (2 : ℝ) ^ (-5 + 1 : ℤ) = 1 / 16 := by norm_num
  have h58 : (2 : ℝ) ^ (-5 - 53 : ℤ) = 1 / 2 ^ 58 := by norm_num
  have et := (round_near z (-5) (by norm_num) (by rw [h5, za]; linarith only [zlo])
    (by rw [h4, za]; linarith only [zhi])).1
  rw [← ht, h58] at et
  set t' := m + e3 with ht'
  refine ⟨ft, ?_, ?_⟩
  · have := abs_le_of_sub et
    rw [za] at this
    have n58 : (1 / 2 ^ 58 : ℝ) ≤ 1 / 10 := by norm_num
    linarith only [this, zhi, n58]
  · have e : val t' - (val e3 + val rh * (val e4 + val rh * (val e5 + val rh * val e6))) =
        (val t' - z) + (val m - val w * val rh) +
          val rh * ((val w - (val v * val rh + val e4)) +
          val rh * (val v - (val e6 * val rh + val e5))) := by rw [hz]; ring
    rw [e]
    refine (abs_le_add (abs_le_add et em3') (abs_le_mul hr (abs_le_add ew
      (abs_le_mul hr ev)))).trans ?_
    norm_num

/-! ## `1 + rh·(h, l)` and times `2^rl` -/

/-- The head: `ph`, `pl2`, `oh`, `ol` of `ddExp2N`. -/
theorem head_errN {rh s t : Binary64} (fr : Fin64 rh) (fs : Fin64 s) (ft : Fin64 t)
    (hr : |val rh| ≤ 1 / 8000) (ht : |val t| ≤ 1 / 2 ^ 50)
    (hrs : |val rh * val s| ≤ 1 / 11100) (hs : |val s| ≤ 2 ^ (64 : ℤ)) :
    let ph := rh * s
    let pl := dkP rh s ph
    let pl2 := rh * t + pl
    let oh := d64 wOne64 + ph
    let oe := (d64 wOne64 - oh) + ph
    let ol := oe + pl2
    Fin64 oh ∧ Fin64 ol ∧ |val oh - 1| ≤ 1 / 11000 ∧ |val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 ∧
      |val oh + val ol - (1 + val rh * (val s + val t))| ≤ 1 / 2 ^ 104 + 1 / 2 ^ 105 +
        1 / 2 ^ 110 := by
  intro ph pl pl2 oh oe ol
  obtain ⟨fph, eph, aph⟩ := mul_b fr fs hrs (by norm_num)
  have aph' : |val ph| ≤ 1 / 11050 := aph.trans (by norm_num)
  have ar8 : |val rh| ≤ 2 ^ (64 : ℤ) := hr.trans (by norm_num)
  have as8 : |val t| ≤ 2 ^ (64 : ℤ) := ht.trans (by norm_num)
  have as' : |val s| ≤ 2 ^ (64 : ℤ) := hs
  obtain ⟨-, fpl, epl⟩ := dkP_near fr fs ar8 as' (hrs.trans (by norm_num))
  rw [show rh * s = ph from rfl] at fpl epl
  have apl' : |val pl| ≤ 1 / 2 ^ 65 := by
    have e0 : |val rh * val s - val ph| ≤ 1 / 2 ^ 66 := by
      rw [abs_sub_comm]; exact eph.trans (by norm_num)
    have := abs_le_of_sub epl
    have n : (1 / 2 ^ 66 + 1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 65 := by norm_num
    linarith only [this, e0, n]
  have prt : |val rh * val t| ≤ 1 / 2 ^ 62 := (abs_le_mul hr ht).trans (by norm_num)
  obtain ⟨fm, em, am⟩ := mul_b fr ft (abs_le_mul hr ht) (by norm_num)
  have am' : |val (rh * t)| ≤ 1 / 8000 * (1 / 2 ^ 50) + 1 / 2 ^ 110 := am.trans (by norm_num)
  have s0 : |val (rh * t) + val pl| ≤ 1 / 2 ^ 62 := by
    refine (abs_le_add am' apl').trans ?_
    norm_num
  obtain ⟨fpl2, em2, am2⟩ := add_b fm fpl s0 (by norm_num)
  have apl2' : |val pl2| ≤ 1 / 2 ^ 61 := am2.trans (by norm_num)
  have epl2' : |val pl2 - (val rh * val t + val pl)| ≤ 1 / 2 ^ 114 := by
    have e : val pl2 - (val rh * val t + val pl) =
        (val pl2 - (val (rh * t) + val pl)) + (val (rh * t) - val rh * val t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add em2 em).trans ?_)
    norm_num
  obtain ⟨f1, v1⟩ := d64One
  have s1 : |val (d64 wOne64) + val ph| ≤ 2 := by
    rw [v1]
    refine (abs_le_add (le_of_eq abs_one) aph').trans ?_
    norm_num
  obtain ⟨foh, eoh, -⟩ := add_b f1 fph s1 (by norm_num)
  rw [v1] at eoh
  have eoh' : |val oh - (1 + val ph)| ≤ 1 / 2 ^ 51 := eoh.trans (by norm_num)
  have boh : |val oh - 1| ≤ 1 / 11000 := by
    have e : val oh - 1 = (val oh - (1 + val ph)) + val ph := by ring
    rw [e]; refine (abs_le_add eoh' aph').trans ?_; norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 boh
  have s2 : |val (d64 wOne64) - val oh| ≤ 1 / 11000 := by rw [v1, abs_sub_comm]; exact boh
  obtain ⟨fd, -, -⟩ := sub_b f1 foh s2 (by norm_num)
  have vd : val (d64 wOne64 - oh) = 1 - val oh := by
    rw [sub_val fd, v1]
    exact sterbenz (by simpa using onGrid_int 1 (by norm_num)) (onGrid_val foh)
      (by linarith only [b1]) (by linarith only [b2])
  have s3 : |val (d64 wOne64 - oh) + val ph| ≤ 1 / 2 ^ 52 := by
    have e : (1 - val oh) + val ph = -(val oh - (1 + val ph)) := by ring
    rw [vd, e, abs_neg]
    have s1' : |1 + val ph| ≤ 10001 / 10000 := by
      refine (abs_le_add (le_of_eq abs_one) aph').trans ?_
      norm_num
    have := (rn_of (add_val foh) (z := val (d64 wOne64) + val ph) (B := 10001 / 10000)
      (by rw [v1]; exact s1')).1
    rw [v1] at this
    exact this.trans (by norm_num)
  obtain ⟨foe, eoe, aoe⟩ := add_b fd fph s3 (by norm_num)
  have eoe' : |val oe - (val (d64 wOne64 - oh) + val ph)| ≤ 1 / 2 ^ 105 + 1 / 2 ^ 200 :=
    eoe.trans (by norm_num)
  have aoe' : |val oe| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := aoe.trans (by norm_num)
  have s4 : |val oe + val pl2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 :=
    (abs_le_add aoe' apl2').trans (by norm_num)
  obtain ⟨fol, eol, aol⟩ := add_b foe fpl2 s4 (by norm_num)
  have eol' : |val ol - (val oe + val pl2)| ≤ 1 / 2 ^ 105 + 1 / 2 ^ 112 :=
    eol.trans (by norm_num)
  refine ⟨foh, fol, boh, aol.trans (by norm_num), ?_⟩
  have e : val oh + val ol - (1 + val rh * (val s + val t)) =
      (val ol - (val oe + val pl2)) + (val oe - (val (d64 wOne64 - oh) + val ph)) +
      (val pl2 - (val rh * val t + val pl)) + (val pl - (val rh * val s - val ph)) := by
    rw [vd]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have epl' : |val pl - (val rh * val s - val ph)| ≤ 1 / 2 ^ 118 := epl.trans (by norm_num)
  refine (add_le_add (add_le_add (add_le_add eol' eoe') epl2') epl').trans ?_
  norm_num

/-- `ol2 = oh·(cl + cl²/2) + ol`, `cl = RN(rl·e1)`: `oh + ol2` against `(oh + ol)·2^rl`. -/
theorem scale_errN {rl c oh ol : Binary64} {l1 : ℝ} (frl : Fin64 rl) (fc : Fin64 c)
    (foh : Fin64 oh) (fol : Fin64 ol) (hrl : |val rl| ≤ 1 / 2 ^ 64)
    (hc : |val c - Real.log 2| ≤ 1 / 2 ^ 52) (boh : |val oh - 1| ≤ 1 / 11000)
    (bol : |val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59) (hl : |val oh + val ol - l1| ≤ 1 / 2 ^ 80) :
    let cl0 := rl * c
    let q := cl0 * d64 0x3fe0000000000000 * cl0 + cl0
    let ol2 := oh * q + ol
    Fin64 ol2 ∧ |val ol2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58 ∧
      |val oh + val ol2 - l1 * (2 : ℝ) ^ val rl| ≤
        |val oh + val ol - l1| + 1 / 2 ^ 103 := by
  intro cl0 q ol2
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log 2 ≤ 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  set L := Real.log 2 with hL
  have aL : |L| ≤ 7 / 10 := by rw [abs_of_pos L0]; linarith only [L1]
  have bc : |val c| ≤ 7 / 10 := by
    have := abs_le_of_sub hc
    rw [abs_of_pos L0] at this; linarith only [this, L1]
  have s0 : |val rl * val c| ≤ 1 / 2 ^ 64 := (abs_le_mul hrl bc).trans (by norm_num)
  obtain ⟨f0, e0, a0⟩ := mul_b frl fc s0 (by norm_num)
  have a0' : |val cl0| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 100 := a0.trans (by norm_num)
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧
      val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have s1 : |val cl0 * val (d64 0x3fe0000000000000)| ≤ 1 / 2 ^ 64 := by
    rw [vh]
    refine (abs_le_mul a0' (le_of_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)))).trans ?_
    norm_num
  obtain ⟨f1, e1, a1⟩ := mul_b f0 fh s1 (by norm_num)
  rw [vh] at e1
  set half := cl0 * d64 0x3fe0000000000000 with hhalf
  have a1' : |val half| ≤ 1 / 2 ^ 63 := a1.trans (by norm_num)
  have s2 : |val half * val cl0 + val cl0| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 99 := by
    refine (abs_le_add (abs_le_mul a1' a0') a0').trans ?_
    norm_num
  have s2' : |val half * val cl0| ≤ 1 / 2 ^ 126 :=
    (abs_le_mul a1' a0').trans (by norm_num)
  obtain ⟨fm1, em1, am1⟩ := mul_b f1 f0 s2' (by norm_num)
  have am1' : |val (half * cl0)| ≤ 1 / 2 ^ 126 + 1 / 2 ^ 170 := am1.trans (by norm_num)
  have s2'' : |val (half * cl0) + val cl0| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 99 := by
    refine (abs_le_add am1' a0').trans ?_
    norm_num
  obtain ⟨fq, eq0, aq⟩ := add_b fm1 f0 s2'' (by norm_num)
  have aq' : |val q| ≤ 1 / 2 ^ 63 := aq.trans (by norm_num)
  have eq : |val q - (val half * val cl0 + val cl0)| ≤ 1 / 2 ^ 116 := by
    have e : val q - (val half * val cl0 + val cl0) =
        (val q - (val (half * cl0) + val cl0)) + (val (half * cl0) - val half * val cl0) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add eq0 em1).trans ?_)
    norm_num
  have aoh : |val oh| ≤ 10001 / 10000 := by
    have e : val oh = (val oh - 1) + 1 := by ring
    rw [e]; refine (abs_le_add boh (le_of_eq abs_one)).trans ?_; norm_num
  have pq' : |val oh * val q| ≤ 10001 / 10000 / 2 ^ 63 :=
    (abs_le_mul aoh aq').trans (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := mul_b foh fq pq' (by norm_num)
  have s3' : |val (oh * q) + val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 + 1 / 2 ^ 62 + 1 / 2 ^ 100 := by
    have am2' : |val (oh * q)| ≤ 1 / 2 ^ 62 := am2.trans (by norm_num)
    have := abs_le_add am2' bol
    have n : (1 / 2 ^ 62 + (1 / 2 ^ 52 + 1 / 2 ^ 59) : ℝ) ≤
        1 / 2 ^ 52 + 1 / 2 ^ 59 + 1 / 2 ^ 62 + 1 / 2 ^ 100 := by norm_num
    exact this.trans n
  obtain ⟨f2, e20, a2⟩ := add_b fm2 fol s3' (by norm_num)
  have e2 : |val ol2 - (val oh * val q + val ol)| ≤ 1 / 2 ^ 104 := by
    have e : val ol2 - (val oh * val q + val ol) =
        (val ol2 - (val (oh * q) + val ol)) + (val (oh * q) - val oh * val q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add e20 em2).trans ?_)
    norm_num
  refine ⟨f2, a2.trans (by norm_num), ?_⟩
  -- `q` against `2^rl - 1`
  set x := val rl * L with hx
  have ax : |x| ≤ 1 / 2 ^ 64 := (abs_le_mul hrl aL).trans (by norm_num)
  have eA : |val cl0 - x| ≤ 1 / 2 ^ 115 := by
    have e : val cl0 - x = (val cl0 - val rl * val c) + val rl * (val c - L) := by rw [hx]; ring
    rw [e]
    refine (abs_le_add e0 (abs_le_mul hrl hc)).trans ?_
    norm_num
  have eB : |val half * val cl0 - x ^ 2 / 2| ≤ 1 / 2 ^ 170 := by
    have e : val half * val cl0 - x ^ 2 / 2 =
        (val half - val cl0 * (1 / 2)) * val cl0 + (val cl0 - x) * ((val cl0 + x) * (1 / 2)) := by
      ring
    rw [e]
    have e1' : |val half - val cl0 * (1 / 2)| ≤ 1 / 2 ^ 116 := e1.trans (by norm_num)
    have m : |(val cl0 + x) * (1 / 2)| ≤ 1 / 2 ^ 63 := by
      refine (abs_le_mul (abs_le_add a0' ax) (le_of_eq (abs_of_pos
        (by norm_num : (0 : ℝ) < 1 / 2)))).trans ?_
      norm_num
    refine (abs_le_add (abs_le_mul e1' a0') (abs_le_mul eA m)).trans ?_
    norm_num
  have eE : |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 1 / 2 ^ 170 := by
    have hb := Real.exp_bound (x := x) (ax.trans (by norm_num)) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    simp only [zero_add, pow_zero, pow_one] at hb
    norm_num at hb
    have e : Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) := by ring
    have h3 : |x| ^ 3 ≤ (1 / 2 ^ 64) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ax 3
    have h4 : |x| ^ 3 * (2 / 9) ≤ (1 / 2 ^ 64) ^ 3 * (2 / 9) :=
      mul_le_mul_of_nonneg_right h3 (by norm_num)
    have h5 : (1 / 2 ^ 64 : ℝ) ^ 3 * (2 / 9) ≤ 1 / 2 ^ 170 := by norm_num
    rw [e]; linarith only [hb, h4, h5]
  have eq' : |val q - (val half * val cl0 + val cl0)| ≤ 1 / 2 ^ 116 := eq
  have eQ : |val q - (Real.exp x - 1)| ≤ 1 / 2 ^ 114 := by
    have e : val q - (Real.exp x - 1) = (val q - (val half * val cl0 + val cl0)) +
        (val half * val cl0 - x ^ 2 / 2) + (val cl0 - x) - (Real.exp x - 1 - x - x ^ 2 / 2) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_le_add (abs_le_add eq' eB) eA) eE).trans ?_
    norm_num
  have aE : |Real.exp x - 1| ≤ 1 / 2 ^ 62 := by
    have e : Real.exp x - 1 = val q - (val q - (Real.exp x - 1)) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add aq' eQ).trans ?_); norm_num
  have d : |val oh - l1| ≤ 1 / 2 ^ 51 := by
    have e : val oh - l1 = (val oh + val ol - l1) - val ol := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add hl bol).trans ?_); norm_num
  have al : |l1| ≤ 2 := by
    have e : l1 = val oh - (val oh - l1) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add aoh d).trans ?_); norm_num
  have eN : val oh + val ol2 - l1 * (2 : ℝ) ^ val rl =
      (val oh + val ol - l1) + (val ol2 - (val oh * val q + val ol)) +
      (val oh - l1) * val q + l1 * (val q - (Real.exp x - 1)) := by
    rw [Mathri.Real.two_rpow_eq, ← hL, ← hx]; ring
  rw [eN]
  have e2' : |val ol2 - (val oh * val q + val ol)| ≤ 1 / 2 ^ 104 := e2
  have m1 : |(val oh - l1) * val q| ≤ 1 / 2 ^ 114 :=
    (abs_le_mul d aq').trans (by norm_num)
  have m2 : |l1 * (val q - (Real.exp x - 1))| ≤ 1 / 2 ^ 113 :=
    (abs_le_mul al eQ).trans (by norm_num)
  refine (abs_add4 _ _ _ _).trans ?_
  have n : (1 / 2 ^ 104 : ℝ) + 1 / 2 ^ 114 + 1 / 2 ^ 113 ≤ 1 / 2 ^ 103 := by norm_num
  linarith only [e2', m1, m2, n]

/-! ## The table product -/

/-- `table_err` with Dekker's product for `T0h·T1h`: the same values. -/
theorem table_errN {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {i0 i1 : ℕ} (hi0 : i0 < 64) (hi1 : i1 < 64) :
    let th := tabW E.T0h i0 * tabW E.T1h i1
    let tl := dkP (tabW E.T0h i0) (tabW E.T1h i1) th +
      (tabW E.T0h i0 * tabW E.T1l i1 + tabW E.T0l i0 * tabW E.T1h i1)
    Fin64 th ∧ Fin64 tl ∧ 1 ≤ val th ∧ val th ≤ 19998 / 10000 ∧
      |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |val th + val tl - (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (31 / 10) / 2 ^ 100 := by
  intro th tl
  have tab := table_err hE hi0 hi1
  simp only at tab
  obtain ⟨fth, ftl0, h1, h2, htl, hT⟩ := tab
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hE.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hE.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, -⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, -⟩ := hT1 i1 hi1
  push_cast at ha2 hb2
  set t0h := tabW E.T0h i0 with ht0h
  set t0l := tabW E.T0l i0 with ht0l
  set t1h := tabW E.T1h i1 with ht1h
  set t1l := tabW E.T1l i1 with ht1l
  have haa : |val t0h| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val t0h by linarith only [ha1])]; linarith only [ha2]
  have hba : |val t1h| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val t1h by linarith only [hb1])]; linarith only [hb2]
  have hala : |val t0l| ≤ 1 := hal.trans (by linarith only [ha2])
  have hbla : |val t1l| ≤ 1 := hbl.trans (by linarith only [hb2])
  have small : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 := by
    have : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    simpa using this
  have big : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  have hab : |val t0h * val t1h| ≤ 2 ^ (1000 : ℤ) := by
    have := abs_le_mul haa hba
    exact this.trans (by norm_num)
  obtain ⟨-, fd, vd⟩ := dkP_spec fa fb
    (small.trans (by rw [abs_of_pos (by linarith only [ha1])]; exact ha1)) (haa.trans big)
    (small.trans (by rw [abs_of_pos (by linarith only [hb1])]; exact hb1)) (hba.trans big) hab
  rw [show t0h * t1h = th from rfl] at fd vd
  have m1 : |val t0h * val t1l| ≤ 2 := (abs_le_mul haa hbla).trans (by norm_num)
  have m2 : |val t0l * val t1h| ≤ 2 := (abs_le_mul hala hba).trans (by norm_num)
  obtain ⟨g2, -, a2⟩ := mul_b fa fbl m1 (by norm_num)
  obtain ⟨g3, -, a3⟩ := mul_b fal fb m2 (by norm_num)
  have s4 : |val (t0h * t1l) + val (t0l * t1h)| ≤ 5 :=
    (abs_le_add a2 a3).trans (by norm_num)
  obtain ⟨g4, -, a4⟩ := add_b g2 g3 s4 (by norm_num)
  set r := t0h * t1l + t0l * t1h with hr
  have nth : Fin64 (-th) := neg_fin fth
  have ex : val t0h * val t1h + val (-th) = val (dkP t0h t1h th) := by
    rw [val_neg fth, vd]; ring
  have thb : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; linarith only [h2]
  have adk : |val (dkP t0h t1h th)| ≤ 6 := by
    rw [vd]
    refine (abs_sub _ _).trans ?_
    have := abs_le_mul haa hba
    linarith only [this, thb]
  have ff : Fin64 (ExecFloat.Binary.fma t0h t1h (-th)) :=
    fma_fin fa fb nth (fin8 (by rw [ex]; exact adk.trans (by norm_num)))
  have vf : val (ExecFloat.Binary.fma t0h t1h (-th)) = val (dkP t0h t1h th) := by
    rw [fma_val ff, ex]; exact roundAt_of_onGrid (onGrid_val fd)
  have s5 : |val (dkP t0h t1h th) + val r| ≤ 2 ^ (1023 : ℤ) := by
    have a4' : |val r| ≤ 6 := a4.trans (by norm_num)
    refine (abs_le_add adk a4').trans ?_
    norm_num
  have ftl : Fin64 tl := add_fin fd g4 s5
  have vtl : val tl = val (e64TlF t0h t0l t1h t1l) := by
    have e1 : val tl = Model.roundAt fmt (val (dkP t0h t1h th) + val r) := add_val ftl
    have e2 : val (e64TlF t0h t0l t1h t1l) =
        Model.roundAt fmt (val (ExecFloat.Binary.fma t0h t1h (-th)) + val r) := add_val ftl0
    rw [e1, e2, vf]
  rw [← vtl] at htl hT
  exact ⟨fth, ftl, h1, h2, htl, hT⟩

/-! ## The product -/

/-- `(th + tl)·(oh + ol2)` as `(Rh, Rl)`. -/
theorem prod_errN {th tl oh ol2 : Binary64} (fth : Fin64 th) (ftl : Fin64 tl)
    (foh : Fin64 oh) (fol2 : Fin64 ol2) (th1 : 1 ≤ val th) (th2 : val th ≤ 19998 / 10000)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (boh : |val oh - 1| ≤ 1 / 11000) (aol2 : |val ol2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58) :
    let Rh := th * oh
    let Rl := dkP th oh Rh + (th * ol2 + tl * oh)
    Fin64 Rh ∧ Fin64 Rl ∧ 1 / 2 ≤ val Rh ∧ val Rh ≤ 2 ∧ |val Rl| ≤ val Rh / 2 ^ 50 ∧
      |val Rh + val Rl - (val th + val tl) * (val oh + val ol2)| ≤ 1 / 2 ^ 100 := by
  intro Rh0 Rl0
  have athv : |val th| ≤ 19998 / 10000 := by
    rw [abs_of_pos (by linarith only [th1])]; exact th2
  have aoh : |val oh| ≤ 10001 / 10000 := by
    have e : val oh = (val oh - 1) + 1 := by ring
    rw [e]; refine (abs_le_add boh (le_of_eq abs_one)).trans ?_; norm_num
  obtain ⟨boh1, boh2⟩ := abs_le.1 boh
  have p0 : |val th * val oh| ≤ 2 := by
    have : |val th * val oh| ≤ 19998 / 10000 * (1 + 1 / 11000) := by
      refine abs_le_mul athv ?_
      exact abs_le.2 ⟨by linarith only [boh1], by linarith only [boh2]⟩
    exact this.trans (by norm_num)
  obtain ⟨fRh, eRh, -⟩ := mul_b fth foh p0 (by norm_num)
  obtain ⟨Rh, hRhd⟩ : ∃ z, z = th * oh := ⟨_, rfl⟩
  rw [← hRhd] at fRh
  rw [← hRhd] at eRh
  have vRh : val Rh = Model.roundAt fmt (val th * val oh) := by
    rw [hRhd] at fRh ⊢; exact mul_val fRh
  have small : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have big : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  have toh : (1 : ℝ) / 2 ≤ |val oh| := by
    rw [abs_of_pos (by linarith only [boh1])]; linarith only [boh1]
  have tth : (1 : ℝ) / 2 ≤ |val th| := by
    rw [abs_of_pos (by linarith only [th1])]; linarith only [th1]
  obtain ⟨-, ffe, vfe⟩ := dkP_spec fth foh (small.trans tth) (athv.trans (by
      have : (19998 / 10000 : ℝ) ≤ 2 := by norm_num
      exact this.trans big)) (small.trans toh) (aoh.trans (by
      have : (10001 / 10000 : ℝ) ≤ 2 := by norm_num
      exact this.trans big)) (p0.trans (by norm_num))
  obtain ⟨fe, hfed⟩ : ∃ z, z = dkP th oh Rh := ⟨_, rfl⟩
  rw [← hRhd, ← hfed] at ffe vfe
  have efe : |val fe - (val th * val oh - val Rh)| ≤ 0 := by rw [vfe]; simp
  have afe : |val fe| ≤ 1 / 2 ^ 51 := by
    rw [vfe, abs_sub_comm]
    have := eRh.trans (show (2 / 2 ^ 53 + 1 / 2 ^ 200 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    exact this
  have q1 : |val th * val ol2| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 56 :=
    (abs_le_mul athv aol2).trans (by norm_num)
  obtain ⟨fm1, em1, am1⟩ := mul_b fth fol2 q1 (by norm_num)
  have atl : |val tl| ≤ 6 / 2 ^ 53 := by
    refine htl.trans ?_
    linarith only [th2]
  have q2 : |val tl * val oh| ≤ 1 / 2 ^ 50 :=
    (abs_le_mul atl aoh).trans (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := mul_b ftl foh q2 (by norm_num)
  obtain ⟨m1', hm1d⟩ : ∃ z, z = th * ol2 := ⟨_, rfl⟩
  rw [← hm1d] at fm1
  rw [← hm1d] at em1
  rw [← hm1d] at am1
  obtain ⟨m2', hm2d⟩ : ∃ z, z = tl * oh := ⟨_, rfl⟩
  rw [← hm2d] at fm2
  rw [← hm2d] at em2
  rw [← hm2d] at am2
  have q3 : |val m1' + val m2'| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 50 + 1 / 2 ^ 56 + 1 / 2 ^ 90 :=
    (abs_le_add am1 am2).trans (by norm_num)
  obtain ⟨fmm, emm, amm⟩ := add_b fm1 fm2 q3 (by norm_num)
  obtain ⟨mm, hmmd⟩ : ∃ z, z = m1' + m2' := ⟨_, rfl⟩
  rw [← hmmd] at fmm
  rw [← hmmd] at emm
  rw [← hmmd] at amm
  have q4 : |val fe + val mm| ≤ 1 / 2 ^ 49 + 1 / 2 ^ 54 :=
    (abs_le_add afe amm).trans (by norm_num)
  obtain ⟨fRl, eRl, -⟩ := add_b ffe fmm q4 (by norm_num)
  obtain ⟨Rl, hRld⟩ : ∃ z, z = fe + mm := ⟨_, rfl⟩
  rw [← hRld] at fRl
  rw [← hRld] at eRl
  have v1 : val m1' = Model.roundAt fmt (val th * val ol2) := by
    rw [hm1d] at fm1 ⊢; exact mul_val fm1
  have v2 : val m2' = Model.roundAt fmt (val tl * val oh) := by
    rw [hm2d] at fm2 ⊢; exact mul_val fm2
  have v3 : val mm = Model.roundAt fmt (val m1' + val m2') := by
    rw [hmmd] at fmm ⊢; exact add_val fmm
  have v4 : val Rl = Model.roundAt fmt (val fe + val mm) := by
    rw [hRld] at fRl ⊢; exact add_val fRl
  -- `Rh` and `Rl`
  have pos1 : 9999 / 10000 * val th ≤ val th * val oh := by
    have := mul_le_mul_of_nonneg_left (show 9999 / 10000 ≤ val oh by linarith only [boh1])
      (show (0 : ℝ) ≤ val th by linarith only [th1])
    linarith only [this]
  have Rh1 : 9998 / 10000 * val th ≤ val Rh := by
    have := (abs_le.1 eRh).1
    linarith only [this, pos1, th1]
  have Rhlo : 1 / 2 ≤ val Rh := by linarith only [Rh1, th1]
  have Rhhi : val Rh ≤ 2 := by
    have p1 : |val th * val oh| ≤ 199999 / 100000 := by
      refine (abs_le_mul athv (show |val oh| ≤ 11001 / 11000 from
        abs_le.2 ⟨by linarith only [boh1], by linarith only [boh2]⟩)).trans ?_
      norm_num
    have := abs_rn _ p1
    rw [vRh]
    exact (abs_le.1 this).2.trans (by norm_num)
  have aRl : |val Rl| ≤ val Rh / 2 ^ 50 := by
    have p1 : |val th * val oh| ≤ val th * (10001 / 10000) := by
      refine (abs_le_mul (le_of_eq (abs_of_pos (by linarith only [th1]))) aoh).trans le_rfl
    have a1 : |val fe| ≤ (val th * (10002 / 10000)) / 2 ^ 53 + 1 / 2 ^ 150 := by
      have hz : |val th * val oh - val Rh| ≤ (val th * (10001 / 10000)) / 2 ^ 53 + 1 / 2 ^ 200 := by
        rw [abs_sub_comm, vRh]
        have := rn_bound (val th * val oh) p1
        exact this
      have := abs_le_of_sub (show |val fe - (val th * val oh - val Rh)| ≤ 0 from efe)
      have hz' := hz
      have : |val fe| ≤ (val th * (10001 / 10000)) / 2 ^ 53 + 1 / 2 ^ 200 := by
        rw [vfe]; exact hz'
      have := this
      linarith only [this, th2, th1]
    have p2 : |val th * val ol2| ≤ val th * (1 / 2 ^ 52 + 1 / 2 ^ 58) :=
      abs_le_mul (le_of_eq (abs_of_pos (by linarith only [th1]))) aol2
    have a2 : |val m1'| ≤ val th * (1 / 2 ^ 52 + 1 / 2 ^ 57) + 1 / 2 ^ 150 := by
      have := (rn_of v1 p2).2
      linarith only [this, th1]
    have p3 : |val tl * val oh| ≤ ((1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100) * (10001 / 10000) :=
      abs_le_mul htl aoh
    have a3 : |val m2'| ≤ ((1 + 2 * val th) / 2 ^ 53) * (10002 / 10000) + 1 / 2 ^ 99 := by
      have := (rn_of v2 p3).2
      linarith only [this, th1, th2]
    have a4 : |val mm| ≤ (val th * (1 / 2 ^ 52 + 1 / 2 ^ 56) +
        ((1 + 2 * val th) / 2 ^ 53) * (10003 / 10000)) + 1 / 2 ^ 98 := by
      have := (rn_of v3 (abs_le_add a2 a3)).2
      linarith only [this, th1, th2]
    have a5 := (rn_of v4 (abs_le_add a1 a4)).2
    linarith only [a5, th1, th2, Rh1]
  -- the sum against `(th + tl)·(oh + ol2)`
  have eR : |val Rh + val Rl - (val th + val tl) * (val oh + val ol2)| ≤ 1 / 2 ^ 100 := by
    have e : val Rh + val Rl - (val th + val tl) * (val oh + val ol2) =
        (val Rl - (val fe + val mm)) + (val fe - (val th * val oh - val Rh)) +
        (val mm - (val m1' + val m2')) + (val m1' - val th * val ol2) +
        (val m2' - val tl * val oh) - val tl * val ol2 := by ring
    rw [e]
    have c1 : |val Rl - (val fe + val mm)| ≤ 1 / 2 ^ 101 * (52 / 100) := eRl.trans (by norm_num)
    have c2 : |val fe - (val th * val oh - val Rh)| ≤ 1 / 2 ^ 101 * (13 / 100) :=
      efe.trans (by norm_num)
    have c3 : |val mm - (val m1' + val m2')| ≤ 1 / 2 ^ 101 * (39 / 100) :=
      emm.trans (by norm_num)
    have c4 : |val m1' - val th * val ol2| ≤ 1 / 2 ^ 101 * (15 / 100) := em1.trans (by norm_num)
    have c5 : |val m2' - val tl * val oh| ≤ 1 / 2 ^ 101 * (26 / 100) := em2.trans (by norm_num)
    have c6 : |val tl * val ol2| ≤ 1 / 2 ^ 101 * (39 / 100) :=
      (abs_le_mul atl aol2).trans (by norm_num)
    have tri : ∀ a b c d f g : ℝ, |a + b + c + d + f - g| ≤
        |a| + |b| + |c| + |d| + |f| + |g| := by
      intro a b c d f g
      have h1 := abs_sub (a + b + c + d + f) g
      have h2 := abs_add4 (a + b) c d f
      have h3 := abs_add_le a b
      linarith only [h1, h2, h3]
    refine (tri _ _ _ _ _ _).trans ?_
    have n : (1 / 2 ^ 101 * (52 / 100) + 1 / 2 ^ 101 * (13 / 100) + 1 / 2 ^ 101 * (39 / 100) +
        1 / 2 ^ 101 * (15 / 100) + 1 / 2 ^ 101 * (26 / 100) + 1 / 2 ^ 101 * (39 / 100) : ℝ) ≤
        1 / 2 ^ 100 := by norm_num
    linarith only [c1, c2, c3, c4, c5, c6, n]
  have e1 : Rh0 = Rh := hRhd.symm ▸ rfl
  have e2 : Rl0 = Rl := by
    change dkP th oh (th * oh) + (th * ol2 + tl * oh) = Rl
    rw [hRld, hfed, hmmd, hm1d, hm2d, hRhd]
  rw [e1, e2]
  exact ⟨fRh, fRl, Rhlo, Rhhi, aRl, eR⟩

end Mathri.Exp2.DdExp
