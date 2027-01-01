/-
The floating-point steps of the Payne–Hanek reduction with FMA (`Mathri.Sin.d1PHF`) in any rounding mode `m`:
`sv + lo` as without FMA (`an_svlo`), then

    rh = sv·P1,  rl = fma(sv, P1, -rh) + fma(sv, P2, lo·P1)         π/128 ≈ P1 + P2

with the first `fma` exact. They keep the bounds of the steps without FMA (`anPHFM_ok`).
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Red
public import Mathri.Sin.F64.PHF
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.AnyMode.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `d1PHF`, every operation in the mode `m`. -/
noncomputable def anPHFM (m : Mode) (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let PCH : Binary64 := ExecFloat.Binary.ofNatBits wPCH
  let v2 := ExecFloat.Binary.fma f2 (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH) m
  let v1 := ExecFloat.Binary.mul f1 (ExecFloat.Binary.ofNatBits wT105) m
  let v0 := ExecFloat.Binary.mul f0 (ExecFloat.Binary.ofNatBits wT157) m
  let sv := ExecFloat.Binary.add v2 v1 m
  let lo := ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub v2 sv m) v1 m) v0 m
  let rh := ExecFloat.Binary.mul sv PCH m
  (rh, ExecFloat.Binary.add (ExecFloat.Binary.fma sv PCH (-rh) m)
    (ExecFloat.Binary.fma sv (ExecFloat.Binary.ofNatBits wP2) (ExecFloat.Binary.mul lo PCH m) m) m)

/-- The last steps, on reals. -/
private theorem anPHF_real {S w0 sv lo rh e p f rl P1 P2 : ℝ} (hSb : |S| ≤ 1 / 2) (hw0 : |w0| ≤ 1 / 2 ^ 105)
    (hP1 : |P1| ≤ 2 / 81) (hP1' : 1 / 41 ≤ |P1|) (hP2 : |P2| ≤ 1 / 2 ^ 59)
    (hP : |P1 + P2 - Real.pi / 128| ≤ 1 / 2 ^ 112)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hlo : |lo - (S - sv + w0)| ≤ 1 / 2 ^ 102 * |S| + 1 / 2 ^ 156)
    (hlob : |lo| ≤ (1 + 1 / 2 ^ 49) / 2 ^ 52 * |S| + 101 / 100 / 2 ^ 105)
    (hrh : |rh - sv * P1| ≤ 1 / 4503599627370496 * |sv * P1| + 1 / 2 ^ 200) (he : e = sv * P1 - rh)
    (hp : |p - lo * P1| ≤ 1 / 4503599627370496 * |lo * P1| + 1 / 2 ^ 200)
    (hf : |f - (sv * P2 + p)| ≤ 1 / 4503599627370496 * |sv * P2 + p| + 1 / 2 ^ 200)
    (hrl : |rl - (e + f)| ≤ 1 / 4503599627370496 * |e + f| + 1 / 2 ^ 200) :
    |rh| ≤ 1 / 80 ∧ |rl| ≤ 3 / 2 ^ 52 * |rh| + 1 / 2 ^ 100 ∧
      |rh + rl - (S + w0) * (Real.pi / 128)| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130 := by
  have hS0 := abs_nonneg S
  have bsv : |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 := by have := abs_le_of_sub hsv; linarith only [this]
  have bS : |S| ≤ (1 + 1 / 2 ^ 51) * |sv| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at hsv
    have := abs_le_of_sub hsv; linarith only [this, hS0]
  have hsv0 := abs_nonneg sv
  have a1 := pm (le_refl |sv|) hP1
  have a1' : |sv| * (1 / 41) ≤ |sv * P1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP1' hsv0
  have a2 := pm (le_refl |sv|) hP2
  have a3 := pm hlob hP1
  have brh := abs_le_of_sub hrh
  have brh' : |sv * P1| ≤ |rh| + (1 / 4503599627370496 * |sv * P1| + 1 / 2 ^ 200) := by
    rw [abs_sub_comm] at hrh; exact abs_le_of_sub hrh
  have be : |e| ≤ 1 / 4503599627370496 * |sv * P1| + 1 / 2 ^ 200 := by rw [he, abs_sub_comm]; exact hrh
  have bp := abs_le_of_sub hp
  have b1 : |sv * P2 + p| ≤ |sv * P2| + |p| := abs_add_le _ _
  have bf := abs_le_of_sub hf
  have b2 : |e + f| ≤ |e| + |f| := abs_add_le _ _
  have brl := abs_le_of_sub hrl
  refine ⟨by linarith only [brh, a1, bsv, hSb], ?_, ?_⟩
  · linarith only [brl, b2, be, bf, b1, bp, a1, a1', a2, a3, brh', bS, hsv0]
  · have t1 := pm hlo hP1
    have t2 : |(S + w0) * (P1 + P2 - Real.pi / 128)| ≤ (|S| + 1 / 2 ^ 105) * (1 / 2 ^ 112) :=
      pm ((abs_add_le _ _).trans (add_le_add le_rfl hw0)) hP
    have t3 : |(S - sv + w0) * P2| ≤ (1 / 4503599627370496 * |S| + 1 / 2 ^ 200 + 1 / 2 ^ 105) * (1 / 2 ^ 59) :=
      pm ((abs_add_le _ _).trans (add_le_add (by rw [abs_sub_comm]; exact hsv) hw0)) hP2
    have id : rh + rl - (S + w0) * (Real.pi / 128) = (rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1 - (S - sv + w0) * P2 + (S + w0) * (P1 + P2 - Real.pi / 128) := by
      rw [he]; ring
    rw [id]
    have k1 := abs_add_le ((rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1 - (S - sv + w0) * P2) ((S + w0) * (P1 + P2 - Real.pi / 128))
    have k2 := abs_sub ((rl - (e + f)) + (f - (sv * P2 + p)) + (p - lo * P1) +
        (lo - (S - sv + w0)) * P1) ((S - sv + w0) * P2)
    have k3 := abs_add4 (rl - (e + f)) (f - (sv * P2 + p)) (p - lo * P1) ((lo - (S - sv + w0)) * P1)
    linarith only [k1, k2, k3, t1, t2, t3, hrl, hf, hp, b2, be, bf, b1, bp, a1, a2, a3, bsv, hS0]

/-- **The steps with FMA in any mode.** -/
theorem anPHFM_ok (m : Mode) : PHFOk (anPHFM m) := by
  intro f2 f1 f0 n2 n1 n0 hf2 hf1 hf0 hv2 hv1 hv0 hn2 hn1 hn0
  obtain ⟨⟨hPf, hPv⟩, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ := d1PHF_consts
  obtain ⟨-, ⟨hP2f, hP2v⟩, -⟩ := d1CW_consts
  push_cast at hT53v hT105v hT157v hNHv
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hn00 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have one23 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold anPHFM
  simp only []
  generalize (ExecFloat.Binary.ofNatBits wPCH : Binary64) = P1 at hPf hPv ⊢
  generalize (ExecFloat.Binary.ofNatBits wP2 : Binary64) = P2 at hP2f hP2v ⊢
  -- the exact conversions
  have gv2 : OnGrid ((n2 : ℝ) / 2 ^ 53 - 1 / 2) := by
    have := onGrid_of_int ((n2 : ℤ) - 2 ^ 52) (-53) (by rw [abs_lt]; constructor <;> omega)
      (by norm_num)
    convert this using 1; push_cast
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have hv2b : |(n2 : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  have hv2sum : val f2 * val (ExecFloat.Binary.ofNatBits wT53 : Binary64) +
      val (ExecFloat.Binary.ofNatBits wNH : Binary64) = n2 / 2 ^ 53 - 1 / 2 := by
    rw [hv2, hT53v, hNHv]; ring
  obtain ⟨hv2f, hv2v⟩ := fmaM_val m hf2 hT53f hNHf (by rw [hv2sum]; exact hv2b.trans one23)
  rw [hv2sum, roundAtM_of_onGrid m gv2] at hv2v
  generalize ExecFloat.Binary.fma f2 (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH) m =
    v2 at hv2f hv2v ⊢
  have p1b : |val f1 * val (ExecFloat.Binary.ofNatBits wT105 : Binary64)| ≤ 1 := by
    rw [hv1, hT105v]; exact an_scale hn10 hn1' (by norm_num) (by norm_num)
  obtain ⟨hv1f, hv1v⟩ := mulM_exact m hf1 hT105f (p1b.trans one23) (by
    rw [hv1, hT105v]
    have := onGrid_of_int (n1 : ℤ) (-105) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num])
  rw [hv1, hT105v, mul_one_div] at hv1v
  have p0b : |val f0 * val (ExecFloat.Binary.ofNatBits wT157 : Binary64)| ≤ 1 := by
    rw [hv0, hT157v]; exact an_scale hn00 hn0' (by norm_num) (by norm_num)
  obtain ⟨hv0f, hv0v⟩ := mulM_exact m hf0 hT157f (p0b.trans one23) (by
    rw [hv0, hT157v]
    have := onGrid_of_int (n0 : ℤ) (-157) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-157 : ℤ) = 1 / 2 ^ 157 by norm_num])
  rw [hv0, hT157v, mul_one_div] at hv0v
  obtain ⟨S, w0, hS, hw0, hSb, hw0b, sv, lo, hsvd, hlod, hsvf, hsve, hsvb, hsv0, hlof, hlob, ev, heve, hlove⟩ :=
    an_svlo m hv2f hv1f hv0f hv2v hv1v hv0v hn2 hn1 hn0
  rw [← hsvd, ← hlod]
  clear hsvd hlod
  obtain ⟨-, l1, l2⟩ := an_PHF_lo hw0b hsve heve hlove
  have bP1 : |val P1| ≤ 2 / 81 := by rw [hPv]; unfold qP1; push_cast; norm_num [abs_le]
  have bP1' : 1 / 41 ≤ |val P1| := by rw [hPv]; unfold qP1; push_cast; norm_num [abs_of_pos]
  have bP2 : |val P2| ≤ 1 / 2 ^ 59 := by rw [hP2v]; unfold qP2; push_cast; norm_num [abs_le]
  have hP : |val P1 + val P2 - Real.pi / 128| ≤ 1 / 2 ^ 112 := by
    have h := d1_P12
    have e1 : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
    rw [hPv, hP2v, e1]
    rw [abs_le] at h ⊢; constructor <;> linarith only [h.1, h.2]
  -- `rh` and its error
  have big : (1000 : ℝ) ≤ 2 ^ 64 := by norm_num
  have bsp : |val sv * val P1| ≤ 1 := (pm hsvb bP1).trans (by norm_num)
  obtain ⟨hrhf, hrhe, hrhb⟩ := an_mul m hsvf hPf (pm hsvb bP1) (by norm_num)
  have hrhv := (mulM_spec m hsvf hPf (bsp.trans one23)).2
  have hte : Fin64 (ExecFloat.Binary.fma sv P1 (-ExecFloat.Binary.mul sv P1 m) m) ∧
      val (ExecFloat.Binary.fma sv P1 (-ExecFloat.Binary.mul sv P1 m) m) =
        val sv * val P1 - val (ExecFloat.Binary.mul sv P1 m) := by
    have e : val sv * val P1 + val (-ExecFloat.Binary.mul sv P1 m) =
        val sv * val P1 - val (ExecFloat.Binary.mul sv P1 m) := by rw [val_neg hrhf]; ring
    obtain ⟨f, v⟩ := fmaM_val m hsvf hPf (neg_fin hrhf) (by
      rw [e]; refine (abs_sub _ _).trans ?_
      have := hrhb.trans (show _ ≤ (2 : ℝ) by norm_num)
      linarith only [bsp, this, big, two64_le])
    refine ⟨f, ?_⟩
    rw [v, e]
    refine roundAtM_of_onGrid m ?_
    rcases hsv0 with h0 | h1
    · rw [hrhv, h0, zero_mul, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    · have := onGrid_neg (mul_err_onGridM m (onGrid_val hsvf) (onGrid_val hPf) (Ea := -106) (Eb := -6)
        h1 (by rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [bP1']) (by norm_num))
      rwa [neg_sub, ← hrhv] at this
  obtain ⟨hpf, hpe, hpb⟩ := an_mul m hlof hPf (pm hlob bP1) (by norm_num)
  have hfe : Fin64 (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m) ∧
      |val (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m) -
        (val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m))| ≤
        1 / 4503599627370496 * |val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.fma sv P2 (ExecFloat.Binary.mul lo P1 m) m)| ≤ 10 := by
    have b : |val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)| ≤ 4 := by
      have h1 := (pm hsvb bP2).trans (show _ ≤ (1 : ℝ) by norm_num)
      have h2 := hpb.trans (show _ ≤ (3 : ℝ) by norm_num)
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    obtain ⟨f, v⟩ := fmaM_val m hsvf hP2f hpf (by linarith only [b, big, two64_le])
    have h := weakenM (roundAtM_err m (val sv * val P2 + val (ExecFloat.Binary.mul lo P1 m)))
    rw [← v] at h
    exact ⟨f, h, by have := abs_le_of_sub h; linarith only [this, b]⟩
  generalize ExecFloat.Binary.mul sv P1 m = rh at hrhf hrhe hrhb hrhv hte ⊢
  generalize ExecFloat.Binary.fma sv P1 (-rh) m = e at hte ⊢
  generalize ExecFloat.Binary.mul lo P1 m = p at hpf hpe hpb hfe ⊢
  generalize ExecFloat.Binary.fma sv P2 p m = f at hfe ⊢
  obtain ⟨hef, hev⟩ := hte
  obtain ⟨hff, hfe, hfb⟩ := hfe
  have beb : |val e + val f| ≤ 20 := by
    have h1 : |val e| ≤ 3 := by
      rw [hev]; refine (abs_sub _ _).trans ?_
      have := hrhb.trans (show _ ≤ (2 : ℝ) by norm_num); linarith only [this, bsp]
    exact (abs_add_le _ _).trans (by linarith only [h1, hfb])
  obtain ⟨hrlf, hrle, -⟩ := an_add m hef hff beb (by norm_num)
  obtain ⟨A, B, C⟩ := anPHF_real hSb hw0b bP1 bP1' bP2 hP hsve l1 l2 hrhe hev hpe hfe hrle
  refine ⟨hrhf, hrlf, A, B, ?_, ?_⟩
  · rcases hsv0 with h0 | h1
    · left; rw [hrhv, h0, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero
    · right
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
      have a : 1 / 2 ^ 106 * (1 / 41) ≤ |val sv * val P1| := by
        rw [abs_mul]; exact mul_le_mul h1 bP1' (by norm_num) (abs_nonneg _)
      rw [abs_sub_comm] at hrhe
      have := abs_le_of_sub hrhe
      linarith only [this, a, bsp]
  · have eV : (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 = S + w0 := by rw [hS, hw0]
    rw [eV]
    have := abs_sub (S + w0) w0
    rw [add_sub_cancel_right] at this
    linarith only [C, this, hw0b]

end Mathri.Sin
