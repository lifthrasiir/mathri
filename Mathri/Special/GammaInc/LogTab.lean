/-
The table of `log` for the exponent `x/a - 1 - log(x/a)`: 64 cells of `[0.705, 1.41]` by the top six bits of the mantissa; in each `iv ≈ 1/λ`
with nine bits, and `1 - iv + log iv` as a pair (`tlT`, the numbers `TL` of
`tools/gen/gamma/gammainc64/coef.c`; `tl_row`: what the exponent's proof needs of a row).
-/
module

public import Mathri.Special.F64.LogRow
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64.LogRow FloatLib.Floats

/-- `iv` and the pair. -/
def tlT : List (ℕ × ℕ × ℕ) := [
  (4609029598334681088, 13812825097974689969, 4341724870121243207),
  (4608959229590503424, 13812464095859928298, 4345860124548384914),
  (4608897656939347968, 13811913636577817412, 13567786542568874279),
  (4608827288195170304, 13811301856603080065, 4343613555564546563),
  (4608765715544014848, 13810782020382233945, 13565815357496911838),
  (4608695346799837184, 13810205997451168485, 13552658181796068458),
  (4608633774148681728, 13809718134351284750, 13558839424212539882),
  (4608572201497526272, 13809245679444474493, 13552007863958465923),
  (4608519424939393024, 13808853226824628453, 13547251042595503737),
  (4608457852288237568, 13808410253628793039, 4344720976596025854),
  (4608396279637082112, 13807930824587029761, 4337599259701440203),
  (4608343503078948864, 13807226068685431669, 13556322831366302718),
  (4608290726520815616, 13806546332902439419, 4330283853953405600),
  (4608237949962682368, 13805892090069647465, 13559430829471484969),
  (4608185173404549120, 13805263826550006757, 13561553331121164191),
  (4608132396846415872, 13804662042759116667, 13564771631536303313),
  (4608079620288282624, 13804087253711864538, 4337924109164792979),
  (4608026843730149376, 13803539989595906402, 4337221270493872711),
  (4607982863265038336, 13802677853212177632, 4335288597716551572),
  (4607930086706905088, 13801687109333272737, 4335768723628412439),
  (4607886106241794048, 13800905920567356875, 13555783323610007597),
  (4607833329683660800, 13800022837635568953, 13559625909053951885),
  (4607789349218549760, 13799333049152580434, 4320795372928476990),
  (4607745368753438720, 13798342652398195105, 13553677499140408712),
  (4607701388288327680, 13797135343020509624, 4331658563851513087),
  (4607657407823216640, 13796016440139892018, 13551415876204524657),
  (4607613427358105600, 13794987512668888780, 4327929683624273377),
  (4607578242986016768, 13793934809681918710, 13539258274045794101),
  (4607534262520905728, 13792209044486079982, 4324805961480038556),
  (4607490282055794688, 13790672474181673023, 4326997970817001889),
  (4607455097683705856, 13789141481108536649, 4317186046981869513),
  (4607411117218594816, 13786767084335891088, 13543659092605567437),
  (4607375932846505984, 13784789569302350557, 4308436127445192154),
  (4607340748474417152, 13782080963901759503, 13538767233330221104),
  (4607296768009306112, 13777855046824671981, 4309987756526116805),
  (4607261583637217280, 13773138002216357021, 13528953575538359867),
  (4607226399265128448, 13765488255994177288, 4276954948195578730),
  (4607182418800017408, 0, 0),
  (4607076865683750912, 13768106944429643024, 13525089805427435521),
  (4606936128195395584, 13779032144022781027, 13528759788837697934),
  (4606812982893084672, 13784488298606214073, 13528846012230740604),
  (4606689837590773760, 13788173203290872177, 4315080392701637861),
  (4606566692288462848, 13791164913551053746, 4325742049896289611),
  (4606443546986151936, 13793728829240523120, 4325972924561841840),
  (4606320401683841024, 13795664971001123972, 4315522050844963686),
  (4606214848567574528, 13797192491911951939, 13550679809384436382),
  (4606091703265263616, 13799127713306615913, 4336245202603471651),
  (4605986150148997120, 13800110158264410138, 13556336160924379499),
  (4605880597032730624, 13801197883243007161, 4334853635969975653),
  (4605792636102508544, 13802186834737417685, 13555442224419336633),
  (4605687082986242048, 13803475204212331723, 4333054378975752204),
  (4605581529869975552, 13804205131134527178, 13548254631824156242),
  (4605493568939753472, 13804834034948689691, 13564375699745902620),
  (4605405608009531392, 13805504580080881060, 4331841312342622702),
  (4605317647079309312, 13806217785940134402, 4338509652302646558),
  (4605229686149087232, 13806974709833634119, 4333557675783312747),
  (4605141725218865152, 13807776448868877863, 13559039807305426704),
  (4605053764288643072, 13808330299747318808, 13555282058847517294),
  (4604983395544465408, 13808686317145739171, 4343556795125403020),
  (4604895434614243328, 13809153028334590621, 4325380611925623783),
  (4604825065870065664, 13809544144415131831, 13567575593183671525),
  (4604737104939843584, 13810055775090702918, 4343028225456766246),
  (4604666736195665920, 13810483692802719869, 13565856271581801944),
  (4604596367451488256, 13810928546190130439, 13553931907305176202)]

/-- The word of the least double of the first cell. -/
def tlC : ℕ := 4604525998707310592

/-- The checks of a row: the values, the logarithm, and `|iv·λ - 1| ≤ 0.0084` in the cell; outside the central cell, `|λ - 1| ≥ 0.0039` too. -/
def tlOK (w0 w1 w2 W1 W2 : ℕ) : Bool :=
  let v := dq w0
  let n := (v * 512).num.toNat
  let c := 1 - v - dq w1 - dq w2
  let lo := dq W1
  let hi := dq W2
  isFinW w0 && isFinW w1 && isFinW w2 && isFinW W1 && isFinW W2 && decide (v = n / 512) && decide (7 / 10 ≤ v ∧ v ≤ 3 / 2) &&
    decide (|1 - v| ≤ 42 / 100) && decide (|dq w1| ≤ 1 / 8 ∧ |dq w2| ≤ 1 / 2 ^ 57) && decide (7 / 10 ≤ lo ∧ lo < hi ∧ hi ≤ 142 / 100) &&
    decide (|v * lo - 1| ≤ 84 / 10000 ∧ |v * hi - 1| ≤ 84 / 10000) &&
    (decide (v = 1 ∧ dq w1 = 0 ∧ dq w2 = 0) || decide (hi ≤ 1 - 39 / 10000 ∨ 1 + 39 / 10000 ≤ lo)) &&
    decide (c * 2 ^ 200 = ((c * 2 ^ 200).num : ℚ)) && cenOK 1 9 n (c * 2 ^ 200).num 200 0

theorem tl_ok : ((List.range 64).all fun i => tlOK (tlT.getD i (0, 0, 0)).1 (tlT.getD i (0, 0, 0)).2.1 (tlT.getD i (0, 0, 0)).2.2 (tlC + i * 2 ^ 46) (tlC + (i + 1) * 2 ^ 46)) = true := by decide +kernel

/-- The three doubles of row `i`. -/
def tlV (i : ℕ) : Binary64 := SL.word (tlT.getD i (0, 0, 0)).1
def tlH (i : ℕ) : Binary64 := SL.word (tlT.getD i (0, 0, 0)).2.1
def tlL (i : ℕ) : Binary64 := SL.word (tlT.getD i (0, 0, 0)).2.2

private theorem row_of {w0 w1 w2 W1 W2 : ℕ} (h : tlOK w0 w1 w2 W1 W2 = true) :
    Fin64 (SL.word w0) ∧ Fin64 (SL.word w1) ∧ Fin64 (SL.word w2) ∧ (∃ n : ℕ, 0 < n ∧ val (SL.word w0) = n / 512) ∧ 7 / 10 ≤ val (SL.word w0) ∧ val (SL.word w0) ≤ 3 / 2 ∧
      |1 - val (SL.word w0)| ≤ 42 / 100 ∧ |val (SL.word w1)| ≤ 1 / 8 ∧ |val (SL.word w2)| ≤ 1 / 2 ^ 57 ∧
      |(1 - val (SL.word w0) + Real.log (val (SL.word w0))) - (val (SL.word w1) + val (SL.word w2))| ≤ 1 / 2 ^ 108 ∧
      ∀ l : ℝ, (dq (W1) : ℝ) - 1 / 2 ^ 40 ≤ l → l ≤ (dq (W2) : ℝ) + 1 / 2 ^ 40 →
        |val (SL.word w0) * l - 1| ≤ 85 / 10000 ∧ 69 / 100 ≤ l ∧ l ≤ 143 / 100 ∧
          (val (SL.word w0) = 1 ∧ val (SL.word w1) = 0 ∧ val (SL.word w2) = 0 ∨ 38 / 10000 ≤ |l - 1|) := by
  unfold tlOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f0, f1⟩, f2⟩, -⟩, -⟩, hv⟩, h0, h1⟩, h2⟩, h3, h4⟩, l1, l2, l3⟩, r1, r2⟩, hc⟩, hq⟩, hL⟩ := h
  obtain ⟨F0, V0⟩ := of_decodes (decodes_dq f0)
  obtain ⟨F1, V1⟩ := of_decodes (decodes_dq f1)
  obtain ⟨F2, V2⟩ := of_decodes (decodes_dq f2)
  have L := cenOK_spec hL
  generalize dq W1 = lo at *
  generalize dq W2 = hi' at *
  change Fin64 (SL.word w0) at F0
  change val (SL.word w0) = _ at V0
  change Fin64 (SL.word w1) at F1
  change val (SL.word w1) = _ at V1
  change Fin64 (SL.word w2) at F2
  change val (SL.word w2) = _ at V2
  rw [V0, V1, V2]
  generalize ((dq w0) * 512).num.toNat = n at *
  have cst : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => Rat.cast_le.2 h
  have h0' := cst h0
  have h1' := cst h1
  have h2' := cst h2
  have h3' := cst h3
  have h4' := cst h4
  have l1' := cst l1
  have l2' : (lo : ℝ) < hi' := Rat.cast_lt.2 l2
  have l3' := cst l3
  have r1' := cst r1
  have r2' := cst r2
  have hv' : ((dq w0 : ℚ) : ℝ) = n / 512 := by have := congrArg (Rat.cast (K := ℝ)) hv; push_cast at this; exact this
  have hq' := congrArg (Rat.cast (K := ℝ)) hq
  push_cast at h0' h1' h2' h3' h4' l1' l3' r1' r2' hq' L
  refine ⟨F0, F1, F2, ⟨n, ?_, hv'⟩, by linarith only [h0'], by linarith only [h1'], h2', h3', h4', ?_, fun l b1 b2 => ?_⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; rw [h] at hv'; norm_num at hv'; rw [hv'] at h0'; norm_num at h0'
    · exact h
  · rw [← hq', show ((n : ℝ) / 2 ^ 9) = (dq w0 : ℝ) by rw [hv']; norm_num] at L
    refine (le_of_eq ?_).trans L
    congr 1
    rw [mul_div_assoc, div_self (by positivity)]; ring
  · have p0 : (0 : ℝ) ≤ dq w0 := by linarith only [h0']
    obtain ⟨a1, a2⟩ := abs_le.1 r1'
    obtain ⟨a3, a4⟩ := abs_le.1 r2'
    have m1 := mul_le_mul_of_nonneg_left b1 p0
    have m2 := mul_le_mul_of_nonneg_left b2 p0
    refine ⟨abs_le.2 ⟨by linarith only [m1, a1, h1'], by linarith only [m2, a4, h1']⟩, by linarith only [b1, l1'], by linarith only [b2, l3'], ?_⟩
    rcases hc with ⟨c1, c2, c3⟩ | hc
    · left; rw [c1, c2, c3]; norm_num
    · right
      rcases hc with hc | hc
      · have := cst hc; push_cast at this
        rw [abs_sub_comm]; exact le_trans (by linarith only [this, b2]) (le_abs_self _)
      · have := cst hc; push_cast at this
        exact le_trans (by linarith only [this, b1]) (le_abs_self _)

/-- What a row gives, for every `λ` within `2^-40` of its cell. -/
theorem tl_row {i : ℕ} (hi : i < 64) :
    Fin64 (tlV i) ∧ Fin64 (tlH i) ∧ Fin64 (tlL i) ∧ (∃ n : ℕ, 0 < n ∧ val (tlV i) = n / 512) ∧ 7 / 10 ≤ val (tlV i) ∧ val (tlV i) ≤ 3 / 2 ∧
      |1 - val (tlV i)| ≤ 42 / 100 ∧ |val (tlH i)| ≤ 1 / 8 ∧ |val (tlL i)| ≤ 1 / 2 ^ 57 ∧
      |(1 - val (tlV i) + Real.log (val (tlV i))) - (val (tlH i) + val (tlL i))| ≤ 1 / 2 ^ 108 ∧
      ∀ l : ℝ, (dq (tlC + i * 2 ^ 46) : ℝ) - 1 / 2 ^ 40 ≤ l → l ≤ (dq (tlC + (i + 1) * 2 ^ 46) : ℝ) + 1 / 2 ^ 40 →
        |val (tlV i) * l - 1| ≤ 85 / 10000 ∧ 69 / 100 ≤ l ∧ l ≤ 143 / 100 ∧
          (val (tlV i) = 1 ∧ val (tlH i) = 0 ∧ val (tlL i) = 0 ∨ 38 / 10000 ≤ |l - 1|) :=
  row_of (List.all_eq_true.1 tl_ok i (List.mem_range.2 hi))

end Mathri.Special.GammaInc
