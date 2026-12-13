/-
What the direct checks of `Mathri.Pi.F32.CR.PiCell` say about real numbers.

* `GoodV`: the claim of `Mathri.TMD.PifTMD` for the value `V` of `sinpi` or `cospi`, which holds
  for `-V` when it holds for `V` (`GoodV.neg`).
* `pcell_val`: the value of a cell's function at its input, through its argument `t`.
* `hard_pcell`: a hard case rounds to its listed word.
-/
module

public import Mathri.Pi.F32.CR.PiCell
public import Mathri.Pi.F32.CR.PiEncReal
public import Mathri.Log.F32.CR.TMDCell

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ round_cell)

/-- The claim of `Mathri.TMD.PifTMD` for `sinpi` or `cospi`, of the value `V`. -/
def GoodV (V : ℝ) : Prop :=
  Model.roundAt fmt (V - (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190)) =
    Model.roundAt fmt (V + (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190))

theorem GoodV.neg {V : ℝ} (h : GoodV V) : GoodV (-V) := by
  unfold GoodV at h ⊢
  rw [abs_neg, show -V - (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190) =
      -(V + (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190)) by ring,
    show -V + (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190) = -(V - (25 / 2 ^ 54 * |V| + 1 / 2 ^ 190)) by ring,
    Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

theorem goodV_sin (A : ℝ) :
    GoodV (sin (π * A)) ↔ Model.roundAt fmt (pifR .sin A - pifB .sin A) =
      Model.roundAt fmt (pifR .sin A + pifB .sin A) := Iff.rfl

theorem goodV_cos (A : ℝ) :
    GoodV (cos (π * A)) ↔ Model.roundAt fmt (pifR .cos A - pifB .cos A) =
      Model.roundAt fmt (pifR .cos A + pifB .cos A) := Iff.rfl

/-- **The value of a passing cell**, through its argument `t = n·2^-s`. -/
private theorem pcell_val {fn : PiFn} (hfn : fn = .sin ∨ fn = .cos) {c : PCell} (h : pcellOK fn c = true) :
    pifR fn (((wordQ c.w).1 : ℝ) / (wordQ c.w).2) = (if c.mode = 2 then -1 else 1) *
      (if pcos fn c.mode then cos (π * (c.n / 2 ^ c.s)) else sin (π * (c.n / 2 ^ c.s))) := by
  unfold pcellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hxd⟩, hm2⟩, hsin⟩, hcos⟩, hp⟩, -⟩, -⟩ := h
  generalize wordQ c.w = p at hxd hp ⊢
  obtain ⟨xn, xd⟩ := p
  simp only at hxd hp ⊢
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hs : (0 : ℝ) < 2 ^ c.s := by positivity
  generalize c.n = n at hp ⊢
  generalize c.s = s at hp hs ⊢
  rcases (by omega : c.mode = 0 ∨ c.mode = 1 ∨ c.mode = 2) with hm | hm | hm <;>
    rw [hm] at hp hsin hcos ⊢
  · simp only [pargOK, beq_iff_eq] at hp
    have e : (xn : ℝ) / xd = n / 2 ^ s := by
      rw [div_eq_div_iff hxd'.ne' hs.ne']; exact_mod_cast hp
    rcases hfn with rfl | rfl <;> simp [pifR, pcos, e]
  · have hf : fn = .sin := by
      rcases hfn with h | h
      · exact h
      · exact absurd rfl (hcos.resolve_left (by simp [h]))
    subst hf
    simp only [pargOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hp
    obtain ⟨hle, hp⟩ := hp
    have e : π * ((xn : ℝ) / xd) = π - π * (n / 2 ^ s) := by
      have : (n : ℝ) * xd = ((xd : ℝ) - xn) * 2 ^ s := by
        rw [← Nat.cast_sub hle]; exact_mod_cast hp
      field_simp; linarith only [this]
    simp [pifR, pcos, e, sin_pi_sub]
  · have hf : fn = .cos := by
      rcases hfn with h | h
      · exact absurd (hsin.resolve_left (by simp [h])) (by norm_num)
      · exact h
    subst hf
    simp only [pargOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hp
    obtain ⟨hle, hp⟩ := hp
    have e : π * ((xn : ℝ) / xd) = π * (n / 2 ^ s) + π / 2 := by
      have : 2 * (n : ℝ) * xd = (2 * (xn : ℝ) - xd) * 2 ^ s := by
        rw [show (2 : ℝ) * xn = ((2 * xn : ℕ) : ℝ) by push_cast; ring, ← Nat.cast_sub hle]
        exact_mod_cast hp
      field_simp; linarith only [this]
    simp [pifR, pcos, e, cos_add_pi_div_two]

/-- **A passing cell**: the function at the cell's input lies strictly between the midpoints
around `±Ng·2^(kk-47)`, `-` for mode 2. -/
private theorem pcell_between {fn : PiFn} {c : PCell} (h : pcellOK fn c = true) :
    let g : ℝ := if pcos fn c.mode then cos (π * (c.n / 2 ^ c.s)) else sin (π * (c.n / 2 ^ c.s))
    (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < g ∧ g < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
  intro g
  unfold pcellOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hq⟩, hc⟩ := h
  obtain ⟨c1, c2, s1, s2⟩ := trigPiQ_sound hq
  have key : ∀ {lo hi : ℕ} {v : ℝ}, (lo : ℝ) ≤ 2 ^ 96 * v → 2 ^ 96 * v ≤ hi →
      cellLo c.Ng c.kk * 2 ^ 48 < lo → hi < cellHi c.Ng c.kk * 2 ^ 48 →
      (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < v ∧ v < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
    intro lo hi v h1 h2 h3 h4
    have h3' : (cellLo c.Ng c.kk : ℝ) * 2 ^ 48 < lo := by exact_mod_cast h3
    have h4' : (hi : ℝ) < cellHi c.Ng c.kk * 2 ^ 48 := by exact_mod_cast h4
    constructor
    · rw [div_lt_iff₀ (by positivity)]; nlinarith only [h1, h3']
    · rw [lt_div_iff₀ (by positivity)]; nlinarith only [h2, h4']
  simp only [g]
  split_ifs at hc ⊢ with hp
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    exact key c1 c2 hc.1 hc.2
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    exact key s1 s2 hc.1 hc.2

/-- **A hard case**, checked directly: `RN(f(a))` is the listed word. -/
theorem hard_pcell {fn : PiFn} (hfn : fn = .sin ∨ fn = .cos) {hard : List (ℕ × ℕ)} {c : PCell}
    (h : hardPCellOK fn hard c = true) {y : ℕ} (hy : hard.lookup c.w = some y) :
    Model.roundAt fmt (pifR fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  simp only [hardPCellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨-, hw⟩, hc⟩, hl⟩, hd⟩ := h
  have hy' : y = cellWord (c.mode == 2) c.Ng c.kk := Option.some.inj (hy.symm.trans hl)
  have hf : 2 ^ 23 ≤ c.Ng ∧ c.Ng < 2 ^ 24 ∧ 1 ≤ c.kk := by
    unfold pcellOK at hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    exact ⟨h1, h2, h3⟩
  obtain ⟨hs1, hs2⟩ := pcell_between hc
  have hv := (Mathri.F32.of_decodes hw).2
  push_cast at hv
  rw [hv, pcell_val hfn hc, hy', (Mathri.F32.of_decodes hd).2]
  unfold cellQ
  by_cases hm : c.mode = 2
  · simp only [hm, ↓reduceIte, beq_self_eq_true, neg_mul, one_mul, Model.roundAt_neg_nearest]
    rw [hm] at hs1 hs2
    rw [round_cell hf.1 hf.2.1 hf.2.2 hs1 hs2]
    push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring
  · have hb : (c.mode == 2) = false := by simpa using hm
    simp only [hm, hb, ↓reduceIte, Bool.false_eq_true, one_mul]
    rw [round_cell hf.1 hf.2.1 hf.2.2 hs1 hs2]
    push_cast; rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

end Mathri.Pi.F32.CR
