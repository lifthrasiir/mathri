/-
The binary64 `exp10_in` of `Mathri.Exp10.F64.IN.Fn` against its promise (`Exp10Spec64In`), from
the promises of its kernel (`E10KerGood`, that of `p0`) and of its accurate path
(`E10InAccSpec`), under the strict axiom `Mathri.TMD.exp10_in_tmd`.

The shell gives `[MAX, +∞]`, `[+0, 2^-1074]` and `endsF(1, x)` (`Mathri.Exp10.F64.IN.Shell`). On
the main path the integers `1 … 22` give `[10^x, 10^x]` (`exact_enclX`); the other inputs from `1`
to `22` take the accurate path, the rest `exp2_in`'s main path on `x·log2 10`
(`Mathri.Exp2.e64InMainG_spec`). Its ends are strict (`Mathri.F64.EnclX`) since `10^x` is no
binary64 there (`e10_ne`): the axiom keeps every binary64 `2^-118·10^x` away, but at its three
listed inputs, where it places `10^x` between a binary64 and the next one.
-/
module

public import Mathri.Exp10.F64.IN.Shell
public import Mathri.Exp10.F64.IN.TMD
public import Mathri.Exp10.Spec
import Mathri.F64.Bits
import Mathri.F64.Ends
import Mathri.F64.EndsX
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The exact cases -/

/-- `exactM` either hits an entry or returns `r`. -/
theorem exactM_spec (l : List (ℕ × ℕ × ℕ)) (u : BitVec 64) (r : Binary64 × BitVec 64) :
    (∃ p ∈ l, u = BitVec.ofNat 64 p.2.1 ∧ exactM l u r = (d64 p.2.2, 0#64)) ∨
      ((∀ p ∈ l, u ≠ BitVec.ofNat 64 p.2.1) ∧ exactM l u r = r) := by
  induction l with
  | nil => right; exact ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons p t ih =>
    obtain ⟨n, a, b⟩ := p
    by_cases h : u = BitVec.ofNat 64 a
    · left; exact ⟨(n, a, b), List.mem_cons_self, h, by simp only [exactM, h, ite_true]⟩
    · rcases ih with ⟨q, hq, hu, he⟩ | ⟨hn, he⟩
      · left; exact ⟨q, List.mem_cons_of_mem _ hq, hu, by simp only [exactM, h, ite_false, he]⟩
      · right
        refine ⟨fun q hq => ?_, by simp only [exactM, h, ite_false, he]⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h
        · exact hn q hq

/-- The entries decode as `n` and `10^n`. -/
private def e10ExOK : Bool :=
  e10Ex64.all fun p => decide (p.2.1 < 2 ^ 64) && decodes p.2.1 (p.1 : ℚ) && decodes p.2.2 (10 ^ p.1 : ℚ)

private theorem e10ExOK_eq : e10ExOK = true := by decide +kernel

private theorem ex_range : e10Ex64.all (fun p => decide ((BitVec.ofNat 64 p.2.1 - wEx1).toNat < wExSpan.toNat)) =
    true := by decide

private theorem ex_words : e10Ex64.map (·.2.1) = Mathri.TMD.exp10Exact64 := by decide

/-- The word of `x` is that of an entry. -/
private theorem word_eq_of {x : Binary64} {a : ℕ} (ha : a < 2 ^ 64)
    (hu : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 a) :
    ExecFloat.Binary.toNatBits x = a := by
  have hw := toNatBits_lt64 x
  have := congrArg BitVec.toNat hu
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha] at this
  exact this

/-- **`[10^n, 10^n]` encloses `10^x` strictly at the integers.** -/
theorem exact_enclX {x : Binary64} {p : ℕ × ℕ × ℕ} (hp : p ∈ e10Ex64)
    (hu : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 p.2.1) :
    EnclX (endsF (d64 p.2.2) 0#64).1 (endsF (d64 p.2.2) 0#64).2 ((10 : ℝ) ^ val x) := by
  have hok := List.all_eq_true.1 e10ExOK_eq p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨ha, hda⟩, hdb⟩ := hok
  obtain ⟨-, va⟩ := of_decodes hda
  obtain ⟨fb, vb⟩ := of_decodes hdb
  have hx : x = d64 p.2.1 := by
    rw [← word_eq_of ha hu]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  have he : (10 : ℝ) ^ val x = val (d64 p.2.2) := by
    rw [hx, va, vb]; push_cast; exact Real.rpow_natCast 10 p.1
  rw [he]
  have hb : (1 : ℝ) ≤ val (d64 p.2.2) := by
    rw [vb]; push_cast; exact one_le_pow₀ (by norm_num)
  refine enclX_gap fb (by linarith only [hb]) ⟨fun _ => sub_self _, fun h => absurd (by decide) h,
    fun h => absurd (by decide) h⟩ (fun z _ => ⟨fun h => h.le, fun h => h.le⟩) ?_
    (fun h => absurd rfl h)
  rw [abs_of_pos (by linarith only [hb])]
  refine le_trans ?_ hb
  rw [zpow_neg]
  exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by norm_num))

/-- No exact case: a word that no entry has. -/
private theorem not_exact_of {x : Binary64}
    (hn : ∀ p ∈ e10Ex64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 64 p.2.1) :
    Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false := by
  rw [Bool.eq_false_iff, ← ex_words]
  intro h
  obtain ⟨p, hp, he⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
  exact hn p hp (by rw [he])

/-- No exact case outside the guard. -/
private theorem not_exact_guard {x : Binary64}
    (hg : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wEx1).toNat < wExSpan.toNat) :
    ∀ p ∈ e10Ex64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 64 p.2.1 := by
  intro p hp he
  have := List.all_eq_true.1 ex_range p hp
  rw [decide_eq_true_eq, ← he] at this
  exact hg this

/-! ## No binary64 at `10^x` -/

/-- The binary64 `c` of a listed input: finite and at least `2^E`. -/
theorem hard_c {p : ℕ × ℕ × ℤ} (hp : p ∈ Mathri.TMD.exp10InHard) :
    Fin64 (d64 p.2.1) ∧ (2 : ℝ) ^ p.2.2 ≤ val (d64 p.2.1) := by
  simp only [Mathri.TMD.exp10InHard, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨f, v⟩ := of_decodes (w := 0x40071ce472eb84c7) (q := 0x171ce472eb84c7 / 2 ^ 51)
      (by decide +kernel)
    exact ⟨f, by rw [v]; push_cast; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x403ce41d8fa665f9) (q := 0x1ce41d8fa665f9 / 2 ^ 48)
      (by decide +kernel)
    exact ⟨f, by rw [v]; push_cast; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3fd27d838f22d09f) (q := 0x127d838f22d09f / 2 ^ 54)
      (by decide +kernel)
    exact ⟨f, by rw [v]; push_cast; norm_num⟩

/-- **`10^x` is no binary64** in the main path's domain but at the integers `1 … 22`. -/
theorem e10_ne (htmd : Mathri.TMD.Exp10InTMD) {x : Binary64} (hx : Fin64 x)
    (hl : -1074 ≤ val x * (Real.log 10 / Real.log 2)) (hh : val x * (Real.log 10 / Real.log 2) < 1024)
    (ht : 1 / 2 ^ 56 ≤ |val x|)
    (hex : Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false) :
    ∀ z : Binary64, Fin64 z → val z ≠ (10 : ℝ) ^ val x := by
  by_cases hh' : (Mathri.TMD.exp10InHard.map (·.1)).contains (ExecFloat.Binary.toNatBits x) = true
  · obtain ⟨p, hp, he⟩ := List.mem_map.1 (List.contains_iff_mem.1 hh')
    have hx' : x = d64 p.1 := by rw [he]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    obtain ⟨h1, h2⟩ := htmd.2 p hp
    obtain ⟨fc, hE⟩ := hard_c hp
    rw [← hx'] at h1 h2
    exact ne_of_gap (onGrid_val fc) hE h1 h2
  · intro z hz e
    have := htmd.1 x hx hl hh ht hex (by simpa using hh') z hz
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by have := exp10_pos (val x); positivity))

/-! ## The main path -/

/-- What the accurate path of `exp10_in` promises on the main path's domain, but at the integers
`1 … 22`: on the word of `x`, its `c` and its sign word give ends that enclose `10^x`. -/
def E10InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1074 ≤ val x * (Real.log 10 / Real.log 2) →
    val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45 → 1 / 2 ^ 56 ≤ |val x| →
    Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
    Encl (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2
      ((10 : ℝ) ^ val x)

/-- **The main path of `exp10_in` encloses `10^x` strictly**, from `2^-56` up. -/
theorem e10InMain_specX {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : E10KerGood ker)
    (hA : E10InAccSpec acc) (htmd : Mathri.TMD.Exp10InTMD) {x : Binary64} (hx : Fin64 x)
    (hl : -1074 ≤ val x * (Real.log 10 / Real.log 2))
    (hX : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) (ht : 1 / 2 ^ 56 ≤ |val x|) :
    EnclX (endsF (e10InMain ker acc x).1 (e10InMain ker acc x).2).1
      (endsF (e10InMain ker acc x).1 (e10InMain ker acc x).2).2 ((10 : ℝ) ^ val x) := by
  have hv := exp10_ge_min hl
  have hlt : val x * (Real.log 10 / Real.log 2) < 1024 := by linarith only [hX]
  unfold e10InMain
  split_ifs with hg
  · rcases exactM_spec e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) with
      ⟨p, hp, hu, he⟩ | ⟨hn, he⟩
    · rw [he]; exact exact_enclX hp hu
    · rw [he]
      have hne := not_exact_of hn
      exact enclX_of_ne (hA x hx hl hX ht hne) (e10_ne htmd hx hl hlt ht hne) hv
  · have hne := not_exact_of (not_exact_guard hg)
    have hE := e64InMainG_spec (hK x hx (by linarith only [hl]) hlt) hX (wordT_subIn_iff hx ht)
      (by rw [← exp10_eq_two_rpow]; exact hA x hx hl hX ht hne)
    rw [← exp10_eq_two_rpow] at hE
    exact enclX_of_ne hE (e10_ne htmd hx hl hlt ht hne) hv

/-- **`exp10_in` encloses strictly**, around any kernel that meets `E10KerGood` and an accurate
path that meets `E10InAccSpec`, under the strict axiom. -/
theorem e10InFG_spec {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : E10KerGood ker)
    (hA : E10InAccSpec acc) (htmd : Mathri.TMD.Exp10InTMD) : Exp10Spec64In (e10InF ker acc) := by
  obtain ⟨hn, hi, hni⟩ := e64InShellG_special wHiT64 wLoInT (e10InMain ker acc)
  refine ⟨fun x hx => ?_, hn, hi, hni⟩
  unfold e10InF
  rcases e10InShell_fin (e10InMain ker acc) hx with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨hl, hh, ht, he⟩
  · rw [he]; exact encl_maxT h
  · rw [he]; exact encl_minT h
  · rw [he]; exact encl_tinyT hx h
  · rw [he]; exact e10InMain_specX hK hA htmd hx hl hh ht

/-- **`exp10_in` as a program encloses strictly**, for an accurate path program that computes
`accF`. -/
theorem e10InFn_spec {ker : Ker64} {kerIR : Ker64IR}
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hK : E10KerGood ker) (hk : kerIR.Eval ker) (hacc : AccIR acc accF) (hA : E10InAccSpec accF)
    (htmd : Mathri.TMD.Exp10InTMD) (name : String) : Exp10Spec64In (e10InFn kerIR acc name).run := by
  rw [show (e10InFn kerIR acc name).run = e10InF ker accF from
    funext fun x => e10InFn_run hk hacc name x]
  exact e10InFG_spec hK hA htmd

end Mathri.Exp10
