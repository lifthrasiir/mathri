/-
The binary64 `log1p` on the kernel of the fast paths of the correctly rounded logarithms
(`Mathri.Log1p.F64.DDFn`, `Mathri.Log1p.F64.DDMid`): each program keeps its promise, given a slow path that
does, for an instance of the kernel (`Mathri.Log1p.LpInst`, `Mathri.Log1p.DmInst`; without FMA
`Mathri.Log1p.LnInst`). `cr_of`, `pn_of` and `in_of`: any program `main` on the domain, another one elsewhere.
-/
module

public import Mathri.Log1p.F64.DDMid
public import Mathri.Log1p.F64.NoFma.Mid
public import Mathri.Log1p.F64.NoFma.Spec
public import Mathri.Log1p.Spec
import Mathri.Log1p.F64.CR.Spec
import Mathri.Log1p.F64.IN.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- **`cr`**, from a correctly rounded program outside the domain. -/
theorem cr_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x7fa0000000000000)
    {f g r main : Binary64 → Binary64} (hr : ∀ x, f x = if lpDom lo x then main x else r x)
    (hm : ∀ x, lpDom lo x → (Fin64 (g x) ∧ val (g x) = Model.roundAt fmt (Real.log (1 + val x) / 1)) →
      Fin64 (main x) ∧ val (main x) = Model.roundAt fmt (Real.log (1 + val x) / 1))
    (hg : Log1pSpec64CR g) (hr0 : Log1pSpec64CR r) : Log1pSpec64CR f := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = r x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hr0
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd (by rw [div_one]; exact hg.1 x hx h1)
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

/-- **A tier outside the domain**: `t` on the tiny inputs, in front of a faithful program. -/
theorem tiny_of {e : Bool} {k : TinyK} {P : LFWords} {g : Binary64 → Binary64} {p q : ℤ} (hp : q ≤ p)
    (ht : ∀ x, lpTiny (lpTinyW e k) x → Fin64 (lpTinyF e k P x) ∧ |val (lpTinyF e k P x) - Real.log (1 + val x) / 1| ≤ 2 ^ p * ulp (Real.log (1 + val x) / 1))
    (h2 : ∀ x, Fin64 x → val x = 0 → lpTinyF e k P x = x) (hg : Log1pSpec64 g q) :
    Log1pSpec64 (fun x => lpRest1 e k P x (g x)) p := by
  have hw := fun x => lpTinyW_lt (e := e) (k := k) (x := x)
  have no : ∀ {α : Type} (x : Binary64) {a b : α}, ¬ (Fin64 x ∧ -1 < val x) →
      (if lpTiny (lpTinyW e k) x then a else b) = b := fun x a b h => ite_eq_right fun ht => by
    obtain ⟨fx, hx⟩ := hw x ht
    exact h ⟨fx, (abs_lt.1 hx).1⟩
  have m1 : ¬ -1 < val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) := by
    rw [(of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2]; norm_num
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩ <;> dsimp only [lpRest1]
  · split_ifs with h
    · have k := ht x h; rw [div_one] at k; exact k
    · obtain ⟨f, b⟩ := hs x hx h1
      exact ⟨f, b.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _)))⟩
  · rw [no _ fun h => absurd h.1 (by decide)]; exact hinf
  · rw [no _ fun h => m1 h.2]; exact hm1
  · rw [no x fun h => hx ⟨h.1, h.2.le⟩]; exact hnan x hx hi
  · split_ifs with h
    · exact h2 x hx h0
    · exact hz x hx h0

/-- **A tier outside the domain.** -/
theorem rest_of {k : TinyK} {P : LFWords} (hP : TinyOK true P 1) {N : ℤ} (hN0 : 0 ≤ N)
    (hN : true = false ∧ k = .sum → 2 ≤ N) (hz : lpZeroOK true k P = true) {g : Binary64 → Binary64}
    (hg : Log1pSpec64 g 0) : Log1pSpec64 (fun x => lpRestP true k P x (g x)) N := by
  simp only [lpZeroOK, Bool.and_eq_true] at hz
  have h1 : ∀ {f : Binary64 → Binary64} {q : ℤ}, q ≤ N → Log1pSpec64 f q →
      Log1pSpec64 (fun x => lpRest1 true .prod P x (f x)) N := fun hq hf =>
    tiny_of hq (fun x h => lpTiny_tier hP hN0 (fun h => absurd h.2 (by decide)) h)
      (fun x fx h0 => lpZero_spec hz.1 fx h0) hf
  have h2 : Log1pSpec64 (fun x => lpRest1 true k P x (g x)) N :=
    tiny_of hN0 (fun x h => lpTiny_tier hP hN0 hN h) (fun x fx h0 => lpZero_spec hz.2 fx h0) hg
  cases k
  · exact h1 le_rfl h2
  · exact h1 le_rfl h2
  · exact h2

/-- **`cr` outside the domain**: `x` itself below `2^-54`. -/
theorem tiny_cr (nf : Bool) (P : LFWords) {g : Binary64 → Binary64} (hg : Log1pSpec64CR g) :
    Log1pSpec64CR (fun x => lpRestCr true nf P x (g x)) := by
  have hw : ∀ x, lpTiny 0x3c90000000000000#64 x → Fin64 x ∧ |val x| ≤ 1 / 2 ^ 54 := fun x h =>
    lpTiny_spec (by decide) (by decide) wa_t54 h
  have no : ∀ {α : Type} (x : Binary64) {a b : α}, ¬ (Fin64 x ∧ -1 < val x) →
      (if lpTiny 0x3c90000000000000#64 x then a else b) = b := fun x a b h => ite_eq_right fun ht => by
    obtain ⟨fx, hx⟩ := hw x ht
    exact h ⟨fx, by have := (abs_le.1 hx).1; linarith only [this]⟩
  have m1 : ¬ -1 < val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) := by
    rw [(of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2]; norm_num
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  simp only [lpRestCr, ↓reduceIte]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · split_ifs with h
    · exact ⟨hx, (lpCR_tiny hx (hw x h).2).symm⟩
    · exact hs x hx h1
  · rw [no _ fun h => absurd h.1 (by decide)]; exact hinf
  · rw [no _ fun h => m1 h.2]; exact hm1
  · rw [no x fun h => hx ⟨h.1, h.2.le⟩]; exact hnan x hx hi
  · split_ifs with h
    · rfl
    · exact hz x hx h0

/-- **`in` outside the domain**: `x` and its neighbour toward `-∞` below `2^-54`. -/
theorem tiny_in (nf : Bool) (P : LFWords) {g : Binary64 → Binary64 × Binary64} (hg : Log1pSpec64In g) :
    Log1pSpec64In (fun x => lpRestIn true nf P x (g x)) := by
  have hw : ∀ x, lpTiny 0x3c90000000000000#64 x → Fin64 x ∧ |val x| ≤ 1 / 2 ^ 54 := fun x h =>
    lpTiny_spec (by decide) (by decide) wa_t54 h
  have hb : ∀ x, lpTiny 0x3c90000000000000#64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by
    intro x h
    unfold lpTiny at h
    rwa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
  have no : ∀ {α : Type} (x : Binary64) {a b : α}, ¬ (Fin64 x ∧ -1 < val x) →
      (if lpTiny 0x3c90000000000000#64 x then a else b) = b := fun x a b h => ite_eq_right fun ht => by
    obtain ⟨fx, hx⟩ := hw x ht
    exact h ⟨fx, by have := (abs_le.1 hx).1; linarith only [this]⟩
  have m1 : ¬ -1 < val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) := by
    rw [(of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2]; norm_num
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  simp only [lpRestIn, ↓reduceIte]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · split_ifs with h
    · exact (lpIn_tiny hx (hb x h)).2
    · exact hs x hx h1
  · rw [no _ fun h => absurd h.1 (by decide)]; exact hinf
  · rw [no _ fun h => m1 h.2]; exact hm1
  · rw [no x fun h => hx ⟨h.1, h.2.le⟩]; exact hnan x hx hi
  · split_ifs with h
    · exact (lpIn_tiny hx (hb x h)).1 h0
    · exact hz x hx h0

/-- **A tier**, from another program that keeps it outside the domain. -/
theorem pn_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x7fa0000000000000)
    {f g main : Binary64 → Binary64} {p : ℤ} (hr : ∀ x, f x = if lpDom lo x then main x else g x)
    (hm : ∀ x, lpDom lo x → Fin64 (main x) ∧ |val (main x) - Real.log (1 + val x) / 1| ≤
      2 ^ p * ulp (Real.log (1 + val x) / 1))
    (hg : Log1pSpec64 g p) : Log1pSpec64 f p := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = g x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hg
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

/-- **`in`**, from a strict enclosure outside the domain. -/
theorem in_of {lo : BitVec 64} (h0 : 0x3e50000000000000 ≤ lo.toNat) (h1 : lo.toNat < 0x7fa0000000000000)
    {f g r : Binary64 → Binary64 × Binary64} {main : Binary64 → Binary64 × Binary64 → Binary64 × Binary64}
    (hr : ∀ x, f x = if lpDom lo x then main x (g x) else r x)
    (hm : ∀ x, lpDom lo x → EnclX (g x).1 (g x).2 (Real.log (1 + val x) / 1) →
      EnclX (main x (g x)).1 (main x (g x)).2 (Real.log (1 + val x) / 1))
    (hg : Log1pSpec64In g) (hr0 : Log1pSpec64In r) : Log1pSpec64In f := by
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) →
      f x = r x := fun x h => by
    rw [hr, ite_eq_right (lpDom_off h0 h1 h)]
  obtain ⟨hs, hinf, hm1, hnan, hz⟩ := hr0
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [hr]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd]
      have k := hm x hd (by rw [div_one]; exact hg.1 x hx h1)
      rw [div_one] at k
      exact k
    · rw [ite_eq_right hd]
      exact hs x hx h1
  · rw [off inf64 (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hr, ite_eq_right (lpDom_m1 lo)]; exact hm1
  · rw [off x (fun h => hx ⟨h.1, h.2.1.le⟩)]; exact hnan x hx hi
  · rw [off x (fun h => h.2.2 h0)]; exact hz x hx h0

/-- **`cr`**: the rounding test in front of a correctly rounded slow path. -/
theorem crProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst true P 1 lo) {g : Fn1D}
    (hg : Log1pSpec64CR g.run) (cold name : String) :
    Log1pSpec64CR (ddCrFn true P lo g cold name).run :=
  cr_of hI.lo_le' hI.lo_lt (f := (ddCrFn true P lo g cold name).run) (g := g.run) (r := fun x => lpRestCr true false P x (g.run x))
    (main := fun x => lpCr true P x (g.run x))
    (ddCrFn_run true P lo g cold name) (fun _ hd hs => lpCr_spec hI hd hs) hg (tiny_cr false P hg)

/-- **`cr`** without FMA. -/
theorem crProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst true P W 1 lo) {g : Fn1D}
    (hg : Log1pSpec64CR g.run) (cold name : String) :
    Log1pSpec64CR (dnCrFn true P W lo g cold name).run :=
  cr_of hI.lo_le' hI.lo_lt (f := (dnCrFn true P W lo g cold name).run) (g := g.run) (r := fun x => lpRestCr true true P x (g.run x))
    (main := fun x => lnCr true P W x (g.run x))
    (dnCrFn_run true P W lo g cold name) (fun _ hd hs => lnCr_spec hI hd hs) hg (tiny_cr true P hg)

/-- **`p0`**: `h + l`, and a faithful program outside the domain. -/
theorem p0Prog_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst true P 1 lo) {g : Fn1D}
    (hg : Log1pSpec64 g.run 0) (hz : lpZeroOK true .fma P = true) (cold name : String) :
    Log1pSpec64 (ddP0Fn true P lo g cold name).run 0 :=
  pn_of hI.lo_le' hI.lo_lt (f := (ddP0Fn true P lo g cold name).run) (g := fun x => lpRestP true .fma P x (g.run x))
    (main := fun x => (lpHL true P x).1 + (lpHL true P x).2)
    (ddP0Fn_run true P lo g cold name)
    (fun _ hd => by rw [zpow_zero, one_mul]; exact lpP0_spec hI hd)
    (rest_of hI.tiny le_rfl (fun h => absurd h.2 (by decide)) hz hg)

/-- **`p0`** without FMA. -/
theorem p0ProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst true P W 1 lo) {g : Fn1D}
    (hg : Log1pSpec64 g.run 0) (hz : lpZeroOK true .prod P = true) (cold name : String) :
    Log1pSpec64 (dnP0Fn true P W lo g cold name).run 0 :=
  pn_of hI.lo_le' hI.lo_lt (f := (dnP0Fn true P W lo g cold name).run) (g := fun x => lpRestP true .prod P x (g.run x))
    (main := fun x => (lnHL true P W x).1 + (lnHL true P W x).2)
    (dnP0Fn_run true P W lo g cold name)
    (fun _ hd => by rw [zpow_zero, one_mul]; exact lnP0_spec hI hd)
    (rest_of hI.tiny le_rfl (fun h => absurd h.2 (by decide)) hz hg)

/-- **`in`**: the neighbour test in front of a strict enclosure. -/
theorem inProg_spec {P : LFWords} {lo : BitVec 64} (hI : LpInst true P 1 lo) {g : Fn1DI}
    (hg : Log1pSpec64In g.run) (cold name : String) :
    Log1pSpec64In (ddInFn true P lo g cold name).run :=
  in_of hI.lo_le' hI.lo_lt (f := (ddInFn true P lo g cold name).run) (g := g.run) (r := fun x => lpRestIn true false P x (g.run x))
    (main := lpIn true P)
    (ddInFn_run true P lo g cold name) (fun _ hd hs => lpIn_spec hI hd hs) hg (tiny_in false P hg)

/-- **`in`** without FMA. -/
theorem inProgN_spec {P : LFWords} {W : LNWords} {lo : BitVec 64} (hI : LnInst true P W 1 lo) {g : Fn1DI}
    (hg : Log1pSpec64In g.run) (cold name : String) :
    Log1pSpec64In (dnInFn true P W lo g cold name).run :=
  in_of hI.lo_le' hI.lo_lt (f := (dnInFn true P W lo g cold name).run) (g := g.run) (r := fun x => lpRestIn true true P x (g.run x))
    (main := lnIn true P W)
    (dnInFn_run true P W lo g cold name) (fun _ hd hs => lnIn_spec hI hd hs) hg (tiny_in true P hg)

/-- **A middle tier**, and a faithful program outside the domain. -/
theorem midProg_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ} (hI : DmInst true q4 P 1 lo 1 N)
    {g : Fn1D} (hg : Log1pSpec64 g.run 0) (hz : lpZeroOK true .fma P = true) (cold name : String) :
    Log1pSpec64 (ddMidFn true q4 P lo g cold name).run N :=
  pn_of hI.lo_le hI.lo_lt (f := (ddMidFn true q4 P lo g cold name).run) (g := fun x => lpRestP true .fma P x (g.run x))
    (main := fun x => dmMain true q4 P (lpOnePlusQ x).1 (lpOnePlusQ x).2)
    (ddMidFn_run true q4 P lo g cold name) (fun _ hd => dmMain_spec hI hd)
    (rest_of hI.tiny (Int.natCast_nonneg _) (fun h => absurd h.2 (by decide)) hz hg)

/-- **A middle tier** without FMA. -/
theorem midProgN_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℕ}
    (hI : DmInst true q4 P 1 lo 1 N) {g : Fn1D} (hg : Log1pSpec64 g.run 0) (hz : lpZeroOK true .sum P = true) (cold name : String) :
    Log1pSpec64 (dnMidFn true q4 P lo g cold name).run N :=
  pn_of hI.lo_le hI.lo_lt (f := (dnMidFn true q4 P lo g cold name).run) (g := fun x => lpRestP true .sum P x (g.run x))
    (main := fun x => dmMainN true q4 P (lpOnePlusQ x).1 (lpOnePlusQ x).2)
    (dnMidFn_run true q4 P lo g cold name) (fun _ hd => dmMainN_spec hI hd)
    (rest_of hI.tiny (Int.natCast_nonneg _) (fun h => absurd h.1 (by decide)) hz hg)

end Mathri.Log1p
