/-
The promise of the FMA-free binary64 `erfc_in` in the caller's mode (docs/erfc.md): whatever interval version
takes the arguments that `Mathri.Erfc.nfcInFn` leaves, the two together enclose `erfc x` strictly, in every
mode (`Mathri.Erfc.nfcIn_orElse`). No axiom.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Model
public import Mathri.Erfc.F64.AnyMode.NoFma.Check
public import Mathri.Erfc.Spec
import Mathri.Erfc.F64.AnyMode.NoFma.Err
import Mathri.Erfc.F64.IN.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-! ## The sign -/

theorem zs_spec (x : Binary64) {z : Binary64} (fz : Fin64 z) :
    Fin64 (nfcZs x z) ∧
      val (nfcZs x z) = ((if ExecFloat.Binary.toNatBits x < 2 ^ 63 then -1 else 1 : ℚ) : ℝ) * val z := by
  have e : nfcZs x z = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then -z else z := by
    have hx := sp64_sign_mask _ (toNatBits_lt64 x)
    change bits64 x &&& 0x8000000000000000#64 = _ at hx
    unfold nfcZs
    rw [hx]
    split_ifs
    · have h := sp64_sgn z (f64w 0x8000000000000000)
      rw [ite_eq_right (by decide +kernel)] at h
      rw [← h]
      unfold a64Sgn
      rw [show bits64 (f64w 0x8000000000000000) &&& wSgn64 = 0#64 ^^^ 0x8000000000000000#64 by decide +kernel]
    · rw [BitVec.xor_self, BitVec.xor_zero]
      rw [sp64_bits]; exact ExecFloat.Binary.ofNatBits_toNatBits z
  rw [e]
  split_ifs
  · exact ⟨neg_fin fz, by rw [val_neg fz]; push_cast; ring⟩
  · exact ⟨fz, by push_cast; ring⟩

/-! ## The reduction -/

/-- **The reduction** on `[2^-55, 95/16)`, in every mode. -/
theorem nfc_red (m : Mode) {am : BitVec 64} (h1 : riLo ≤ am.toNat) (h2 : am.toNat < wBig64) :
    let a := f64w am.toNat
    let z := sub64M m a (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
    val a = wordAbs am.toNat ∧ 0 ≤ val a ∧
      ∃ j : ℕ, j < 96 ∧ (nfJ am).toNat = j ∧ |val a - j / 16| ≤ 1 / 32 ∧
        Fin64 z ∧ val z = val a - j / 16 ∧ ∃ k : ℤ, val z * 2 ^ 112 = k := by
  intro a z
  by_cases hs : wTiny64 ≤ am.toNat
  · obtain ⟨-, va, lo, -, h⟩ := nf_red m hs h2
    exact ⟨va, le_trans (by positivity) lo, h⟩
  unfold riLo at h1
  unfold wTiny64 at hs
  have hA : ExecFloat.Binary.toNatBits a = am.toNat := toNatBits_ofNatBits64 _ am.isLt
  have fa : Fin64 a := by
    unfold Fin64
    rw [fin_iff_word64, hA]; omega
  have va : val a = wordAbs am.toNat := by
    have hv := val_word fa (by rw [hA]; omega)
    rw [hA] at hv
    rw [hv, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]
  have lo : (1 : ℝ) / 2 ^ 55 ≤ val a := by
    have e : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
    rw [va, ← e]
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]
    · exact (wordAbs_lt (by norm_num) h).le
  have hi : val a < 1 / 2 ^ 30 := by
    have e : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
    rw [va, ← e]
    exact wordAbs_lt (by omega) (by omega)
  have a0 : 0 ≤ val a := le_trans (by positivity) lo
  have j0 : nfJ am = 0#64 := by unfold nfJ; exact ite_eq_left (by unfold nfJ0; omega)
  obtain ⟨fc, -⟩ := of_decodes (w := rwM) (q := 422212465065984) (by decide +kernel)
  change Fin64 (f64w rwM) at fc
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fd, vd⟩ := subM_exact m fc fc (by rw [sub_self, abs_zero]; positivity)
    (by rw [sub_self]; exact onGrid_zero)
  rw [sub_self] at vd
  have ez : z = ExecFloat.Binary.sub a (ExecFloat.Binary.sub (f64w rwM) (f64w rwM) m) m := by
    unfold z; rw [j0, BitVec.zero_add]; rfl
  obtain ⟨fz, vz⟩ := subM_exact m fa fd (by
    rw [vd, sub_zero, abs_of_nonneg a0]
    exact le_trans (le_trans hi.le (by norm_num)) big) (by rw [vd, sub_zero]; exact onGrid_val fa)
  rw [vd, sub_zero, ← ez] at vz
  rw [← ez] at fz
  have vz' : val z = val a - ((0 : ℕ) : ℝ) / 16 := by rw [vz, Nat.cast_zero, zero_div, sub_zero]
  refine ⟨va, a0, 0, by norm_num, by rw [j0]; rfl, ?_, fz, vz', ?_⟩
  · rw [← vz', vz, abs_of_nonneg a0]; exact le_trans hi.le (by norm_num)
  · have g := row_grid (onGrid_val fa) (by
      rw [abs_of_nonneg a0]; exact le_trans (by norm_num) lo) 0
    rw [vz']; exact g

/-! ## The rows -/

/-- The range of the rows. -/
theorem cond_range {x : Binary64} (h : nfcCond x) :
    Fin64 x ∧ val x ≠ 0 ∧ riLo ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat ∧
      (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → |val x| < 65 / 32) := by
  have lo : 2 ^ 52 ≤ riLo := by unfold riLo; norm_num
  have e0 : wordAbs riLo = 1 / 2 ^ 55 := by unfold wordAbs riLo; norm_num
  have eP : wordAbs 0x4000400000000000 = 65 / 32 := by unfold wordAbs; norm_num
  have nz : ∀ {y : ℝ}, 1 / 2 ^ 55 ≤ |y| → y ≠ 0 := fun h e => by rw [e, abs_zero] at h; norm_num at h
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = (absW x).toNat := rfl
  unfold nfcCond at h
  rw [show bits64 x &&& 0x7fffffffffffffff#64 = absW x from rfl] at h
  rcases ec_sign x with ⟨hs, hm, -, -⟩ | ⟨hs, hm, -, -⟩ <;> rw [hm] at h
  · have h' : (absW x - BitVec.ofNat 64 riLo).toNat < 0x4000400000000000 - riLo := h
    obtain ⟨hx, -, -, a0, a1⟩ := row_range (hi := 0x4000400000000000) lo (by unfold riLo; norm_num)
      (by norm_num) h'
    rw [e0] at a0; rw [eP] at a1
    rw [hax]
    rw [BitVec.toNat_sub, show (BitVec.ofNat 64 riLo).toNat = riLo from rfl] at h'
    have := (absW x).isLt
    have eL : riLo = 0x3c80000000000000 := rfl
    have eB : wBig64 = 0x4017c00000000000 := rfl
    refine ⟨hx, nz a0, ?_, ?_, fun _ => a1⟩ <;> omega
  · have h' : (absW x - BitVec.ofNat 64 riLo).toNat < wBig64 - riLo := h
    obtain ⟨hx, -, -, a0, -⟩ := row_range (hi := wBig64) lo (by decide) (by decide) h'
    rw [e0] at a0
    rw [hax]
    rw [BitVec.toNat_sub, show (BitVec.ofNat 64 riLo).toNat = riLo from rfl] at h'
    have := (absW x).isLt
    have eL : riLo = 0x3c80000000000000 := rfl
    have eB : wBig64 = 0x4017c00000000000 := rfl
    refine ⟨hx, nz a0, ?_, ?_, fun c => absurd c (by omega)⟩ <;> omega

theorem erf_bounds (a : ℝ) : |1 - erf a| ≤ 4 ∧ |1 + erf a| ≤ 4 := by
  have h1 := FloatLib.Numerics.erf_lt_one a
  have h2 := FloatLib.Numerics.erf_lt_one (-a)
  rw [erf_neg] at h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-- **The rows' pair** is near `erfc x`. -/
theorem nfcRow_near (m : Mode) {T : List (BitVec 64)} (hT : NfcRowsOK false T) {x : Binary64} (h : nfcCond x) :
    ∃ e B, NearDD (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).2.2
      (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).1
      (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).2.1 (erfc (val x)) e B := by
  obtain ⟨hx, hx0, r1, r2, r3⟩ := cond_range h
  set am := bits64 x &&& 0x7fffffffffffffff#64 with ham
  have hax : am.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  obtain ⟨va, a0, j, hj, hJ, hd, fz, vz, gz⟩ := nfc_red m r1 r2
  have av : val (f64w am.toNat) = |val x| := by
    have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [← hax]; unfold riLo at r1; omega
    rw [va, val_word hx h52, abs_mul, abs_of_pos (wordAbs_pos _), hax]
    split_ifs <;> simp
  have er : (nfJ am).setWidth 32 <<< 4 = BitVec.ofNat 32 j <<< 4 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hJ, BitVec.toNat_ofNat]
  unfold nfcRow
  dsimp only
  rw [er]
  set z := sub64M m (f64w am.toNat) (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
  obtain ⟨fzs, vzs⟩ := zs_spec x fz
  have hz : |val z| ≤ 1 / 32 := by rw [vz]; exact hd
  have eja : (j : ℝ) / 16 + val z = |val x| := by rw [vz, av]; ring
  rcases ec_sign x with ⟨hs, -, hR, -⟩ | ⟨hs, -, hR, -⟩ <;> rw [hR]
  · rw [ite_eq_left hs] at vzs
    have hv := (val_word_sign x hx).1 hs
    have hj33 : j < 33 := by
      have h1 := (abs_le.1 hd).1
      have h2 := r3 hs
      rw [av] at h1
      have : (j : ℝ) < 34 := by linarith only [h1, h2]
      have h3 : j < 34 := by exact_mod_cast this
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · exact h4
      · rw [h4] at h1; push_cast at h1; linarith only [h1, h2]
    obtain ⟨C, hp, hk⟩ := hT.pos j hj33
    obtain ⟨e, B, -, H⟩ := nfcCell_near false m (j := j) (nfK_near m) (Or.inr rfl) hp hk fz hz gz fzs vzs
      (v := erfc (val x)) (by rw [eja, abs_of_nonneg hv]; unfold erfc; push_cast; ring)
      (by unfold erfc; exact (erf_bounds _).1)
    exact ⟨e, B, H⟩
  · rw [ite_eq_right (by omega)] at vzs
    have hv := (val_word_sign x hx).2.1 hs
    obtain ⟨C, hp, hk⟩ := hT.neg j hj
    have ev : erfc (val x) = 1 + erf |val x| := by
      unfold erfc; rw [abs_of_nonpos hv, erf_neg]; ring
    obtain ⟨e, B, -, H⟩ := nfcCell_near false m (j := j) (nfK_near m) (Or.inl rfl) hp hk fz hz gz fzs vzs
      (v := erfc (val x)) (by rw [eja, ev]; push_cast; ring) (by rw [ev]; exact (erf_bounds _).2)
    exact ⟨e, B, H⟩

/-! ## The promise -/

/-- **`erfc_in` in any mode**: `nfcInFn`, then `f` on what it leaves, encloses `erfc x` strictly. -/
theorem nfcIn_orElse {T : List (BitVec 64)} (hT : NfcRowsOK false T) (m : Mode)
    {f : Binary64 → Binary64 × Binary64} (hf : ErfcSpec64In f) :
    ErfcSpec64In (fun x => if ExecFloat.Binary.isNaN (nfcInM m T x).1 then f x else nfcInM m T x) := by
  set G := fun x => if ExecFloat.Binary.isNaN (nfcInM m T x).1 then f x else nfcInM m T x with hG
  have nan : ExecFloat.Binary.isNaN nfcNan = true := by decide +kernel
  have g0 := hf.1
  obtain ⟨g1, g2, g3, g4, g5⟩ := erfcInTail_spec hf
  have off : ∀ x : Binary64, ¬ nfcCond x → G x = erfcInTail f x := by
    intro x c
    have e : nfcInM m T x = erfcInTail (fun _ => (nfcNan, nfcNan)) x := by
      unfold nfcInM; rw [ite_eq_right c]
    simp only [hG, e]
    unfold erfcInTail
    split_ifs <;> first
      | rfl
      | (rename_i h; exact absurd h (by decide +kernel))
  have inR : ∀ x : Binary64, nfcCond x → EnclX (G x).1 (G x).2 (erfc (val x)) := by
    intro x c
    obtain ⟨hx, -⟩ := cond_range c
    obtain ⟨e, B, H⟩ := nfcRow_near m hT c
    have S := endsDD_enclX m H (g0 x hx)
    have eM : nfcInM m T x = endsDD m (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).2.2
        (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).1
        (nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x).2.1 (nfcNan, nfcNan) := by
      unfold nfcInM; rw [ite_eq_left c]
    simp only [hG, eM]
    unfold endsDD at S ⊢
    dsimp only at S ⊢
    split_ifs at S ⊢
    all_goals first
      | exact S
      | exact g0 x hx
  have out : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → G x = erfcInTail f x :=
    fun x h => off x fun c => h ⟨(cond_range c).1, (cond_range c).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases c : nfcCond x
    · exact inR x c
    · rw [off x c]; exact g1 x hx
  · rw [out _ fun h => absurd h.1 (by decide +kernel)]; exact g2
  · rw [out _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [out x fun h => nan_not_fin hx h.1]; exact g4 x hx
  · rw [out x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
