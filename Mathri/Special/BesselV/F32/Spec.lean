/-
The binary32 `iv` and `kv` (`ivFn`, `kvFn`) keep their promises for every `v` and `x`, with FMA and without: `iv_strong`, `kv_strong`
within `ulp f + 2^-24·|x·∂f/∂x|`, `iv_ends`, `kv_ends` the special values.
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselV.Spec
import Mathri.F32.Neg
import Mathri.Special.BesselV.F32.Arg
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.Bd
import Mathri.Special.BesselV.F32.FarSpec
import Mathri.Special.BesselV.F32.KvSpec
import Mathri.Special.BesselV.F32.IvSpec
import Mathri.Pow.F32.ClampFns
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Special

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselN.F32 FloatLib.Floats Set Filter

set_option exponentiation.threshold 2000

variable {v x : Binary32}

private theorem c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
private theorem c7 : (0x7f800000#32).toNat = 0x7f800000 := rfl

private theorem ivF_eq (fma : Bool) (v x : Binary32) : ivF fma v x =
    if HotF ((wd x &&& 0x7fffffff#32) - 1#32) (wd v &&& 0x7fffffff#32) then
      if (wd x).toNat < (0x80000000#32).toNat then rndF (ivV fma (wd v) (aX v) (aX x))
      else if InF (wd v &&& 0x7fffffff#32) (aX v) then
        rndF (flF (mgF (acF (wd v &&& 0x7fffffff#32) (aX v))) (ivV fma (wd v) (aX v) (aX x)))
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
    else ExecFloat.Binary.ofNatBits (coldI (wd x) (wd v) (aX v)).toNat := rfl

private theorem hot_iff (w a : BitVec 32) (hw : w.toNat ≤ 0x7fffffff + 0x80000000) :
    HotF (w - 1#32) a ↔ w.toNat ≠ 0 ∧ w.toNat < 0x7f800000 ∧ a.toNat < 0x7f800000 := by
  unfold HotF
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl, c7]
  split_ifs with h
  · constructor
    · intro h2; omega
    · exact fun h => h.2.2
  · rw [c7]; constructor <;> intro h2 <;> omega

private theorem fin_lt (hx : F32.Fin32 x) : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := F32.word_fin hx

private theorem hotx (hv : F32.Fin32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : HotF ((wd x &&& 0x7fffffff#32) - 1#32) (wd v &&& 0x7fffffff#32) := by
  have a := fin_lt hx
  have b := F32.word_nonzero hx h0
  refine (hot_iff _ _ (by rw [wa_nat]; omega)).2 ?_
  rw [wa_nat, wa_nat]
  exact ⟨b, a, fin_lt hv⟩

/-! ## The slope -/

private theorem der_i (v : ℝ) {y : ℝ} (hy : 0 < y) : y * deriv (iV v) y = iD v y := by
  rw [(iV_hasD v hy).deriv]; field_simp

private theorem der_k (v : ℝ) {y : ℝ} (hy : 0 < y) : y * deriv (kV v) y = kD v y := by
  rw [(kV_hasD v hy).deriv]; field_simp

private theorem same {v w y : ℝ} (hy : 0 < y) (h : ∀ t, 0 < t → iV v t = iV w t) : iV v y = iV w y ∧ iD v y = iD w y := by
  refine ⟨h y hy, ?_⟩
  rw [← der_i v hy, ← der_i w hy, EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hy) h)]

private theorem int_same {v : ℝ} (h : IsInt v) {t : ℝ} (ht : 0 < t) : iV v t = iV |v| t := by
  obtain ⟨n, rfl⟩ := h
  rcases le_total 0 (n : ℝ) with c | c
  · rw [abs_of_nonneg c]
  · have hn : n ≤ 0 := by exact_mod_cast c
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [abs_of_nonpos c]; push_cast; rw [neg_neg]; exact iV_neg_nat m ht

/-! ## `I_v` -/

/-- Where the sine is used. -/
private theorem lo_iff (hv : F32.Fin32 v) : (wd v - 0x80000000#32).toNat < (0x4b000000#32).toNat ↔
    2 ^ 31 ≤ ExecFloat.Binary.toNatBits v ∧ |F32.val v| < 2 ^ 23 := by
  have hw := F32.bits32_lt v
  rw [← lt23 hv, BitVec.toNat_sub, wd_nat, c31, show (0x4b000000#32).toNat = 0x4b000000 from rfl]
  constructor <;> intro h <;> omega

/-- An integer leaves no rest. -/
private theorem int_rest (hv : F32.Fin32 v) (hi : IsInt (F32.val v)) : bt (frF (a1F (wd v) (aX v))) <<< 1 = 0#64 := by
  unfold a1F
  by_cases c : (wd v - 0x80000000#32).toNat < (0x4b000000#32).toNat
  · rw [ite_eq_left c]
    have := ((int_ok hv).1).2 hi
    unfold InF acF at this
    rwa [wa_nat, show (0x4b800000#32).toNat = 0x4b800000 from rfl, ite_eq_left (by have := (lt23 hv).2 ((lo_iff hv).1 c).2; omega)] at this
  · rw [ite_eq_right c]; exact near0

private theorem iv_core (fma : Bool) (hv : F32.Fin32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.CondClose (rndF (ivV fma (wd v) (aX v) (aX x))) (iV (F32.val v) |F32.val x|) |iD (F32.val v) (|F32.val x|)| 0 := by
  have A := ar_of hv hx h0
  obtain ⟨fa, ea⟩ := aX_ok hv
  obtain ⟨-, ex⟩ := aX_ok hx
  have x0 : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign v hv
  have hw := F32.bits32_lt v
  -- where the sum is not needed
  have one : bt (frF (a1F (wd v) (aX v))) <<< 1 = 0#64 → (∀ t, 0 < t → iV (F32.val v) t = iV |F32.val v| t) →
      F32.CondClose (rndF (ivV fma (wd v) (aX v) (aX x))) (iV (F32.val v) |F32.val x|) |iD (F32.val v) (|F32.val x|)| 0 := fun h e => by
    have q := ic_pos fma A
    obtain ⟨e1, e2⟩ := same x0 e
    rw [e1, e2]
    rw [ea, ex] at q
    unfold ivV; dsimp only; rw [ite_eq_left h]; exact q
  have hc := lo_iff hv
  by_cases hi : IsInt (F32.val v)
  · exact one (int_rest hv hi) fun t ht => int_same hi ht
  · rcases le_or_gt 0 (F32.val v) with c | c
    · refine one ?_ fun t _ => by rw [abs_of_nonneg c]
      have : ¬ (wd v - 0x80000000#32).toNat < (0x4b000000#32).toNat := fun h =>
        hi ⟨0, by rw [Int.cast_zero]; exact le_antisymm (s2 (hc.1 h).1) c⟩
      unfold a1F; rw [ite_eq_right this]; exact near0
    · have e := abs_of_neg c
      have h23 : |F32.val v| < 2 ^ 23 := by
        by_contra h
        obtain ⟨n, h⟩ := int_big hv (not_lt.1 h)
        exact hi ⟨-n, by push_cast; rw [← h, e, neg_neg]⟩
      have q := iv_neg fma A (gr_of hv) (by rw [ea]; exact h23.le) (fun k h => hi ⟨-k, by push_cast; rw [← h, ea, e, neg_neg]⟩) (uv := wd v) (by
        unfold a1F
        rw [ite_eq_left (hc.2 ⟨by by_contra h; linarith only [s1 (by omega), c], h23⟩)])
      rwa [ea, ex, show -|F32.val v| = F32.val v by rw [e, neg_neg]] at q

/-- **`I_v`** for finite arguments. -/
theorem iv_strong (fma : Bool) : IvStrong32 (ivF fma) 0 := by
  intro v x hv hx hd
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have h0 : F32.val x ≠ 0 := by rcases hd with h | h; exacts [h.ne', h.1.ne]
  have q := iv_core fma hv hx h0
  rw [ivF_eq, ite_eq_left (hotx hv hx h0), wd_nat, c31, sensX]
  rcases hd with h | ⟨h, hi⟩
  · rw [ite_eq_left (by by_contra c; linarith only [s2 (not_lt.1 c), h]), der_i _ h]
    rwa [abs_of_pos h] at q
  · rw [ite_eq_right (fun c => by linarith only [s1 c, h]), ite_eq_left ((int_ok hv).1.2 hi)]
    obtain ⟨n, hn⟩ := hi
    have p : ExecFloat.Binary.toNatBits (mgF (acF (wd v &&& 0x7fffffff#32) (aX v))) % 2 = (n % 2).toNat := by
      rw [(int_ok hv).2 |n| (by rw [hn, Int.cast_abs])]
      rcases abs_choice n with c | c <;> rw [c]
      congr 1; omega
    have x0 : 0 < -F32.val x := neg_pos.2 h
    rw [abs_of_neg h] at q
    -- the other side
    have ev : ∀ t : ℝ, iV (F32.val v) t = (-1) ^ n * iV (F32.val v) (-t) := fun t => by
      have := iV_neg_arg n (-t)
      rwa [neg_neg, ← hn] at this
    have dv : |F32.val x * deriv (iV (F32.val v)) (F32.val x)| = |iD (F32.val v) (-F32.val x)| := by
      have h1 : HasDerivAt (iV (F32.val v)) ((-1) ^ n * (iD (F32.val v) (-F32.val x) / -F32.val x * -1)) (F32.val x) := by
        have a := (iV_hasD (F32.val v) x0).comp (F32.val x) (hasDerivAt_neg (F32.val x))
        exact (a.const_mul ((-1) ^ n)).congr_of_eventuallyEq (.of_forall ev)
      rw [h1.deriv, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, ← abs_mul]
      congr 1
      have := h.ne
      field_simp
    rw [dv, ev (F32.val x), fl_eq, p]
    rcases Int.emod_two_eq_zero_or_one n with c | c
    · rw [c, Int.toNat_zero, ite_eq_left rfl, (Int.even_iff.2 c).neg_one_zpow, one_mul]; exact q
    · rw [c, ite_eq_right (by decide), (Int.odd_iff.2 c).neg_one_zpow, neg_one_mul]
      have fI : Fin64 (ivV fma (wd v) (aX v) (aX x)) := by
        unfold ivV; dsimp only
        rw [ite_eq_left (int_rest hv ⟨n, hn⟩)]
        exact (icV_ok fma (ar_of hv hx h0)).1
      rw [Mathri.F32.rndF_neg fI]; exact cond_neg q

/-! ## `K_v` -/

private theorem kvF_eq (fma : Bool) (v x : Binary32) : kvF fma v x =
    if HotF (wd x - 1#32) (wd v &&& 0x7fffffff#32) then rndF (kvV fma (aX v) (extF x))
    else ExecFloat.Binary.ofNatBits (coldK (wd x) (wd v &&& 0x7fffffff#32)).toNat := rfl

private theorem abs_pos32 (h : ExecFloat.Binary.toNatBits x < 2 ^ 31) : ExecFloat.Binary.abs x = x := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), F32.toNatBits_abs32, Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **`K_v`** for finite arguments, `x > 0`. -/
theorem kv_strong (fma : Bool) : KvStrong32 (kvF fma) 0 := by
  intro v x hv hx h
  obtain ⟨-, s2, -, -⟩ := F32.val_word_sign x hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by by_contra c; linarith only [s2 (not_lt.1 c), h]
  have a := fin_lt hx
  have b := F32.word_nonzero hx h.ne'
  have q := kv_pos fma (ar_of hv hx h.ne') (gr_of hv)
  rw [(aX_ok hv).2, (aX_ok hx).2, abs_of_pos h] at q
  rw [kvF_eq, ite_eq_left ((hot_iff _ _ (by rw [wd_nat]; omega)).2 (by
    rw [wd_nat, wa_nat]; exact ⟨by omega, by omega, fin_lt hv⟩)), sensX, der_k _ h]
  have e : aX x = extF x := by rw [aX, abs_pos32 hs]
  have k : ∀ t, kV (F32.val v) t = kV |F32.val v| t := fun t => by
    rcases abs_choice (F32.val v) with c | c <;> rw [c]
    rw [kV_neg]
  rw [← der_k _ h, funext k, der_k _ h, ← e]
  exact q

/-! ## The ends -/

private theorem cm : (0x7fffffff#32).toNat = 0x7fffffff := rfl

private theorem word_eq {x : Binary32} {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) : x = ExecFloat.Binary.ofNatBits w := by
  rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm

private theorem inf_word : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := by decide +kernel
private theorem ninf_word : ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 := by decide +kernel
private theorem inf_mod (h : Inf32 x) : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by
  rcases h with rfl | rfl
  · rw [inf_word]; norm_num
  · rw [ninf_word]; norm_num

private theorem nan_w : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide +kernel

private theorem nan_gt (hx : ExecFloat.Binary.isNaN x = true) : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have h := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h; omega

private theorem eqw (w : BitVec 32) (c : BitVec 32) : w = c ↔ w.toNat = c.toNat := ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩

/-- `coldI` by the words. -/
private theorem coldI_eq (v x : Binary32) : coldI (wd x) (wd v) (aX v) =
    if 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 then 0x7fc00000#32
    else if 0x7f800000 < ExecFloat.Binary.toNatBits v % 2 ^ 31 then 0x7fc00000#32
    else if ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0x7f800000 then (if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 then 0x7fc00000#32 else 0#32)
    else if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 then
      (if InF (wd v &&& 0x7fffffff#32) (aX v) then (if ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0 then 0x3f800000#32 else
          wd x &&& odF (acF (wd v &&& 0x7fffffff#32) (aX v)))
        else if ExecFloat.Binary.toNatBits v < 2 ^ 31 then 0#32 else 0x7f800000#32 ^^^ odF (aX v - f64w 0x3fe0000000000000))
    else if ExecFloat.Binary.toNatBits x = 0x7f800000 then wd x
    else if InF (wd v &&& 0x7fffffff#32) (aX v) then 0x7f800000#32 ^^^ odF (acF (wd v &&& 0x7fffffff#32) (aX v)) else 0x7fc00000#32 := by
  unfold coldI
  simp only [eqw (_ &&& _), eqw (wd x), wa_nat, wd_nat, c31, c7, show (0#32).toNat = 0 from rfl]

private theorem cold (fma : Bool) (h : ¬ (ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
    ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7f800000)) : ivF fma v x = ExecFloat.Binary.ofNatBits (coldI (wd x) (wd v) (aX v)).toNat := by
  rw [ivF_eq, ite_eq_right fun c => h ?_]
  have := (hot_iff _ _ (by rw [wa_nat]; omega)).1 c
  rwa [wa_nat, wa_nat] at this

/-- The parity of an integer order. -/
private theorem od_int (hv : F32.Fin32 v) (hi : IsInt (F32.val v)) :
    (IsOdd (F32.val v) → odF (acF (wd v &&& 0x7fffffff#32) (aX v)) = 0x80000000#32) ∧
      (¬ IsOdd (F32.val v) → odF (acF (wd v &&& 0x7fffffff#32) (aX v)) = 0#32) := by
  obtain ⟨n, hn⟩ := hi
  have p := (int_ok hv).2 |n| (by rw [hn, Int.cast_abs])
  have a : |n| % 2 = n % 2 := by
    rcases abs_choice n with c | c <;> rw [c]
    omega
  rw [a] at p
  have o : IsOdd (F32.val v) ↔ n % 2 = 1 := by
    constructor
    · rintro ⟨m, hm, h⟩
      have : n = m := by exact_mod_cast hn.symm.trans hm
      rwa [this]
    · exact fun h => ⟨n, hn, h⟩
  rw [od_ok, p, o]
  constructor <;> intro h
  · rw [h]; rfl
  · rw [show n % 2 = 0 by omega]; rfl

private theorem zero_word (hx : F32.Fin32 x) (h0 : F32.val x = 0) : wd x = 0#32 ∨ wd x = 0x80000000#32 := by
  have h := F32.word_zero hx h0
  have hw := F32.bits32_lt x
  rw [eqw, eqw, wd_nat, c31, show (0#32).toNat = 0 from rfl]; omega

private theorem of_wd (x : Binary32) : (ExecFloat.Binary.ofNatBits (wd x).toNat : Binary32) = x := by
  rw [wd_nat]; exact ExecFloat.Binary.ofNatBits_toNatBits x

theorem iv_ends (fma : Bool) : IvEnds32 (ivF fma) := by
  refine ⟨fun v x hv hx h0 => ?_, fun v hv => ?_, fun v x hv => ?_, fun v x hv hn hx => ?_, fun v x h => ?_⟩
  · have a := F32.word_zero hx h0
    have b := fin_lt hv
    rw [cold fma (by omega), coldI_eq, a, ite_eq_right (by norm_num), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have io := (int_ok hv).1
    refine ⟨fun e => ?_, fun e => ?_, fun e0 e1 e2 => ?_, fun e0 e1 => ?_⟩
    · rw [ite_eq_left (io.2 ⟨0, by rw [e, Int.cast_zero]⟩), ite_eq_left (F32.word_zero hv e)]; rfl
    · have hi : IsInt (F32.val v) := e.imp fun _ h => h.1
      have ne : F32.val v ≠ 0 := fun h => by
        obtain ⟨n, hn, h2⟩ := e
        have : n = 0 := by exact_mod_cast (hn.symm.trans h)
        omega
      rw [ite_eq_left (io.2 hi), ite_eq_right (F32.word_nonzero hv ne), (od_int hv hi).1 e]
      rcases zero_word hx h0 with h | h
      · rw [h, show 0#32 &&& 0x80000000#32 = 0#32 from rfl, ← h]; exact of_wd x
      · rw [h, show 0x80000000#32 &&& 0x80000000#32 = 0x80000000#32 from rfl, ← h]; exact of_wd x
    · by_cases hi : IsInt (F32.val v)
      · rw [ite_eq_left (io.2 hi), ite_eq_right (F32.word_nonzero hv e0), (od_int hv hi).2 e1, BitVec.and_zero]; rfl
      · have p := e2.resolve_right hi
        rw [ite_eq_right (fun c => hi (io.1 c)), ite_eq_left (by by_contra c; linarith only [(F32.val_word_sign v hv).2.1 (not_lt.1 c), p])]; rfl
    · rw [ite_eq_right (fun c => e1 (io.1 c)), ite_eq_right (fun c => by linarith only [(F32.val_word_sign v hv).1 c, e0]), od_ok]
      by_cases g : 0 < Real.Gamma (F32.val v + 1)
      · rw [ite_eq_left g, ite_eq_left ((gam_ok hv e0 e1).2 g)]; decide +kernel
      · rw [ite_eq_right g, ite_eq_right (fun c => g ((gam_ok hv e0 e1).1 c))]; decide +kernel
  · have b := fin_lt hv
    refine ⟨?_, fun e => ?_, fun hi e => ?_⟩
    · rw [cold fma (by rw [inf_word]; omega), coldI_eq, inf_word, ite_eq_right (by norm_num), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by norm_num), ite_eq_left rfl]; exact of_wd _
    · have hi : IsInt (F32.val v) := e.imp fun _ h => h.1
      rw [cold fma (by rw [ninf_word]; omega), coldI_eq, ninf_word, ite_eq_right (by norm_num), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left ((int_ok hv).1.2 hi), (od_int hv hi).1 e]; decide +kernel
    · rw [cold fma (by rw [ninf_word]; omega), coldI_eq, ninf_word, ite_eq_right (by norm_num), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left ((int_ok hv).1.2 hi), (od_int hv hi).2 e]; decide +kernel
  · have b := inf_mod hv
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have a := fin_lt hx
      rw [cold fma (by omega), coldI_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left b, ite_eq_right (by omega)]; rfl
    · have a := inf_mod hx
      rw [cold fma (by omega), coldI_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left b, ite_eq_left a]; exact nan_w
  · have b := fin_lt hv
    rcases hx with rfl | ⟨hx, h⟩
    · rw [cold fma (by rw [ninf_word]; omega), coldI_eq, ninf_word, ite_eq_right (by norm_num), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (fun c => hn ((int_ok hv).1.1 c))]; exact nan_w
    · rw [ivF_eq, ite_eq_left (hotx hv hx h.ne), wd_nat, c31, ite_eq_right (fun c => by linarith only [(F32.val_word_sign x hx).1 c, h]),
        ite_eq_right (fun c => hn ((int_ok hv).1.1 c))]; exact nan_w
  · have c : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨ 0x7f800000 < ExecFloat.Binary.toNatBits v % 2 ^ 31 := h.symm.imp nan_gt nan_gt
    rw [cold fma (by omega), coldI_eq]
    split_ifs
    all_goals first | exact nan_w | (exfalso; omega)

theorem kv_ends (fma : Bool) : KvEnds32 (kvF fma) := by
  have cold : ∀ {v x : Binary32}, ¬ (ExecFloat.Binary.toNatBits x ≠ 0 ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 ∧
      ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7f800000) → kvF fma v x = ExecFloat.Binary.ofNatBits (
        if 0x7f800000 < ExecFloat.Binary.toNatBits v % 2 ^ 31 then 0x7fc00000#32
        else if ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 then 0x7f800000#32
        else if 0x7f800000 < ExecFloat.Binary.toNatBits x then 0x7fc00000#32
        else if ExecFloat.Binary.toNatBits v % 2 ^ 31 = 0x7f800000 then
          (if ExecFloat.Binary.toNatBits x = 0x7f800000 then 0x7fc00000#32 else 0x7f800000#32) else 0#32).toNat := fun {v x} h => by
    have hw := F32.bits32_lt x
    rw [kvF_eq, ite_eq_right fun c => h (by
      have := (hot_iff _ _ (by rw [wd_nat]; omega)).1 c
      rwa [wa_nat, wd_nat] at this), coldK]
    simp only [eqw (_ &&& _), eqw (wd x), wa_nat, wd_nat, c7, show (0#32).toNat = 0 from rfl]
  refine ⟨fun v x hv hx h0 => ?_, fun v hv => ?_, fun v x hv => ⟨fun hx h => ?_, fun hx => ?_⟩, fun v x hx => ?_, fun v x h => ?_⟩
  · have a := F32.word_zero hx h0
    have b := F32.word_not_nan hv
    have hw := F32.bits32_lt x
    rw [cold (by omega), ite_eq_right (by omega), ite_eq_left a]; decide +kernel
  · have b := fin_lt hv
    rw [cold (by rw [inf_word]; omega), inf_word, ite_eq_right (by omega), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by omega)]; rfl
  · have b := inf_mod hv
    have a := fin_lt hx
    have hw := F32.bits32_lt x
    rw [cold (by omega), ite_eq_right (by omega)]
    by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
    · rw [ite_eq_left h0]; decide +kernel
    · have : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
        by_contra c
        exact F32.val_ne_zero_of_word hx h0 (le_antisymm ((F32.val_word_sign x hx).2.1 (not_lt.1 c)) h)
      rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_left b, ite_eq_right (by omega)]; decide +kernel
  · have b := inf_mod hv
    rw [hx, cold (by omega), inf_word, ite_eq_right (by omega), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left b, ite_eq_left rfl]
    exact nan_w
  · have a : 0x7f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      rcases hx with rfl | ⟨hx, h⟩
      · rw [ninf_word]; norm_num
      · refine ⟨?_, F32.word_nonzero hx h.ne⟩
        by_contra c; linarith only [(F32.val_word_sign x hx).1 (by omega), h]
    rw [cold (by omega), ite_eq_right a.2, ite_eq_left a.1, ite_self]; exact nan_w
  · rcases h with h | h
    · have b := nan_gt h
      rw [cold (by omega), ite_eq_left b]; exact nan_w
    · have b := nan_gt h
      rw [cold (by omega), ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0), ite_eq_left (by omega : 0x7f800000 < ExecFloat.Binary.toNatBits x),
        ite_self]; exact nan_w

theorem ivFn_strong (fma : Bool) (name : String) : IvStrong32 (ivFn fma name).run 0 := by
  rw [show (ivFn fma name).run = ivF fma from funext fun v => funext fun x => ivFn_run fma name v x]; exact iv_strong fma

theorem kvFn_strong (fma : Bool) (name : String) : KvStrong32 (kvFn fma name).run 0 := by
  rw [show (kvFn fma name).run = kvF fma from funext fun v => funext fun x => kvFn_run fma name v x]; exact kv_strong fma

theorem ivFn_spec (fma : Bool) (name : String) : IvSpec32 (ivFn fma name).run 0 :=
  (ivFn_strong fma name).spec (by
    rw [show (ivFn fma name).run = ivF fma from funext fun v => funext fun x => ivFn_run fma name v x]; exact iv_ends fma)

theorem kvFn_spec (fma : Bool) (name : String) : KvSpec32 (kvFn fma name).run 0 :=
  (kvFn_strong fma name).spec (by
    rw [show (kvFn fma name).run = kvF fma from funext fun v => funext fun x => kvFn_run fma name v x]; exact kv_ends fma)

end Mathri.Special.BesselV.F32
