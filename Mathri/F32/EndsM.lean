/-
The ends of a binary32 interval version from a binary64 kernel value `v` in any rounding mode `m`
(`tailFM`, the program `Mathri.F32.tailIR` run in `m`, `tailIR_evalM`):

    c = rnd(v) in m                 RD(v) or RU(v): no binary32 lies strictly between c and v
    e = v - c in m                  of the sign of the exact difference (`sub_rndM_sign`): the
                                    difference is a multiple of 2^-1074, so a nonzero one rounds
                                    to a nonzero value of its sign; it need not be exact
    [c, c], [c, c⁺], [c⁻, c]        from the sign of e, as in `Mathri.F32.tailF`

`tailM_encl`, `tailM_enclX`: as `tail_encl` and `tail_enclX` for round-to-nearest, when `v` lies
within `b` of `f` and no binary32 other than `f` (none at all, for the strict form) lies within `b`
of `f`, whatever `c` the mode picks: `v` and `f` then lie in the same gap between binary32 values.
`inTailFM` is `Mathri.F32.inTailF` in `m` (`inTailIR_evalM`).
-/
module

public import Mathri.F32.EndsEx
public import Mathri.F64.Mode
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-! ## The program in the mode `m` -/

/-- The ends from a binary64 kernel value `v`, every operation rounding in `m`. -/
def tailFM (m : Mode) (v : Binary64) : Binary32 × Binary32 × Unit :=
  let c := F64.rndM m v
  let we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c)))
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  let nz := ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
  let dn := (nz + (we >>> 63)) >>> 1
  let m' := 0#32 - (wc >>> 31)
  (ExecFloat.Binary.ofNatBits (wc - ((dn.setWidth 32 ^^^ m') - m')).toNat,
    ExecFloat.Binary.ofNatBits (wc + (((nz - dn).setWidth 32 ^^^ m') - m')).toNat, ())

theorem tailIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (tailIR (Γ := Γ)).evalM m pool (.cons v ρ) = tailFM m v :=
  rfl

/-- `inTailF` in the mode `m`. -/
def inTailFM (m : Mode) (ex : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (v : Binary64) :
    Ends32 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& m63) - k46).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m (F64.rndM m v))))
        &&& m63).toNat then
    tailFM m v
  else inExF ex ux (tailFM m v)

private theorem exWordChainIR_evalM (m : Mode) {Γ : List Ty} (u : Var Γ .u32) (ρ : Env Γ) :
    ∀ l : List (BitVec 32 × BitVec 32),
      (exWordChainIR u l).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        (exWordChainIR u l).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ
  | [] => rfl
  | (w, lw) :: l => by
    simp only [exWordChainIR, Exp.evalM, Exp.evalP, exWordChainIR_evalM m u ρ l]
    exact if_congr Iff.rfl rfl rfl

theorem exWordIR_evalM (m : Mode) {Γ : List Ty} (u : Var Γ .u32) (l : List (BitVec 32 × BitVec 32))
    (H : ExHash) (ρ : Env Γ) :
    (exWordIR u l H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = exWordF l (ρ.get u) := by
  rw [← exWordIR_eval u l H ρ]
  unfold exWordIR
  split
  · cases l with
    | nil => rfl
    | cons p l => rfl
  · exact exWordChainIR_evalM m u ρ l

private theorem inExIR_evalM (m : Mode) {Γ : List Ty} (u : Var Γ .u32)
    (l : List (BitVec 32 × BitVec 32)) (H : ExHash) (d : Exp Γ (.tup [.f32, .f32])) (ρ : Env Γ) :
    (inExIR u l H d).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      inExF l (ρ.get u) (d.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [inExIR, Exp.evalM]
  generalize d.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = r
  obtain ⟨lo, hi, ⟨⟩⟩ := r
  erw [exWordIR_evalM]
  unfold inExF exEnds endsW
  show (if decide (exWordF l (ρ.get u) = exNone) = true then (lo, hi, ())
    else (ExecFloat.Binary.ofNatBits (exWordF l (ρ.get u)).toNat, ExecFloat.Binary.ofNatBits
      (exWordF l (ρ.get u) + 1#32 - ((exWordF l (ρ.get u) >>> 31) +
        (exWordF l (ρ.get u) >>> 31))).toNat, ())) = _
  by_cases h : exWordF l (ρ.get u) = exNone
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem inTailIR_evalM (m : Mode) {Γ : List Ty} (u : Var Γ .u32) (H : ExHash)
    (l : List (BitVec 32 × BitVec 32)) (v : Binary64) (ρ : Env Γ) :
    (inTailIR u H l).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      inTailFM m l (ρ.get u) v := by
  cases l with
  | nil =>
    simp only [inTailIR, tailIR_evalM]
    unfold inTailFM inExF
    simp [exWordF]
  | cons p l =>
    simp only [inTailIR, Exp.evalM, inExIR_evalM, tailIR_evalM]
    unfold inTailFM
    exact if_congr (decide_eq_true_iff) rfl rfl

/-! ## The difference `v - c` -/

/-- A finite binary64 is an integer multiple of `2^-1074`. -/
private theorem int_mul_min {a : ℝ} (h : F64.OnGrid a) : ∃ k : ℤ, a = k * 2 ^ (-1074 : ℤ) := by
  obtain ⟨n, e, rfl, -, he⟩ := h
  refine ⟨n * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- A binary32 value is a binary64 one. -/
private theorem onGrid64_of32 {a : ℝ} (h : OnGrid a) : F64.OnGrid a := by
  obtain ⟨n, e, rfl, hn, he⟩ := h
  exact ⟨n, e, rfl, lt_trans hn (by norm_num), by omega⟩

/-- **The rounded difference has the sign of the exact one**, in any mode: `v - c` is a multiple
of `2^-1074`, and a nonzero one is at least `2^-1074` in magnitude, which rounds to itself. -/
theorem sub_rndM_sign (m : Mode) {v : Binary64} {c : Binary32} (hv : F64.Fin64 v) (hc : Fin32 c)
    (hr : |F64.val v - val c| ≤ 2 ^ (1023 : ℤ)) :
    F64.Fin64 (F64.sub64M m v (F64.extM m c)) ∧
      F64.SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c))))
        (F64.val v - val c) := by
  obtain ⟨fe, ve⟩ := F64.extM_spec m hc
  obtain ⟨fs, vs⟩ := F64.subM_spec m hv fe (by rw [ve]; exact hr)
  rw [ve] at vs
  refine ⟨fs, ?_⟩
  set d := F64.val v - val c with hd
  obtain ⟨kv, hkv⟩ := int_mul_min (F64.onGrid_val hv)
  obtain ⟨kc, hkc⟩ := int_mul_min (onGrid64_of32 (onGrid_val hc))
  have hk : d = ((kv - kc : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by rw [hd, hkv, hkc]; push_cast; ring
  have hmin : F64.OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := ⟨1, -1074, by simp, by norm_num, le_rfl⟩
  have hmin' : F64.OnGrid (-(2 : ℝ) ^ (-1074 : ℤ)) := ⟨-1, -1074, by simp, by norm_num, le_rfl⟩
  have p := two_zpow_pos (-1074 : ℤ)
  rcases lt_trichotomy d 0 with h | h | h
  · have hle : d ≤ -(2 : ℝ) ^ (-1074 : ℤ) := by
      rw [hk]
      have : (kv - kc : ℤ) ≤ -1 := by
        by_contra hc'; push Not at hc'
        have : (0 : ℝ) ≤ ((kv - kc : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ kv - kc)
        rw [hk] at h; nlinarith
      have : ((kv - kc : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
      nlinarith
    have := Model.roundAt_mono F64.fmt hle m
    rw [F64.roundAtM_of_onGrid m hmin', ← vs] at this
    exact F64.signW_of_val fs (by linarith) (fun h' => by linarith) (fun _ => h)
  · have h0 : F64.val (F64.sub64M m v (F64.extM m c)) = 0 := by
      rw [vs, h]; exact Model.roundAt_zero _ m
    have hw := F64.toNatBits_lt64 (F64.sub64M m v (F64.extM m c))
    have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c)))).toNat =
        ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c)) := by
      rw [BitVec.toNat_ofNat]; omega
    have hm := F64.and_mask (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c))))
    rw [ht] at hm
    have hz : ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c)) % 2 ^ 63 = 0 := by
      by_contra hz'; exact (F64.val_word_sign _ fs).2.2.1 hz' h0
    refine ⟨fun _ => h, fun h' => absurd ?_ h', fun h' => absurd ?_ h'⟩ <;>
      exact BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl)
  · have hle : (2 : ℝ) ^ (-1074 : ℤ) ≤ d := by
      rw [hk]
      have : (1 : ℤ) ≤ kv - kc := by
        by_contra hc'; push Not at hc'
        have : ((kv - kc : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : kv - kc ≤ (0 : ℤ))
        rw [hk] at h; nlinarith
      have : (1 : ℝ) ≤ ((kv - kc : ℤ) : ℝ) := by exact_mod_cast this
      nlinarith
    have := Model.roundAt_mono F64.fmt hle m
    rw [F64.roundAtM_of_onGrid m hmin, ← vs] at this
    exact F64.signW_of_val fs (by linarith) (fun _ => h) (fun h' => by linarith)

/-! ## Where `f` lies, from `v` and `c = rnd(v)` in `m` -/

/-- No binary32 lies strictly between `c`, the rounding of `a` in any mode, and `a`, nor at `a`
unless `c` is. -/
private theorem gap_up {a : ℝ} {c : Binary32} {m : Mode} (hcv : val c = Model.roundAt fmt a m)
    {z : Binary32} (hz : Fin32 z) (hcz : val c < val z) : a < val z := by
  by_contra h; push Not at h
  have := Model.roundAt_mono fmt h m
  rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 (onGrid_val hz)) m, ← hcv] at this
  linarith

private theorem gap_dn {a : ℝ} {c : Binary32} {m : Mode} (hcv : val c = Model.roundAt fmt a m)
    {z : Binary32} (hz : Fin32 z) (hzc : val z < val c) : val z < a := by
  by_contra h; push Not at h
  have := Model.roundAt_mono fmt h m
  rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 (onGrid_val hz)) m, ← hcv] at this
  linarith

/-- **Above `c`**: for `v > c`, `f` is at least `c` and at most every binary32 above `c`. -/
private theorem sideM_up {a f b : ℝ} {c : Binary32} {m : Mode} (hc : Fin32 c)
    (hcv : val c = Model.roundAt fmt a m) (hac : val c < a) (hb : |a - f| ≤ b)
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    val c ≤ f ∧ ∀ z : Binary32, Fin32 z → val c < val z → f ≤ val z := by
  by_cases hf : val c = f
  · exact ⟨hf.le, fun z _ h => hf ▸ h.le⟩
  have hcf : b < |val c - f| := by
    by_contra h; exact hf (hp c hc (not_lt.1 h))
  have hb' := abs_le.1 hb
  have h1 : val c ≤ f := by
    by_contra h
    rw [not_le] at h
    rw [abs_of_pos (by linarith only [h])] at hcf
    linarith only [hcf, hb'.1, hb'.2, hac]
  refine ⟨h1, fun z hz hcz => ?_⟩
  by_contra h
  rw [not_le] at h
  have hza := gap_up hcv hz hcz
  have := hp z hz (by rw [abs_of_neg (by linarith only [h])]; linarith only [hb'.1, hb'.2, hza])
  linarith only [this, h]

/-- **Below `c`**: for `v < c`, `f` is at most `c` and at least every binary32 below `c`. -/
private theorem sideM_dn {a f b : ℝ} {c : Binary32} {m : Mode} (hc : Fin32 c)
    (hcv : val c = Model.roundAt fmt a m) (hac : a < val c) (hb : |a - f| ≤ b)
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    f ≤ val c ∧ ∀ z : Binary32, Fin32 z → val z < val c → val z ≤ f := by
  by_cases hf : val c = f
  · exact ⟨hf.ge, fun z _ h => hf ▸ h.le⟩
  have hcf : b < |val c - f| := by
    by_contra h; exact hf (hp c hc (not_lt.1 h))
  have hb' := abs_le.1 hb
  have h1 : f ≤ val c := by
    by_contra h
    rw [not_le] at h
    rw [abs_of_neg (by linarith only [h])] at hcf
    linarith only [hcf, hb'.1, hb'.2, hac]
  refine ⟨h1, fun z hz hzc => ?_⟩
  by_contra h
  rw [not_le] at h
  have hza := gap_dn hcv hz hzc
  have := hp z hz (by rw [abs_of_pos (by linarith only [h])]; linarith only [hb'.1, hb'.2, hza])
  linarith only [this, h]

/-! ## The ends -/

set_option maxRecDepth 8000 in
/-- **The ends enclose `f`** in any mode, from where `f` lies against `c = rnd(v)` in `m`: on the
side of `v`, up to the next binary32 beyond `c`. -/
theorem tailM_encl_of (m : Mode) {v : Binary64} {f : ℝ} (hv : F64.Fin64 v)
    (hc : Fin32 (F64.rndM m v)) (h0 : F64.val v = 0 ∨ val (F64.rndM m v) ≠ 0)
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ))
    (heq : F64.val v = val (F64.rndM m v) → val (F64.rndM m v) = f)
    (hup : val (F64.rndM m v) < F64.val v →
      val (F64.rndM m v) ≤ f ∧ ∀ z : Binary32, Fin32 z → val (F64.rndM m v) < val z → f ≤ val z)
    (hdn : F64.val v < val (F64.rndM m v) →
      f ≤ val (F64.rndM m v) ∧ ∀ z : Binary32, Fin32 z → val z < val (F64.rndM m v) → val z ≤ f) :
    Encl (tailFM m v).1 (tailFM m v).2.1 f := by
  unfold tailFM
  dsimp only
  obtain ⟨fe, se⟩ := sub_rndM_sign m hv hc hr
  obtain ⟨s0, sp, sn⟩ := se
  set c := F64.rndM m v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c))) with hwe
  obtain ⟨t0, tp, tn⟩ := F64.steps we _ (F64.and_mask we)
  have hw := bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, n1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, p1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 n1 p0 p1
  by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
  · -- `[c, c]`
    obtain ⟨d0, u0⟩ := t0 hz
    have hcf : val c = f := heq (by linarith only [s0 hz])
    have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
    rw [u0, d0, e0]
    by_cases hs : ExecFloat.Binary.toNatBits c < 2 ^ 31
    · rw [n0 hs, sub_zero, add_zero, word32_eq]; exact hcf ▸ encl_self hc
    · rw [n1 (by omega), sub_zero, sub_zero, add_zero, word32_eq]; exact hcf ▸ encl_self hc
  have c0 : val c ≠ 0 := by
    rcases h0 with h0 | h0
    · intro hc0
      apply hz
      by_contra hne
      by_cases hlt : we < 0x8000000000000000#64
      · have := sp hne hlt; rw [h0, hc0] at this; linarith only [this]
      · have := sn hne hlt; rw [h0, hc0] at this; linarith only [this]
    · exact h0
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  by_cases hlt : we < 0x8000000000000000#64
  · -- `v > c`: `[c, c⁺]`
    obtain ⟨d0, u1⟩ := tp hz hlt
    obtain ⟨h1, h2⟩ := hup (by linarith only [sp hz hlt])
    rw [u1, d0, e0, e1]
    rcases lt_or_gt_of_ne c0 with cn | cp
    · have ws := word_neg hc cn
      rw [n1 ws, p1 ws, sub_zero, sub_zero, word32_eq]
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 1 by bv_omega,
        word32_sub_one (by omega) hw]
      obtain ⟨fN, lN, aN⟩ := next_neg hc cn
      exact encl_up hc (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) h1 h2
    · obtain ⟨w0, w1⟩ := word_pos hc cp
      rw [n0 (by omega), p0 (by omega), sub_zero, word32_eq, word32_add_one (by omega)]
      obtain ⟨a1, a2⟩ := next_spec hc cp
      exact encl_up hc a1 a2 h1 h2
  · -- `v < c`: `[c⁻, c]`
    obtain ⟨d1, u0⟩ := tn hz hlt
    obtain ⟨h1, h2⟩ := hdn (by linarith only [sn hz hlt])
    rw [u0, d1, e0, e1]
    rcases lt_or_gt_of_ne c0 with cn | cp
    · have ws := word_neg hc cn
      rw [n1 ws, p1 ws, sub_zero, add_zero, word32_eq]
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + 1 by bv_omega,
        word32_add_one (by
        have h1 := (fin_iff_word c).1 hc; have h2 := bits32_lt c
        generalize ExecFloat.Binary.toNatBits c = w at h1 h2 ⊢; omega)]
      obtain ⟨a1, a2⟩ := prev_neg hc cn
      exact encl_dn hc a1 a2 h1 h2
    · obtain ⟨w0, w1⟩ := word_pos hc cp
      rw [n0 (by omega), p0 (by omega), add_zero, word32_eq, word32_sub_one w0 hw]
      obtain ⟨fP, -, lP, aP⟩ := prev_spec (.inl ⟨hc, cp⟩)
      exact encl_dn hc (.inr ⟨fP, lP hc⟩) (fun z hz hzc => ⟨fP, aP z hz (.inr hzc)⟩) h1 h2

/-- **The ends enclose `f`** in any mode: when the kernel value `v` is within `b` of `f`, no
binary32 other than `f` lies within `b` of `f`, and `c = rnd(v)` in `m` is finite and nonzero
unless `v` is zero. -/
theorem tailM_encl (m : Mode) {v : Binary64} {f b : ℝ} (hv : F64.Fin64 v)
    (hc : Fin32 (F64.rndM m v)) (hcv : val (F64.rndM m v) = Model.roundAt fmt (F64.val v) m)
    (h0 : F64.val v = 0 ∨ val (F64.rndM m v) ≠ 0) (hb : |F64.val v - f| ≤ b)
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ))
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    Encl (tailFM m v).1 (tailFM m v).2.1 f :=
  tailM_encl_of m hv hc h0 hr (fun e => hp _ hc (by rw [← e]; exact hb))
    (fun h => sideM_up hc hcv h hb hp) (fun h => sideM_dn hc hcv h hb hp)

set_option maxRecDepth 8000 in
/-- **The zero ends of `tailFM` have the sign of `c`**, as for `tailF` (`tail_sign`). -/
theorem tailM_sign (m : Mode) {v : Binary64} (hc : Fin32 (F64.rndM m v)) :
    (0 < val (F64.rndM m v) → signBit (tailFM m v).1 = false) ∧
      (val (F64.rndM m v) < 0 → signBit (tailFM m v).2.1 = true) := by
  unfold tailFM
  dsimp only
  set c := F64.rndM m v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F64.sub64M m v (F64.extM m c))) with hwe
  obtain ⟨t0, tp, tn⟩ := F64.steps we _ (F64.and_mask we)
  have hw := bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, n1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, p1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 n1 p0 p1
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  refine ⟨fun cp => ?_, fun cn => ?_⟩
  · obtain ⟨w0, w1⟩ := word_pos hc cp
    have hs : ExecFloat.Binary.toNatBits c < 2 ^ 31 := by omega
    have hdn : ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 0 ∨
        ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 1 := by
      by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
      · exact .inl (t0 hz).1
      by_cases hlt : we < 0x8000000000000000#64
      · exact .inl (tp hz hlt).1
      · exact .inr (tn hz hlt).1
    rcases hdn with hd | hd
    · rw [hd, e0, n0 hs, sub_zero, word32_eq]
      unfold signBit; simp only [decide_eq_false_iff_not]; omega
    · rw [hd, e1, p0 hs, word32_sub_one w0 hw, signBit_word _ (by omega)]
      simp only [decide_eq_false_iff_not]; omega
  · have ws := word_neg hc cn
    have wz : ExecFloat.Binary.toNatBits c % 2 ^ 31 ≠ 0 := by
      intro h; exact absurd ((val_word_sign c hc).2.2.2 h) (ne_of_lt cn)
    have hup : (((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) -
          ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 0 ∨
        (((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) -
          ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 1 := by
      by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
      · exact .inl (t0 hz).2
      by_cases hlt : we < 0x8000000000000000#64
      · exact .inr (tp hz hlt).2
      · exact .inl (tn hz hlt).2
    rcases hup with hu | hu
    · rw [hu, e0, n1 ws, sub_zero, add_zero, word32_eq]
      unfold signBit; simp only [decide_eq_true_eq]; omega
    · rw [hu, e1, p1 ws, show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 1 by bv_omega,
        word32_sub_one (by omega) hw, signBit_word _ (by omega)]
      simp only [decide_eq_true_eq]; omega

/-- **The ends of `tailFM` enclose `f` strictly** in any mode, when the kernel value `v` lies within
`b` of `f` and no binary32 lies within `b` of `f`. -/
theorem tailM_enclX (m : Mode) {v : Binary64} {f b : ℝ} (hv : F64.Fin64 v)
    (hc : Fin32 (F64.rndM m v)) (hcv : val (F64.rndM m v) = Model.roundAt fmt (F64.val v) m)
    (h0 : F64.val v = 0 ∨ val (F64.rndM m v) ≠ 0) (hb : |F64.val v - f| ≤ b)
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ))
    (hs : ∀ y : Binary32, Fin32 y → b < |val y - f|) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 f := by
  have hE := tailM_encl m hv hc hcv h0 hb hr (fun y hy hyb => absurd hyb (not_le.2 (hs y hy)))
  have hn : ∀ z : Binary32, Fin32 z → val z ≠ f := fun z hz e => by
    have := hs z hz; rw [e, sub_self, abs_zero] at this; linarith [abs_nonneg (F64.val v - f)]
  -- `c` has the sign of `f`
  have cs : (0 < f → 0 < val (F64.rndM m v)) ∧ (f < 0 → val (F64.rndM m v) < 0) := by
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · by_contra hn'
      push Not at hn'
      have hv0 : 0 < F64.val v := by
        by_contra hv0; push Not at hv0
        obtain ⟨z, zf, zv⟩ := exists_zero
        have := hs z zf; rw [zv, zero_sub, abs_neg, abs_of_pos hf] at this
        have := (abs_le.1 hb).1; linarith
      have := Model.roundAt_mono fmt hv0.le m; rw [Model.roundAt_zero _ m, ← hcv] at this
      rcases h0 with h0 | h0
      · linarith
      · exact h0 (le_antisymm hn' this)
    · by_contra hn'
      push Not at hn'
      have hv0 : F64.val v < 0 := by
        by_contra hv0; push Not at hv0
        obtain ⟨z, zf, zv⟩ := exists_zero
        have := hs z zf; rw [zv, zero_sub, abs_neg, abs_of_neg hf] at this
        have := (abs_le.1 hb).2; linarith
      have := Model.roundAt_mono fmt hv0.le m; rw [Model.roundAt_zero _ m, ← hcv] at this
      rcases h0 with h0 | h0
      · linarith
      · exact h0 (le_antisymm this hn')
  obtain ⟨sl, sh⟩ := tailM_sign m (v := v) hc
  exact enclX_of hE hn (fun hf _ _ => sl (cs.1 hf)) (fun hf _ _ => sh (cs.2 hf))

/-- A binary32 value exactly at the kernel value: the ends are `[c, c]`, which enclose it
strictly. -/
theorem tailM_exact (m : Mode) {v : Binary64} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndM m v))
    (hcv : val (F64.rndM m v) = Model.roundAt fmt (F64.val v) m) (hg : OnGrid (F64.val v))
    (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ)) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 (F64.val v) := by
  have he : val (F64.rndM m v) = F64.val v := by
    rw [hcv]; exact Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg) m
  have hE := tailM_encl m hv hc hcv (by
      by_cases h : F64.val v = 0
      · exact .inl h
      · exact .inr (by rw [he]; exact h)) (b := 0) (by rw [sub_self, abs_zero])
    hr (fun y _ hy => by rw [abs_nonpos_iff, sub_eq_zero] at hy; exact hy)
  refine ⟨hE, fun hne => absurd ?_ hne, fun hf _ _ => ?_, fun hf _ _ => ?_⟩
  · -- the difference is zero: equal ends
    obtain ⟨-, se⟩ := sub_rndM_sign m hv hc hr
    rw [he, sub_self] at se
    unfold tailFM
    dsimp only
    set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (F64.sub64M m v (F64.extM m (F64.rndM m v)))) with hwe
    obtain ⟨t0, -, -⟩ := F64.steps we _ (F64.and_mask we)
    have hz : we &&& 0x7fffffffffffffff#64 = 0 := by
      by_contra hz
      by_cases hlt : we < 0x8000000000000000#64
      · exact lt_irrefl _ (se.2.1 hz hlt)
      · exact lt_irrefl _ (se.2.2 hz hlt)
    obtain ⟨d0, u0⟩ := t0 hz
    rw [u0, d0]
    have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
    rw [e0]
    have hx : ∀ a : BitVec 32, ((0 : BitVec 32) ^^^ a) - a = 0 := fun a => by
      rw [show (0 : BitVec 32) = 0#32 from rfl, BitVec.zero_xor, sub_self]; rfl
    rw [hx, sub_zero, add_zero]
  · exact (tailM_sign m hc).1 (by rw [he]; exact hf)
  · exact (tailM_sign m hc).2 (by rw [he]; exact hf)

/-! ## No binary32 between `v` and `f` -/

/-- **The ends enclose `f` strictly** in any mode when every finite binary32 lies on one side of
both `v` and `f`, and `c = rnd(v)` in `m` is nonzero. -/
theorem tailM_enclX_gap (m : Mode) {v : Binary64} {f : ℝ} (hv : F64.Fin64 v)
    (hc : Fin32 (F64.rndM m v)) (hcv : val (F64.rndM m v) = Model.roundAt fmt (F64.val v) m)
    (h0 : val (F64.rndM m v) ≠ 0) (hr : |F64.val v - val (F64.rndM m v)| ≤ 2 ^ (1023 : ℤ))
    (hG : ∀ y : Binary32, Fin32 y → (val y < f ∧ val y < F64.val v) ∨ (f < val y ∧ F64.val v < val y)) :
    EnclX (tailFM m v).1 (tailFM m v).2.1 f := by
  have hE := tailM_encl_of (f := f) m hv hc (.inr h0) hr
    (fun e => by rcases hG _ hc with h | h <;> linarith only [h.2, e])
    (fun h => by
      refine ⟨?_, fun z hz hcz => ?_⟩
      · rcases hG _ hc with h' | h'
        · exact h'.1.le
        · linarith only [h'.2, h]
      · rcases hG z hz with h' | h'
        · linarith only [gap_up hcv hz hcz, h'.2]
        · exact h'.1.le)
    (fun h => by
      refine ⟨?_, fun z hz hzc => ?_⟩
      · rcases hG _ hc with h' | h'
        · linarith only [h'.2, h]
        · exact h'.1.le
      · rcases hG z hz with h' | h'
        · exact h'.1.le
        · linarith only [gap_dn hcv hz hzc, h'.2])
  have hn : ∀ z : Binary32, Fin32 z → val z ≠ f := fun z hz e => by
    rcases hG z hz with h | h <;> linarith only [h.1, e]
  obtain ⟨z0, zf, zv⟩ := exists_zero
  have cs : (0 < f → 0 < val (F64.rndM m v)) ∧ (f < 0 → val (F64.rndM m v) < 0) := by
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · rcases hG z0 zf with h | h
      · have := Model.roundAt_mono fmt (le_of_lt (zv ▸ h.2)) m
        rw [Model.roundAt_zero _ m, ← hcv] at this
        exact lt_of_le_of_ne this (Ne.symm h0)
      · linarith only [h.1, hf, zv]
    · rcases hG z0 zf with h | h
      · linarith only [h.1, hf, zv]
      · have := Model.roundAt_mono fmt (le_of_lt (zv ▸ h.2)) m
        rw [Model.roundAt_zero _ m, ← hcv] at this
        exact lt_of_le_of_ne this h0
  obtain ⟨sl, sh⟩ := tailM_sign m (v := v) hc
  exact enclX_of hE hn (fun hf _ _ => sl (cs.1 hf)) (fun hf _ _ => sh (cs.2 hf))

end Mathri.F32
