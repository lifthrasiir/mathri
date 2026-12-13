/-
The fast reduction of the correctly rounded `sinf` (`Mathri.Sin.F32.CR.Fast`) in a rounding mode
`m`, with a correction of the index (`crRedFM`):

    xd = (double)x
    kf = xd·MK + C;  k = kf - C       (k: an integer K0 with |xd·MK - K0| ≤ 1 + 2^-26)
    z  = xd·MHI - k;  p = xd·MLO;  t0 = z + p
    t0 > 1/2:   t = (z - 1) + p, index + 1
    t0 < -1/2:  t = (z + 1) + p, index - 1
    otherwise:  t = t0

In round-to-nearest `kf - C` is the integer nearest to `xd·MK`; in a directed mode it may be its
neighbour, and the reduced argument `t0` reaches `±1`, out of the range of the polynomials. The
correction brings it back within `1/2 + 2^-20`. For `|x| ≥ 2^-7`, `z` and `z ∓ 1` are exact (they
lie on the grid of `2^-52`), so `t` has one rounding: within `2u·|T| + 2^-74·|x|` of the exact
`T` (`crRedM_spec`); below `2^-7` the roundings of `z` and `z ∓ 1` add `2^-48`, small against
`|sin x| ≥ 2^-13`.
-/
module

public import Mathri.Sin.F32.AnyMode.Core
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1/2`, `-1/2`, `1`, `-1` in binary64. -/
def wRHalf : Nat := 0x3fe0000000000000
def wRMHalf : Nat := 0xbfe0000000000000
def wROne : Nat := 0x3ff0000000000000
def wRMOne : Nat := 0xbff0000000000000

set_option maxRecDepth 10000 in
theorem redM_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wRHalf : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wRHalf : Binary64) = ((1 / 2 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wRMHalf : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wRMHalf : Binary64) = ((-1 / 2 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wROne : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wROne : Binary64) = ((1 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wRMOne : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wRMOne : Binary64) = ((-1 : ℚ) : ℝ)) :=
  ⟨F64.of_decodes (by decide +kernel), F64.of_decodes (by decide +kernel),
    F64.of_decodes (by decide +kernel), F64.of_decodes (by decide +kernel)⟩

section
variable (m : Mode) (x : Binary32)

/-- `kf = xd·MK + C` in the mode `m`. -/
def redKfM : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMK) m)
    (ExecFloat.Binary.ofNatBits wC) m

/-- `z = xd·MHI - (kf - C)` in the mode `m`. -/
def redZM : Binary64 :=
  ExecFloat.Binary.sub (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMHI) m)
    (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m) m

/-- `p = xd·MLO` in the mode `m`. -/
def redPM : Binary64 := ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMLO) m

/-- `t0 = z + p` in the mode `m`. -/
def redT0M : Binary64 := ExecFloat.Binary.add (redZM m x) (redPM m x) m

/-- The index before the correction. -/
def redI0M : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redKfM m x))).setWidth 32

/-- The fast reduction in the mode `m`: the reduced argument, corrected into `[-1/2, 1/2]`, and
the table index. -/
def crRedFM : Binary64 × BitVec 32 :=
  (if (ExecFloat.Binary.ofNatBits wRHalf : Binary64) < redT0M m x then
      ExecFloat.Binary.add (ExecFloat.Binary.sub (redZM m x) (ExecFloat.Binary.ofNatBits wROne) m)
        (redPM m x) m
    else if redT0M m x < (ExecFloat.Binary.ofNatBits wRMHalf : Binary64) then
      ExecFloat.Binary.add (ExecFloat.Binary.sub (redZM m x) (ExecFloat.Binary.ofNatBits wRMOne) m)
        (redPM m x) m
    else redT0M m x,
   if (ExecFloat.Binary.ofNatBits wRHalf : Binary64) < redT0M m x then redI0M m x + 1#32
    else if redT0M m x < (ExecFloat.Binary.ofNatBits wRMHalf : Binary64) then redI0M m x - 1#32
    else redI0M m x)

end

/-- The integer of `kf`: within `1 + 2^-26` of `x·MK`, exact after `- C`, and the index. -/
theorem redM_kf (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K0 : ℤ, (redI0M m x).toNat % 256 = (K0 % 256).toNat ∧
      Fin64 (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m) ∧
      val (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m) = K0 ∧
      |F32.val x * (5734161139222659 / 140737488355328) - K0| ≤ 1 + 1 / 2 ^ 26 := by
  obtain ⟨-, -, ⟨hMKf, hMKv⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hMKv hCv
  obtain ⟨hxdf, hxdv⟩ := extM_spec m hx
  set X := F32.val x
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  have hXMK : |X * (5734161139222659 / 140737488355328)| ≤ 42729467 := by
    refine (abs_mul_le_const (by norm_num) hX20).trans ?_; norm_num
  obtain ⟨hpf, hpe⟩ := mulM_err m hxdf hMKf (by
    rw [hxdv, hMKv]; exact fin_le (by linarith only [hXMK]))
  rw [hxdv, hMKv] at hpe
  set p := val (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMK) m)
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have hu : u = 1 / 9007199254740992 := u_eq
  have hpe' : |p - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 26 := by
    rw [hu] at hpe
    have h2 : 2 * (1 / 9007199254740992) * |X * (5734161139222659 / 140737488355328)| ≤
        2 * (1 / 9007199254740992) * 42729467 := mul_le_mul_of_nonneg_left hXMK (by norm_num)
    linarith only [h2, hη, hpe]
  have hpb : |p| ≤ 42729468 := by
    have := abs_le_of_sub hpe'; linarith only [this, hXMK]
  obtain ⟨hkff, hkfv⟩ := addM_spec m hpf hCf (by
    rw [hCv]; refine fin_le ?_
    have := abs_add_le p 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at this
    linarith only [this, hpb])
  rw [hCv] at hkfv
  have hkfd : redKfM m x = ExecFloat.Binary.add
      (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMK) m)
      (ExecFloat.Binary.ofNatBits wC) m := rfl
  rw [← hkfd] at hkff hkfv
  set z := p + 6755399441055744 with hz
  have hz0 : (6755399441055744 : ℝ) - 42729468 ≤ z := by linarith only [hz, (abs_le.mp hpb).1]
  have hzb : z ≤ 6755399441055744 + 42729468 := by linarith only [hz, (abs_le.mp hpb).2]
  -- between the two integers around `z`
  set g := ⌊z⌋ with hg
  have hg1 : (g : ℝ) ≤ z := Int.floor_le z
  have hg2 : z < g + 1 := Int.lt_floor_add_one z
  have hgb : |g| < 2 ^ 53 - 1 := by
    have : |(g : ℝ)| < 2 ^ 53 - 1 := by rw [abs_lt]; constructor <;> linarith only [hg1, hg2, hz0, hzb]
    exact_mod_cast this
  have hg0 : OnGrid (g : ℝ) := onGrid_int g (by omega)
  have hg1' : OnGrid ((g : ℝ) + 1) := by
    have := onGrid_int (g + 1) (by rw [abs_lt] at hgb ⊢; omega); push_cast at this; exact this
  obtain ⟨hb1, hb2⟩ := roundAtM_between m hg0 hg1' hg1 hg2.le
  rw [← hkfv] at hb1 hb2
  have hkfn : |val (redKfM m x) - z| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hb1, hb2, hg1, hg2]
  have hkfr : 4503599627370496 ≤ val (redKfM m x) ∧ val (redKfM m x) < 9007199254740992 := by
    rw [abs_le] at hkfn
    constructor <;> linarith only [hz0, hzb, hkfn.1, hkfn.2]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (redKfM m x) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr.1])]; norm_num; linarith only [hkfr.1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K0 : ℤ := N - 6755399441055744 with hK0
  have hKp : |(K0 : ℝ) - p| ≤ 1 := by
    rw [hK0]; push_cast; rw [← hN]
    have : val (redKfM m x) - 6755399441055744 - p = val (redKfM m x) - z := by rw [hz]; ring
    rw [this]; exact hkfn
  have hKb : |(K0 : ℝ)| ≤ 42729469 := by
    rw [abs_le] at hKp hpb ⊢
    constructor <;> linarith only [hKp.1, hKp.2, hpb.1, hpb.2]
  have hKz : |K0| < 2 ^ 53 := by
    have : |(K0 : ℝ)| < 2 ^ 53 := by linarith only [hKb]
    exact_mod_cast this
  have hNK : (N : ℝ) - 6755399441055744 = K0 := by rw [hK0]; push_cast; ring
  obtain ⟨hkf', hkv⟩ := subM_exact m hkff hCf (by
    rw [hCv, hN, hNK]; exact fin_le (by linarith only [hKb])) (by
    rw [hCv, hN, hNK]; exact onGrid_int K0 hKz)
  refine ⟨K0, ?_, hkf', by rw [hkv, hCv, hN, hNK], ?_⟩
  · have hw := toNatBits_int (redKfM m x) hkff N hN hNr hNr'
    unfold redI0M
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : ExecFloat.Binary.toNatBits (redKfM m x) % 2 ^ 64 % 2 ^ 32 % 256 =
        ExecFloat.Binary.toNatBits (redKfM m x) % 256 := by omega
    rw [h1]
    omega
  · have e : X * (5734161139222659 / 140737488355328) - K0 =
        (X * (5734161139222659 / 140737488355328) - p) + (p - K0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have q1 : |X * (5734161139222659 / 140737488355328) - p| =
        |p - X * (5734161139222659 / 140737488355328)| := abs_sub_comm _ _
    have q2 : |p - K0| = |(K0 : ℝ) - p| := abs_sub_comm _ _
    linarith only [hpe', hKp, q1, q2]

/-- `z = xd·MHI - K0`: within `2^-51` of `Zr = x·MHI - K0`, `|Zr| ≤ 1 + 2^-4`, and from `2^-7` on
exact, on the grid of `2^-52`. -/
theorem redM_z (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 2 ^ 20)
    {K0 : ℤ} (hkf : Fin64 (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m))
    (hkv : val (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m) = K0)
    (hK : |F32.val x * (5734161139222659 / 140737488355328) - K0| ≤ 1 + 1 / 2 ^ 26) :
    Fin64 (redZM m x) ∧ |F32.val x * (170891319 / 4194304) - K0| ≤ 1 + 1 / 16 ∧
      |val (redZM m x) - (F32.val x * (170891319 / 4194304) - K0)| ≤ 1 / 2 ^ 51 ∧
      (1 / 128 ≤ |F32.val x| → ∃ n : ℤ, F32.val x * (170891319 / 4194304) - K0 = n * 2 ^ (-52 : ℤ) ∧
        val (redZM m x) = F32.val x * (170891319 / 4194304) - K0) := by
  obtain ⟨⟨hMHf, hMHv⟩, -, -, -⟩ := crRed_consts
  push_cast at hMHv
  obtain ⟨hxdf, hxdv⟩ := extM_spec m hx
  set X := F32.val x with hXdef
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  have hgX := F32.onGrid_val hx
  obtain ⟨hzhf, hzhv⟩ := mulM_exact m hxdf hMHf (by
    rw [hxdv, hMHv]; refine fin_le ((abs_mul_le_const (by norm_num) hX20).trans ?_); norm_num)
    (by rw [hxdv, hMHv]; exact onGrid_mul_MHI hgX)
  rw [hxdv, hMHv] at hzhv
  have hXd : |X * (170891319 / 4194304) - X * (5734161139222659 / 140737488355328)| ≤
      1048576 * (3553149 / 140737488355328) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hX20 (by norm_num) (abs_nonneg _) (by norm_num)
  have hdb : |X * (170891319 / 4194304) - K0| ≤ 1 + 1 / 16 := by
    have e : X * (170891319 / 4194304) - K0 = (X * (170891319 / 4194304) -
        X * (5734161139222659 / 140737488355328)) +
        (X * (5734161139222659 / 140737488355328) - K0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : (1048576 : ℝ) * (3553149 / 140737488355328) ≤ 1 / 32 := by norm_num
    linarith only [this, hXd, hK]
  have hzd : redZM m x = ExecFloat.Binary.sub
      (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMHI) m)
      (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m) m := rfl
  have hr : |val (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMHI) m) -
      val (ExecFloat.Binary.sub (redKfM m x) (ExecFloat.Binary.ofNatBits wC) m)| ≤
      2 ^ (1023 : ℤ) := by
    rw [hzhv, hkv]; exact fin_le (by linarith only [hdb])
  obtain ⟨hzf, hze⟩ := subM_err m hzhf hkf hr
  rw [hzhv, hkv] at hze
  rw [← hzd] at hzf hze
  refine ⟨hzf, hdb, ?_, ?_⟩
  · have hu : u = 1 / 9007199254740992 := u_eq
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    rw [hu] at hze
    have : 2 * (1 / 9007199254740992) * |X * (170891319 / 4194304) - K0| ≤
        2 * (1 / 9007199254740992) * (1 + 1 / 16) := mul_le_mul_of_nonneg_left hdb (by norm_num)
    linarith only [this, hze, hη]
  · intro hX7
    rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num] at hX7
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hgX (-7) hX7
    have e1 : X * (170891319 / 4194304) - K0 = ((n * 170891319 - K0 * 2 ^ 52 : ℤ) : ℝ) *
        2 ^ (-52 : ℤ) := by
      rw [hXdef, hn]; push_cast
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num,
        show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]
      field_simp; ring
    have hb : |n * 170891319 - K0 * 2 ^ 52| < 2 ^ 53 := by
      have e : (X * (170891319 / 4194304) - K0) * 2 ^ 52 = ((n * 170891319 - K0 * 2 ^ 52 : ℤ) : ℝ) := by
        rw [e1, mul_assoc, show (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 by norm_num, mul_one]
      have : |((n * 170891319 - K0 * 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
        have := mul_le_mul_of_nonneg_right hdb (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
        linarith only [this]
      exact_mod_cast this
    refine ⟨_, e1, ?_⟩
    obtain ⟨-, hv⟩ := subM_exact m hzhf hkf hr (by
      rw [hzhv, hkv, e1]; exact onGrid_of_int _ _ hb (by norm_num))
    rw [hzhv, hkv] at hv
    rw [hzd]; exact hv

/-- The last addition `t = zs + p`, for `zs` within `ez` of `Zs`: within `2u·|T| + 2ez + 2^-75·|x|`
of `T = Zs + x·(128/π - MHI)`. -/
theorem redM_tail (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) {zs : Binary64} (hzf : Fin64 zs) {Zs ez : ℝ} (hez0 : 0 ≤ ez)
    (hez1 : ez ≤ 1) (hZs : |Zs| ≤ 2) (hze : |val zs - Zs| ≤ ez) :
    Fin64 (ExecFloat.Binary.add zs (redPM m x) m) ∧
      |val (ExecFloat.Binary.add zs (redPM m x) m) -
          (Zs + F32.val x * (128 / Real.pi - 170891319 / 4194304))| ≤
        2 * u * |Zs + F32.val x * (128 / Real.pi - 170891319 / 4194304)| +
          (2 * ez + |F32.val x| / 2 ^ 75) := by
  obtain ⟨-, ⟨hMLf, hMLv⟩, -, -⟩ := crRed_consts
  push_cast at hMLv
  obtain ⟨hxdf, hxdv⟩ := extM_spec m hx
  set X := F32.val x
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  have hMLOb : |X * (-7630330137689483 / 302231454903657293676544)| ≤ 1 / 2 ^ 5 :=
    (abs_mul_le_const' hX20).trans (by norm_num)
  obtain ⟨hpf, hpe⟩ := mulM_err m hxdf hMLf (by
    rw [hxdv, hMLv]; exact fin_le (by linarith only [hMLOb]))
  rw [hxdv, hMLv] at hpe
  have hpd : redPM m x = ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wMLO) m := rfl
  rw [← hpd] at hpf hpe
  set p := val (redPM m x)
  have hu : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have hη0 : 0 ≤ η := by positivity
  have hMLOx : |X * (-7630330137689483 / 302231454903657293676544)| =
      |X| * (7630330137689483 / 302231454903657293676544) := by rw [abs_mul]; norm_num
  rw [hu, hMLOx] at hpe
  have hX0 := abs_nonneg X
  have hpX : 1 / 4503599627370496 * (|X| * (7630330137689483 / 302231454903657293676544)) ≤
      |X| * (1 / 2 ^ 77) := by
    rw [mul_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) hX0
  have hpb : |p| ≤ 1 := by
    have := abs_le_of_sub hpe
    have h2 : |X| * (1 / 2 ^ 77) ≤ 1 := by nlinarith only [hX20, hX0]
    rw [hMLOx] at hMLOb
    linarith only [this, hMLOb, hpX, h2, hη, hMLOx]
  obtain ⟨hip1, hip2⟩ := ip_bounds
  unfold ipLo at hip1
  unfold ipHi at hip2
  push_cast at hip1 hip2
  have hμ : |X * (170891319 / 4194304 + -7630330137689483 / 302231454903657293676544 -
      128 / Real.pi)| ≤ |X| * (1 / 2 ^ 79) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ hX0
    rw [abs_le]; constructor <;> linarith only [hip1, hip2]
  set T := Zs + X * (128 / Real.pi - 170891319 / 4194304) with hT
  have hwT : |val zs + p - T| ≤ ez + (|X| * (1 / 2 ^ 77) + 2 * η) + |X| * (1 / 2 ^ 79) := by
    have e : val zs + p - T = (val zs - Zs) +
        (p - X * (-7630330137689483 / 302231454903657293676544)) +
        X * (170891319 / 4194304 + -7630330137689483 / 302231454903657293676544 -
          128 / Real.pi) := by rw [hT]; ring
    rw [e]; refine (abs_add_three _ _ _).trans ?_; linarith only [hze, hpe, hμ, hpX]
  have hzsb : |val zs| ≤ 3 := by have := abs_le_of_sub hze; linarith only [this, hZs, hez1]
  obtain ⟨htf, hte⟩ := addM_err m hzf hpf (fin_le (by
    have := abs_add_le (val zs) p; linarith only [this, hzsb, hpb]))
  rw [hu] at hte
  refine ⟨htf, ?_⟩
  have hw := abs_le_of_sub hwT
  have h1 : 1 / 4503599627370496 * |val zs + p| ≤ 1 / 4503599627370496 *
      (|T| + (ez + (|X| * (1 / 2 ^ 77) + 2 * η) + |X| * (1 / 2 ^ 79))) :=
    mul_le_mul_of_nonneg_left hw (by norm_num)
  have hηX : η ≤ |X| * (1 / 2 ^ 188) := by
    have : (1 : ℝ) / 2 ^ 200 = 1 / 4096 * (1 / 2 ^ 188) := by norm_num
    rw [this] at hη
    exact hη.trans (mul_le_mul_of_nonneg_right hlo (by norm_num))
  have e2 : val (ExecFloat.Binary.add zs (redPM m x) m) - T =
      (val (ExecFloat.Binary.add zs (redPM m x) m) - (val zs + p)) + (val zs + p - T) := by ring
  rw [e2, hu]
  refine (abs_add_le _ _).trans ?_
  generalize |X| = AX at *
  generalize |T| = AT at *
  linarith only [h1, hte, hwT, hηX, hη0, hez0, hX0]

/-- `zs = z - σ` (`σ = ±1`, of the sign of `Zr`): within `2^-49` of `Zr - σ`, exact when `z` is. -/
theorem redM_shift (m : Mode) {z c : Binary64} (hzf : Fin64 z) (hcf : Fin64 c) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hcv : val c = σ) {Zr : ℝ} (hZb : |Zr| ≤ 1 + 1 / 16) (hpos : 0 < σ * Zr)
    (hze : |val z - Zr| ≤ 1 / 2 ^ 51) :
    Fin64 (ExecFloat.Binary.sub z c m) ∧ |val (ExecFloat.Binary.sub z c m) - (Zr - σ)| ≤ 1 / 2 ^ 49 ∧
      ((∃ n : ℤ, Zr = n * 2 ^ (-52 : ℤ)) → val z = Zr → val (ExecFloat.Binary.sub z c m) = Zr - σ) := by
  have hσa : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hZs : |Zr - σ| ≤ 1 := by
    rcases hσ with h | h <;> rw [h] at hpos ⊢ <;> push_cast at hpos ⊢ <;>
      rw [abs_le] at hZb ⊢ <;> constructor <;> linarith
  have hzb : |val z - σ| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val z - σ) (Zr - σ)
    rw [show val z - σ - (Zr - σ) = val z - Zr by ring] at this
    linarith only [this, hze, hZs]
  have hr : |val z - val c| ≤ 2 ^ (1023 : ℤ) := by rw [hcv]; exact fin_le (by linarith only [hzb])
  obtain ⟨hf, he⟩ := subM_err m hzf hcf hr
  rw [hcv] at he
  refine ⟨hf, ?_, ?_⟩
  · have hu : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    rw [hu] at he
    have e : val (ExecFloat.Binary.sub z c m) - (Zr - σ) =
        (val (ExecFloat.Binary.sub z c m) - (val z - σ)) + (val z - Zr) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 4503599627370496 * |val z - σ| ≤ 1 / 4503599627370496 * 2 :=
      mul_le_mul_of_nonneg_left hzb (by norm_num)
    linarith only [this, he, hze, hη]
  · rintro ⟨n, hn⟩ hzv
    have e : Zr - σ = ((n - σ * 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      rw [hn, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]; push_cast; ring
    have hb : |n - σ * 2 ^ 52| < 2 ^ 53 := by
      have e2 : (Zr - σ) * 2 ^ 52 = ((n - σ * 2 ^ 52 : ℤ) : ℝ) := by
        rw [e, mul_assoc, show (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 by norm_num, mul_one]
      have : |((n - σ * 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [← e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
        have := mul_le_mul_of_nonneg_right hZs (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
        linarith only [this]
      exact_mod_cast this
    obtain ⟨-, hv⟩ := subM_exact m hzf hcf hr (by
      rw [hcv, hzv, e]; exact onGrid_of_int _ _ hb (by norm_num))
    rw [hv, hcv, hzv]

end Mathri.Sin
