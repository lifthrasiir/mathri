/-
`acoshf` by cells (docs/asinhf.md), in any rounding mode: for `1 < x < 8`,

    X = (double)x,  c = the centre of the cell of x,  d = X - c
    r = sqrt(X - 1)·(c0 + … + c3·d³)          arcosh(x) = √(x - 1)·G(x), a cubic for G on each cell

so that `r ≤ arcosh x ≤ r·(1 + 2^-35)` (`acKerM_spec`, from the table's checks `acTabOK`); the program
`acFn` returns `rnd r` where `rnd (r·(1 + 2^-35))` is not above it (`Mathri.Log.LK.bracketIR`), from 8 up runs
the kernel of the logarithms (`acEnd`), and runs the slow program `f` elsewhere and on the other inputs.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Eval
public import Mathri.Asinh.F32.CR.Tab.Cell
public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Asinh.F32.CR.Tab.End
import Mathri.F64.ModeSqrt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (tabAt bracketIR bracketIR_evalM slowIR slowIR_evalM isRound_of_bracket)

/-- `2^-35`. -/
def wC35 : Nat := 0x3dc0000000000000

section
variable (m : Mode) (W : List (BitVec 64))

/-- The kernel on the word `ux` of `x` and `X`, `x` in binary64. -/
def acKerM (ux : BitVec 32) (X : Binary64) : Binary64 :=
  mul64M m (sqrt64M m (sub64M m X (f64w wOne64)))
    (evalC m (tabAt W (ixC ux)) (tabAt W (ixC ux ||| 1#32)) (tabAt W (ixC ux ||| 2#32))
      (tabAt W (ixC ux ||| 3#32)) (sub64M m X (ctrC (bits64 X))))

/-- The upper end `r·(1 + 2^-35)`. -/
def acHiM (r : Binary64) : Binary64 := fma64M m r (f64w wC35) r

/-- `1 < x < 8`. -/
def acTest (ux : BitVec 32) : Bool :=
  decide ((ux - 0x3f800000#32 - 1#32).toNat < (0x017fffff#32).toNat)

def acShell (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if acTest (F32.wordOf x) = true then
    if rndM m (acKerM m W (F32.wordOf x) (extM m x)) <
        rndM m (acHiM m (acKerM m W (F32.wordOf x) (extM m x))) then f x
    else rndM m (acKerM m W (F32.wordOf x) (extM m x))
  else acEnd m f x

end

/-! ## The program -/

/-- The kernel, in the context `[ux, x]`. -/
def acKerIR (W : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  .note (.rem "arcosh x = sqrt(x - 1)*G(x): G is a cubic c0 + c1*d + c2*d^2 + c3*d^3 on each") <|
  .note (.rem "cell of x, d = x - centre of the cell. The row of the cell has 4 words, at idx.") <|
  .let_ "xd" (.ext (v# 1))
  (.let_ "idx" (.and (.shr (.isub (v# 1) (.word 0x3f800000#32)) 15) (.word 0x3fc#32))
  (.note (.rem "The centre of the cell is x with its low 46 bits replaced by 2^45 (the middle") <|
  .note (.rem "of that range), so d is exact.") <|
  .let_ "d" (.sub64 (v# 1) (.ofBits64 (.or (.and (.bits64 (v# 1)) (.word 0xffffc00000000000#64))
      (.word 0x0000200000000000#64))))
    (.note (.rem "r = sqrt(x - 1)*G(x), G by Estrin's scheme with FMA; r <= arcosh x <= r*(1 +") <|
    .note (.rem "2^-35)") <|
    .mul64 (.sqrt64 (.sub64 (v# 2) (.f64 wOne64)))
      (.fma64 (.mul64 (v# 0) (v# 0))
        (.fma64 (v# 0) (.ofBits64 (.table "" W (.or (v# 1) (.word 3#32))))
          (.ofBits64 (.table "" W (.or (v# 1) (.word 2#32)))))
        (.fma64 (v# 0) (.ofBits64 (.table "" W (.or (v# 1) (.word 1#32))))
          (.ofBits64 (.table "" W (v# 1))))))))

theorem acKerIR_evalM (m : Mode) (W : List (BitVec 64)) (ux : BitVec 32) (x : Binary32) :
    (acKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      acKerM m W ux (extM m x) := by
  simp only [acKerIR, Exp.evalM, Env.get]
  rfl

/-- `acoshf` with the table `W` and the slow program `f`. -/
def acFn (W : List (BitVec 64)) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .note (.rem "acoshf, correctly rounded: the cell polynomial for 1 < x < 8, the") <|
    .note (.rem "logarithm of 2x above. The kernel value r is a lower bound of arcosh x within a") <|
    .note (.rem "factor 1 + 2^-35, so where r and r*(1 + 2^-35) round to the same float that") <|
    .note (.rem "float is the result.") <|
    .let_ "ux" (.bits (v# 0))
    (.ite (.expect (.ult (.isub (.isub (v# 0) (.word 0x3f800000#32)) (.word 1#32))
        (.word 0x017fffff#32)) true)
      (bracketIR (acKerIR W) (.fma64 (v# 1) (.f64 wC35) (v# 1)) (slowIR slow f (v# 3)))
      (acEndIR slow f))

/-- **The program in the mode `m` is the model.** -/
theorem acFn_runM (m : Mode) (W : List (BitVec 64)) (f : Fn1) (slow name : String) :
    (acFn W f slow name).runM m = acShell m W (f.runM m) := by
  funext x
  have hb := bracketIR_evalM m (Γ := [.u32, .f32]) (r := acKerIR W)
    (h := .fma64 (v# 1) (.f64 wC35) (v# 1)) (slow := slowIR slow f (v# 3))
    (ρ := .cons (F32.wordOf x) (.cons x .nil)) (acKerIR_evalM m W _ _) rfl
    (slowIR_evalM m slow f _ _)
  have e : (acFn W f slow name).runM m x = if acTest (F32.wordOf x) = true then
      (bracketIR (acKerIR W) (.fma64 (v# 1) (.f64 wC35) (v# 1)) (slowIR slow f (v# 3))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons (F32.wordOf x) (.cons x .nil))
      else (acEndIR slow f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (F32.wordOf x) (.cons x .nil)) := rfl
  rw [e, hb, acEndIR_evalM]
  rfl

/-! ## The error -/

private theorem rnd_le {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_val]; ring
  have h1 : |z| / 2 ^ 52 ≤ B / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
  rw [e] at h
  linarith only [h, h1, hη, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 190 by norm_num]

/-- The words of a row: `4n | k` is `4n + k`. -/
private theorem or_ix {i : BitVec 32} {n k : ℕ} (hi : i.toNat = 4 * n) (hk : k < 4) :
    (i ||| BitVec.ofNat 32 k).toNat = 4 * n + k := by
  rw [BitVec.toNat_or, hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), mul_comm,
    show n * 4 = n <<< 2 by rw [Nat.shiftLeft_eq], ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

private theorem tab_ent {W : List (BitVec 64)} (hW : W.length = 1024) {i : BitVec 32} {k : ℕ}
    (hi : i.toNat = k) (hk : k < 1024) : tabAt W i = ent W k := by
  unfold tabAt ent; rw [hi, hW, Nat.mod_eq_of_lt hk]

/-- `r` against `f = S·y`, on the real numbers. -/
private theorem ac_real {S y s g r f p0 P : ℝ} (hS : 1 / 2 ^ 12 ≤ S) (hy : 1 / 4 ≤ y) (hf : S * y = f)
    (hs : |s - S| ≤ S / 2 ^ 51) (hP : |P - (1 - 1 / 2 ^ 36) * y| ≤ 12 / 2 ^ 40 * y)
    (hp : p0 ≤ 2 * y) (hg : |g - P| ≤ p0 / 2 ^ 49)
    (hr : |r - s * g| ≤ |s * g| / 2 ^ 52 + 1 / 2 ^ 190) :
    r ≤ f * (1 - 3 / 2 ^ 40) ∧ f * (1 - 29 / 2 ^ 40) ≤ r := by
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have y0 : 0 < y := by linarith only [hy]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨P1, P2⟩ := abs_le.1 hP
  obtain ⟨g1, g2⟩ := abs_le.1 hg
  have G1 : g ≤ y * (1 - 7 / 2 / 2 ^ 40) := by linarith only [P2, g2, hp, y0]
  have G2 : y * (1 - 57 / 2 / 2 ^ 40) ≤ g := by linarith only [P1, g1, hp, y0]
  have g0 : 0 < g := lt_of_lt_of_le (mul_pos y0 (by norm_num)) G2
  have T1 : s ≤ S * (1 + 1 / 2 ^ 51) := by linarith only [s2]
  have T2 : S * (1 - 1 / 2 ^ 51) ≤ s := by linarith only [s1]
  have s0 : 0 < s := lt_of_lt_of_le (mul_pos S0 (by norm_num)) T2
  have U1 : s * g ≤ f * ((1 + 1 / 2 ^ 51) * (1 - 7 / 2 / 2 ^ 40)) := by
    have := mul_le_mul T1 G1 g0.le (mul_pos S0 (by norm_num)).le
    rw [← hf]; linarith only [this]
  have U2 : f * ((1 - 1 / 2 ^ 51) * (1 - 57 / 2 / 2 ^ 40)) ≤ s * g := by
    have := mul_le_mul T2 G2 (mul_pos y0 (by norm_num)).le s0.le
    rw [← hf]; linarith only [this]
  have f0 : 1 / 2 ^ 14 ≤ f := by
    have := mul_le_mul hS hy (by norm_num) S0.le
    rw [hf] at this; linarith only [this, show (1 : ℝ) / 2 ^ 12 * (1 / 4) = 1 / 2 ^ 14 by norm_num]
  have tiny : (1 : ℝ) / 2 ^ 190 ≤ f / 2 ^ 176 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [f0, show (1 : ℝ) / 2 ^ 190 * 2 ^ 176 = 1 / 2 ^ 14 by norm_num]
  have fp : 0 < f := lt_of_lt_of_le (by norm_num) f0
  rw [abs_of_pos (mul_pos s0 g0)] at hr
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  constructor
  · linarith only [r2, U1, tiny, fp]
  · linarith only [r1, U1, U2, tiny, fp]

set_option maxHeartbeats 400000 in
/-- **The kernel in any mode**: `r ≤ arcosh x·(1 - 3·2^-40)` and `arcosh x·(1 - 29·2^-40) ≤ r`. -/
theorem acKerM_spec (m : Mode) {W : List (BitVec 64)} {ts : List (List ℤ)}
    (hW : acTabOK W ts = true) {x : Binary32} (ht : acTest (F32.wordOf x) = true) :
    1 / 2 ^ 14 ≤ Real.arcosh (F32.val x) ∧ Real.arcosh (F32.val x) ≤ 8 ∧
    Fin64 (acKerM m W (F32.wordOf x) (extM m x)) ∧
      val (acKerM m W (F32.wordOf x) (extM m x)) ≤ Real.arcosh (F32.val x) * (1 - 3 / 2 ^ 40) ∧
      Real.arcosh (F32.val x) * (1 - 29 / 2 ^ 40) ≤ val (acKerM m W (F32.wordOf x) (extM m x)) := by
  unfold acTest at ht
  rw [decide_eq_true_eq] at ht
  obtain ⟨hx, x1, x8, ⟨kt, kt1, kt2, hkt⟩, n, hn, hix, fc, vc, h0, h1, hgr, s, hs, hxs⟩ := cellC_spec m ht
  obtain ⟨hl, hrow⟩ := acTab_spec hW
  have R := hrow n hn
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨fO, vO⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have vO' : val (f64w wOne64) = 1 := by rw [vO]; norm_num
  have b1023 : (16 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (4 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have ad : |F32.val x - (cC n + 1)| ≤ 1 := by
    have : F32.val x - (cC n + 1) = hC n * s := by linarith only [hxs]
    rw [this]
    have := pm (abs_le.2 ⟨by linarith only [h0, show (0 : ℝ) < 1 / 2 ^ 9 by norm_num], h1⟩) hs
    linarith only [this]
  obtain ⟨fd, vd⟩ := subM_exact m fX fc (by
    rw [vX, vc]; exact ad.trans (le_trans (by norm_num) b1023))
    (by rw [vX, vc]; exact hgr)
  have vd' : val (sub64M m (extM m x) (ctrC (bits64 (extM m x)))) = hC n * s := by
    rw [vd, vX, vc]; linarith only [hxs]
  -- `x - 1`
  set t := F32.val x - 1 with htd
  have kt1' : (1 : ℝ) ≤ kt := by exact_mod_cast kt1
  have kt2' : (kt : ℝ) < 2 ^ 26 := by exact_mod_cast kt2
  have t1 : 1 / 2 ^ 23 ≤ t := by
    rw [hkt]; exact div_le_div_of_nonneg_right kt1' (by norm_num)
  have t7 : t ≤ 8 := by linarith only [htd, x8]
  have tpos : 0 < t := lt_of_lt_of_le (by norm_num) t1
  have tg : OnGrid t := by
    have e : t = (kt : ℝ) * 2 ^ (-23 : ℤ) := by rw [hkt, zpow_neg]; norm_num; ring
    rw [e]
    refine onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  obtain ⟨ft, vt⟩ := subM_exact m fX fO (by
    rw [vX, vO', ← htd, abs_of_pos tpos]; exact t7.trans (le_trans (by norm_num) b1023))
    (by rw [vX, vO']; exact tg)
  rw [vX, vO', ← htd] at vt
  -- the root
  obtain ⟨fs, es⟩ := sqrtM_err m ft (by rw [vt]; exact tpos.le)
  rw [vt] at es
  set S := √t with hS
  have S1 : 1 / 2 ^ 12 ≤ S := by
    refine Real.le_sqrt_of_sq_le ?_
    exact le_trans (by norm_num) t1
  have S3 : S ≤ 3 := by
    rw [hS, Real.sqrt_le_left (by norm_num)]; linarith only [t7]
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) S1
  have es' : |val (sqrt64M m (sub64M m (extM m x) (f64w wOne64))) - S| ≤ S / 2 ^ 51 := by
    refine es.trans ?_
    rw [abs_of_pos S0, u_val]
    linarith only [η_le, S1, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 12 / 2 ^ 52 by norm_num]
  have as : |val (sqrt64M m (sub64M m (extM m x) (f64w wOne64)))| ≤ 4 := by
    refine (abs_le_of_sub es').trans ?_
    rw [abs_of_pos S0]; linarith only [S3]
  -- the polynomial
  have hps : (cC n : ℝ) + hC n * s = t := hxs.symm
  obtain ⟨y, y1, hy, hP⟩ := R.near s hs (by rw [hps]; exact tpos)
  rw [hps, ← hS, show 1 + t = F32.val x by rw [htd]; ring] at hy
  obtain ⟨fg, eg⟩ := evalC_spec m R h0 (h1.trans (by norm_num)) hs fd vd'
  have hK : acKerM m W (F32.wordOf x) (extM m x) = mul64M m
      (sqrt64M m (sub64M m (extM m x) (f64w wOne64)))
      (evalC m (ent W (4 * n)) (ent W (4 * n + 1)) (ent W (4 * n + 2)) (ent W (4 * n + 3))
        (sub64M m (extM m x) (ctrC (bits64 (extM m x))))) := by
    unfold acKerM
    rw [tab_ent hl hix (by omega), tab_ent hl (or_ix hix (k := 1) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 2) (by norm_num)) (by omega),
      tab_ent hl (or_ix hix (k := 3) (by norm_num)) (by omega)]
  set P := val (ent W (4 * n)) + val (ent W (4 * n + 1)) * (hC n * s) +
    val (ent W (4 * n + 2)) * (hC n * s) ^ 2 + val (ent W (4 * n + 3)) * (hC n * s) ^ 3 with hPd
  set p0 := val (ent W (4 * n))
  have p1 := R.lo
  have p2 := R.hi
  have hs2 : |s ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
  have hs3 : |s ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
  have hPp : |P - p0| ≤ p0 / 8 := by
    have e : P - p0 = val (ent W (4 * n + 1)) * hC n * s + val (ent W (4 * n + 2)) * hC n ^ 2 * s ^ 2 +
        val (ent W (4 * n + 3)) * hC n ^ 3 * s ^ 3 := by rw [hPd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a0 := abs_add_le (val (ent W (4 * n + 1)) * hC n * s)
      (val (ent W (4 * n + 2)) * hC n ^ 2 * s ^ 2)
    linarith only [a0, pm R.b1 hs, pm R.b2 hs2, pm R.b3 hs3, p1]
  obtain ⟨P1, P2⟩ := abs_le.1 hPp
  obtain ⟨P3, P4⟩ := abs_le.1 hP
  have hp0 : p0 ≤ 2 * y := by linarith only [P1, P4, y1]
  have hy2 : y ≤ 2 := by linarith only [P2, P3, p2, y1]
  have ag : |val (evalC m (ent W (4 * n)) (ent W (4 * n + 1)) (ent W (4 * n + 2))
      (ent W (4 * n + 3)) (sub64M m (extM m x) (ctrC (bits64 (extM m x)))))| ≤ 4 := by
    have : |P| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [P1, P2, p1, p2]
    refine (abs_le_of_sub eg).trans ?_
    linarith only [this, p2]
  obtain ⟨fr, er, -⟩ := rm_mul m fs fg as ag (by norm_num)
  have fin := ac_real S1 y1 hy es' hP hp0 eg (rnd_le er le_rfl)
  refine ⟨?_, ?_, by rw [hK]; exact fr, ?_⟩
  · rw [← hy]
    refine le_trans (by norm_num) (mul_le_mul S1 y1 (by norm_num) S0.le)
  · rw [← hy]
    have := mul_le_mul S3 hy2 (by linarith only [y1]) (by norm_num)
    linarith only [this]
  · rw [hK]; exact fin

/-- **The rounding of `arcosh x`** for `x ≥ 1`, where `f x` is; elsewhere the program is `f`. -/
theorem acShell_isRound (m : Mode) {W : List (BitVec 64)} {ts : List (List ℤ)}
    (hW : acTabOK W ts = true) {f : Binary32 → Binary32} {x : Binary32}
    (hf : F32.IsRound m (Real.arcosh (F32.val x)) (f x)) :
    F32.IsRound m (Real.arcosh (F32.val x)) (acShell m W f x) := by
  unfold acShell
  split_ifs with h1 h2
  · exact hf
  · obtain ⟨a1, a2, fr, r1, r2⟩ := acKerM_spec m hW h1
    set r := acKerM m W (F32.wordOf x) (extM m x)
    set A := Real.arcosh (F32.val x)
    have A0 : 0 < A := lt_of_lt_of_le (by norm_num) a1
    have r0 : 0 < val r := lt_of_lt_of_le (mul_pos A0 (by norm_num)) r2
    have r8 : val r ≤ 8 := by linarith only [r1, a2, A0]
    obtain ⟨fc, vc⟩ := of_decodes (w := wC35) (q := 1 / 2 ^ 35) (by decide +kernel)
    have vc' : val (f64w wC35) = 1 / 2 ^ 35 := by rw [vc]; push_cast; ring
    have ar : |val r| ≤ 8 := by rw [abs_of_pos r0]; exact r8
    obtain ⟨fh, eh, -⟩ := rm_fma m fr fc fr ar (show |val (f64w wC35)| ≤ 1 by rw [vc']; norm_num) ar
      (by norm_num)
    rw [vc'] at eh
    have eh' := rnd_le eh (B := 2 * val r) (by
      rw [abs_of_pos (by positivity)]; linarith only [r0])
    obtain ⟨e1, e2⟩ := abs_le.1 eh'
    have rl : 1 / 2 ^ 15 ≤ val r := by linarith only [r2, a1, A0]
    have hA : A ≤ val (acHiM m r) := by
      have : val (acHiM m r) = val (ExecFloat.Binary.fma r (f64w wC35) r m) := rfl
      rw [this]
      linarith only [e1, r2, rl, A0, show (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 15 / 2 ^ 52 by norm_num]
    have b127 : (32 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 14 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    refine isRound_of_bracket m fr fh (by linarith only [r1, A0]) hA
      (ar.trans (le_trans (by norm_num) b127)) (le_trans ?_ b127)
      (Or.inr (p149.trans (a1.trans hA))) h2
    refine (abs_le_of_sub eh').trans ?_
    rw [abs_of_pos (by positivity)]
    linarith only [r8, r0, show (1 : ℝ) / 2 ^ 190 ≤ 1 by norm_num]
  · exact acEnd_isRound m hf

theorem acShell_else (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ 1 < F32.val x)) : acShell m W f x = f x := by
  unfold acShell
  rw [← acEnd_else m f h]
  refine ite_eq_right fun ht => h ?_
  unfold acTest at ht
  rw [decide_eq_true_eq] at ht
  obtain ⟨hx, x1, -⟩ := cellC_spec m ht
  exact ⟨hx, x1⟩

end Mathri.Asinh.Tab
