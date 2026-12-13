/-
**Correct rounding of `hypot`.** On the words `wM ≥ wm` of `|x|` and `|y|`, with `X`, `Y` their
values and `fx`, `fy` their exponent fields:

    wm = 0               → X
    wM < 2^52            → the subnormal path (`denK_spec`)
    fx - fy ≥ 27         → X (`clamp_rn`; `Y < 2^-26·2^E ≤ X/2^26`)
    fx > 1423            → hk(X·2^-600, Y·2^-600)·2^600, up to `+∞` (`big_good`)
    fx < 623             → the clamp on the fields of X·2^600 and Y·2^600, or
                           hk(X·2^600, Y·2^600)·2^-600 (`tiny_good`)
    otherwise            → hk(X, Y) (`hk_spec`)

and the whole function keeps `HypotSpec64CR` (`hypotCR_spec`).
-/
module

public import Mathri.Hypot.F64.CR.Scaled
public import Mathri.Hypot.F64.CR.Tiny
public import Mathri.Hypot.F64.Fn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The cases on the words `wM ≥ wm` of `|x|` and `|y|`. -/
def crCore (nf : Bool) (wM wm : BitVec 64) : Binary64 :=
  if wm.toNat < (1#64).toNat then ExecFloat.Binary.ofNatBits wM.toNat
  else if wM.toNat < (0x10000000000000#64).toNat then denK wM wm
  else if ((wM >>> 52) - (wm >>> 52)).toNat < (27#64).toNat then
    if (1423#64).toNat < (wM >>> 52).toNat then
      hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn) * up
    else if (wM >>> 52).toNat < (623#64).toNat then
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM.toNat * up)) >>> 52) -
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wm.toNat * up)) >>> 52)).toNat <
          (27#64).toNat then
        hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up) * dn
      else ExecFloat.Binary.ofNatBits wM.toNat
    else hkF nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat)
  else ExecFloat.Binary.ofNatBits wM.toNat

/-- The kernel: the larger and the smaller word of `|x|` and `|y|`. -/
def crK (nf : Bool) (x y : Binary64) : Binary64 :=
  if (wAbs x).toNat < (wAbs y).toNat then crCore nf (wAbs y) (wAbs x) else crCore nf (wAbs x) (wAbs y)

/-- `hypot`, correctly rounded. -/
def hypotCR (nf : Bool) : Binary64 → Binary64 → Binary64 := hShell (crK nf)

set_option maxRecDepth 8000 in
/-- **The cases** keep `Good`. -/
theorem crCore_good (nf : Bool) {wM wm : BitVec 64} (hM : wM.toNat < 0x7ff0000000000000)
    (hmM : wm.toNat ≤ wM.toNat) :
    Good (crCore nf wM wm) (Real.sqrt (val (ExecFloat.Binary.ofNatBits wM.toNat : Binary64) ^ 2 +
      val (ExecFloat.Binary.ofNatBits wm.toNat : Binary64) ^ 2)) := by
  have tX := toNatBits_ofNatBits_lt wM.toNat (by omega)
  have tY := toNatBits_ofNatBits_lt wm.toNat (by omega)
  obtain ⟨fX, X0, X1, X2⟩ := word_val (ExecFloat.Binary.ofNatBits wM.toNat) (by rw [tX]; exact hM)
  obtain ⟨fY, Y0, Y1, -⟩ := word_val (ExecFloat.Binary.ofNatBits wm.toNat) (by rw [tY]; omega)
  rw [tX] at X1 X2
  rw [tY] at Y1
  have sM : (wM >>> 52).toNat = wM.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have sm : (wm >>> 52).toNat = wm.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold crCore
  simp only [show (1#64).toNat = 1 from rfl, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    show (27#64).toNat = 27 from rfl, show (1423#64).toNat = 1423 from rfl,
    show (623#64).toNat = 623 from rfl]
  by_cases h0 : wm.toNat < 1
  · rw [ite_eq_left h0]
    obtain ⟨-, v⟩ := val_sub_word (n := wm.toNat) (by omega)
    rw [v, show wm.toNat = 0 by omega]
    refine good_fin fX ?_
    rw [Nat.cast_zero, zero_mul, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq X0,
      roundAt_of_onGrid (onGrid_val fX)]
  rw [ite_eq_right h0]
  by_cases hd : wM.toNat < 2 ^ 52
  · rw [ite_eq_left hd]
    obtain ⟨f, v⟩ := denK_spec (by omega) hmM hd
    obtain ⟨-, vX⟩ := val_sub_word hd
    obtain ⟨-, vY⟩ := val_sub_word (n := wm.toNat) (by omega)
    rw [vX, vY]
    exact good_fin f v
  rw [ite_eq_right hd]
  have hgap : ((wM >>> 52) - (wm >>> 52)).toNat = wM.toNat / 2 ^ 52 - wm.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_sub, sM, sm]
    have : wm.toNat / 2 ^ 52 ≤ wM.toNat / 2 ^ 52 := Nat.div_le_div_right hmM
    omega
  rw [hgap, sM]
  have X2' := X2 (by omega)
  by_cases hg : wM.toNat / 2 ^ 52 - wm.toNat / 2 ^ 52 < 27
  · rw [ite_eq_left hg]
    by_cases hb : 1423 < wM.toNat / 2 ^ 52
    · rw [ite_eq_left hb]
      exact big_good nf (by rw [tX]; exact hM) (by rw [tX, tY]; exact hmM) (by rw [tX]; exact hb)
        (by rw [tX, tY]; omega)
    rw [ite_eq_right hb]
    by_cases ht : wM.toNat / 2 ^ 52 < 623
    · rw [ite_eq_left ht]
      exact tiny_good nf (by rw [tX]; exact hM) (by rw [tX, tY]; exact hmM) (by rw [tX]; omega)
        (by rw [tX]; exact ht) (by rw [tY]; omega)
    rw [ite_eq_right ht]
    -- the middle: `hk` itself
    obtain ⟨-, -, -, Y2⟩ := word_val (ExecFloat.Binary.ofNatBits wm.toNat) (by rw [tY]; omega)
    rw [tY] at Y2
    have Y2' := Y2 (by omega)
    obtain ⟨f, v⟩ := hk_spec nf fX fY ((zle (by omega)).trans Y2')
      (val_mono (by rw [tX]; exact hM) (by rw [tX, tY]; exact hmM))
      (X1.le.trans (zle (by omega))) (by rw [tX, tY]; omega)
    exact good_fin f v
  · rw [ite_eq_right hg]
    obtain ⟨-, c⟩ := clamp_rn (E := ((wM.toNat / 2 ^ 52 : ℕ) : ℤ) - 1023) (onGrid_val fX) X2' Y0
      (Y1.trans_le (zle (by omega)))
    exact good_fin fX c.symm

set_option maxRecDepth 8000 in
/-- **The kernel** keeps `Good` on finite inputs. -/
private theorem crK_good (nf : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    Good (crK nf x y) (norm (val x) (val y)) := by
  obtain ⟨-, va⟩ := absW_spec hx
  obtain ⟨-, vb⟩ := absW_spec hy
  have wx := (fin_iff_wAbs x).1 hx
  have wy := (fin_iff_wAbs y).1 hy
  unfold absW at va vb
  unfold crK norm
  split_ifs with hc
  · have := crCore_good nf wy hc.le
    rwa [va, vb, sq_abs, sq_abs, add_comm] at this
  · have := crCore_good nf wx (not_lt.1 hc)
    rwa [va, vb, sq_abs, sq_abs] at this

set_option maxRecDepth 8000 in
/-- The kernel at two zeros. -/
private theorem crK_zero (nf : Bool) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (hx0 : val x = 0)
    (hy0 : val y = 0) : crK nf x y = zero64 := by
  have ex := absW_zero hx hx0
  have ey := absW_zero hy hy0
  unfold absW at ex ey
  have zx : (wAbs x).toNat = 0 := by
    rw [← toNatBits_ofNatBits_lt (wAbs x).toNat (by omega), ex]; decide
  have zy : (wAbs y).toNat = 0 := by
    rw [← toNatBits_ofNatBits_lt (wAbs y).toNat (by omega), ey]; decide
  unfold crK crCore
  rw [zx, zy]
  rfl

set_option maxRecDepth 8000 in
/-- **`hypot` is correctly rounded.** -/
theorem hypotCR_spec (nf : Bool) : HypotSpec64CR (hypotCR nf) := by
  refine ⟨fun x y hx hy hl => ?_, fun x y hx hy hl => ?_, hShell_ends fun _ _ => (crK_zero nf)⟩
  · rw [hypotCR, hShell_fin _ hx hy]
    rcases crK_good nf hx hy with ⟨f, v, -⟩ | ⟨-, h⟩
    · exact ⟨f, v⟩
    · exact absurd h (not_le.2 hl)
  · rw [hypotCR, hShell_fin _ hx hy]
    rcases crK_good nf hx hy with ⟨-, -, h⟩ | ⟨e, -⟩
    · exact absurd hl (not_le.2 h)
    · exact e

end Mathri.Hypot.F64
