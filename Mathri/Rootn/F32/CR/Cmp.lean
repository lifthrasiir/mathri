/-
The accurate step of `rootnf_cr` and `rootnf_in`: a straight-line word program (`gRootCmp`) that
compares `log2 x` with `n·log2 m`, for a binary32 `x > 0`, an integer `n` and a binary64 `m > 0`,
on the words `wx`, `wm`, `wn` of `x`, `m` and `(double)n` as binary64 numbers. It reuses the
accurate path of `powf_cr` (`Mathri.Pow.gPowf`) up to `Y`:

    YA = Y(wx, 1.0) ≈ (log2 x + 2048)·2^128,  YB = Y(wm, wn) ≈ (n·log2 m + 2048)·2^128
    bit 0: YA + 2^24 ≤ YB,  bit 1: YB + 2^24 ≤ YA                       (`rtCmp`)

each by the top limb of a subtraction (`Mathri.IR.Lin.subLimbs`). It is printed as the cold C
function `rootnf_cmp` (`rtCmpCall`), with each `Y` a call of the cold C function `rootnf_y`
(`gYcall`).
-/
module

import Mathri.IR.LinInline
public import Mathri.Pow.F32.CR.LinAcc

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.IR.Lin Mathri.Pow
open Mathri.Log2 (L64AccData L64LinOK l64HorOK l64AccKer l64AccRed l64AccRed_bounds l64W
  l64AccKer_S gRed gRed_spec gDiff gDiff_spec)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of `1.0` in binary64. -/
def wOneD : ℕ := 0x3ff0000000000000

/-- The comparison word: bit 0 when `Y(m, n)` exceeds `Y(x, 1)` by `2^24` or more, bit 1 the other
way round. -/
def rtCmp (DL : L64AccData) (wx wm wn : ℕ) : ℕ :=
  (if pfY DL wx wOneD + 2 ^ 24 ≤ pfY DL wm wn then 1 else 0) +
    2 * (if pfY DL wm wn + 2 ^ 24 ≤ pfY DL wx wOneD then 1 else 0)

/-- `Y(wx, wy)` in 5 limbs, from the words `xb`, `yb` (`Mathri.Pow.gPowf` up to `gY`). -/
def gYof (DL : L64AccData) (c : ℕ × ℕ × ℕ) (xb yb : ℕ) : Gen (List ℕ) := do
  let r ⇐ Gen.noted "Y = (y*log2(x) + 2048)*2^128 by the accurate path of powf: reduce x"
    (gRed xb)
  let k ⇐ Mathri.Log2.gKer DL r.1 r.2.1 r.2.2
  let d ⇐ gDiff k.2.2.1 k.2.2.2 k.1 k.2.1
  let Q ⇐ Gen.noted "Q = |y*log2(x)| in fixed point, then Y = 2048*2^128 plus or minus Q"
    (gQ c d.2 yb)
  gY c d.1 yb Q

private theorem pfY_eqC (DL : L64AccData) (wx wy : ℕ) :
    pfY DL wx wy = if decide ((l64AccKer DL wx).1 < (l64AccKer DL wx).2) = decide (2 ^ 63 ≤ wy) then
      2 ^ 139 + pfQ (pfT DL wx) wy else 2 ^ 139 - pfQ (pfT DL wx) wy := rfl

theorem gYof_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {c : ℕ × ℕ × ℕ} {xb yb wx wy : ℕ}
    (hwx : wx < 2 ^ 64) (hwy : wy < 2 ^ 64) (hP : PfPre DL wx wy) :
    Spec ρ₀ (gYof DL c xb yb) (fun vs => Cst vs c ∧ Has vs xb (ow wx) ∧ Has vs yb (ow wy))
      (fun o vs => LV vs o 5 (pfY DL wx wy)) := by
  obtain ⟨ha, hE1, hE2, hQ⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds wx
  unfold gYof
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hwx) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (Mathri.Log2.gKer_spec ρ₀ hL hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← l64AccKer_S] at hk3 hk6
  refine Spec.gen_step (gDiff_spec ρ₀ (S1v := (l64AccKer DL wx).1) (S2v := (l64AccKer DL wx).2) hk2 hk5)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun d vs3 e3 ⟨hs, hT1, hT2, hT3⟩ => ?_
  have hTv : LV vs3 d.2 9 (pfT DL wx) := ⟨hT1, hT2, by rw [hT3]; rfl⟩
  refine Spec.gen_step (gQ_spec ρ₀ (c := c) hwy hE1 hE2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hTv.mono hv, hy.mono (by ext_tac)⟩) fun Q vs5 e5 hQv => ?_
  rw [Nat.mod_eq_of_lt (by omega)] at hQv
  refine Spec.last (gY_spec ρ₀ (c := c) (b := decide ((l64AccKer DL wx).1 < (l64AccKer DL wx).2))
      hwy (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), by simpa using hs.mono (by ext_tac), hy.mono (by ext_tac),
      hQv.mono hv⟩)
    fun Y vs6 e6 hY => ?_
  simp only [decide_eq_true_eq] at hY; rw [← pfY_eqC] at hY
  exact hY

/-- `Y` on the callee's words `0` (`wx`) and `1` (`wy`). -/
def gYBody (DL : L64AccData) : Gen (List ℕ) := do
  let c ⇐ gCst
  gYof DL c 0 1

private theorem gYBody_spec {DL : L64AccData} (hL : L64LinOK DL = true) (hH : l64HorOK DL.C = true)
    {wx wy : ℕ} (hwx : wx < 2 ^ 64) (hwy : wy < 2 ^ 64) (hP : PfPre DL wx wy) :
    Spec (Γ₀ := []) .nil (gYBody DL) (fun vs => Has vs 0 (ow wx) ∧ Has vs 1 (ow wy))
      (fun r vs => LV vs r 5 (pfY DL wx wy)) := by
  unfold gYBody
  refine Spec.start fun vs0 ⟨hx, hy⟩ => ?_
  refine Spec.gen_step (gCst_spec .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  exact Spec.last (gYof_spec .nil (c := c) hL hH hwx hwy hP)
    (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac), hy.mono (by ext_tac)⟩) fun Y vs2 e2 hY => hY

/-- `Y(wx, wy)` from the words `xb`, `yb`, as a call of the cold C function `rootnf_y`: inlined
twice, the two `Y` make a stack frame large enough for a stack probe. -/
def gYcall (DL : L64AccData) (xb yb : ℕ) : Gen (List ℕ) :=
  Gen.call "rootnf_y" .cold 2 (gYBody DL) [xb, yb] (params := ["wx", "wy"])

theorem gYcall_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {xb yb wx wy : ℕ} (hwx : wx < 2 ^ 64) (hwy : wy < 2 ^ 64)
    (hP : PfPre DL wx wy) :
    Spec ρ₀ (gYcall DL xb yb) (fun vs => Has vs xb (ow wx) ∧ Has vs yb (ow wy))
      (fun r vs => LV vs r 5 (pfY DL wx wy)) := by
  unfold gYcall
  refine Spec.intro fun vs0 ⟨hA, hB⟩ => ?_
  refine Spec.conseq ((Spec.call (ρ₀ := ρ₀) (name := "rootnf_y") (hint := .cold)
      (gYBody_spec hL hH hwx hwy hP) (args := [xb, yb]) rfl).frame (ext_stable vs0))
    (fun vs h => ?_) (fun r vs h => ?_)
  · subst h
    refine ⟨⟨fun ix hix => ?_, ⟨by simp, by rw [List.map_cons, List.getD_cons_zero]; exact hA.2⟩,
      ⟨by simp, by rw [List.map_cons, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]; exact hB.2⟩⟩,
      [], by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · exact hA.1
    · exact hB.1
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨hq1, hq2, hq3⟩, hrl, hrk⟩, -⟩ := h
    exact ⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2],
      by rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3]⟩

/-- The comparison, from the words `xb`, `mb`, `nb`. -/
def gRootCmp (DL : L64AccData) (xb mb nb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let ob ⇐ Gen.emit (.const (ow wOneD))
  let A ⇐ Gen.noted "Compare log2(x) with n*log2(m), both as Y(a, b) ~ (b*log2(a) + 2048)*2^128"
    (gYcall DL xb ob)
  let B ⇐ gYcall DL mb nb
  let K ⇐ Gen.noted "\nA side wins only if it exceeds the other by 2^24 units (2^-104)"
    (constLimbs (2 ^ 24) 5)
  let AK ⇐ gAdd c A K
  let BK ⇐ gAdd c B K
  let s1 ⇐ Gen.noted "Top limbs: bit 0 is YB >= YA + 2^24, bit 1 is YA >= YB + 2^24"
    (subLimbs c.1 c.2.1 (B ++ [c.2.2]) AK)
  let s2 ⇐ subLimbs c.1 c.2.1 (A ++ [c.2.2]) BK
  let t2 ⇐ Gen.emit (.add (s2.getD 6 0) (s2.getD 6 0))
  Gen.emit (.add (s1.getD 6 0) t2)

/-- The top limb of `x - y + 2^192` tells `y ≤ x`. -/
private theorem top_le {r x y : ℕ} (hx : x < 2 ^ 161) (hy : y < 2 ^ 161) (h : r + y = x + 2 ^ 192) :
    r / 2 ^ (32 * 6) % 2 ^ 32 = if y ≤ x then 1 else 0 := by
  split_ifs with hl <;> omega

/-- `x - y + 2^192` and its top limb, for `x`, `y` in 6 limbs. -/
private theorem sub_top {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {vx vy : ℕ}
    (hx : vx < 2 ^ 161) (hy : vy < 2 ^ 161) :
    Spec ρ₀ (subLimbs c.1 c.2.1 x y) (fun vs => Cst vs c ∧ LV vs x 6 vx ∧ LV vs y 6 vy)
      (fun r vs => Has vs (r.getD 6 0) (ow (if vy ≤ vx then 1 else 0))) := by
  refine Spec.start fun vs0 ⟨hc, hX, hY⟩ => ?_
  refine Spec.last (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) x y (by rw [hX.2.1, hY.2.1]))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hX.1 hv, Limbs.mono hY.1 hv⟩)
    fun r vs hv ⟨h1, h2, h3⟩ => ?_
  rw [lval_mono hX.1 hv, lval_mono hY.1 hv, hX.2.2, hY.2.2, hX.2.1] at h3
  rw [hX.2.1] at h2
  have hR : LV vs r 7 (lval vs r) := ⟨h1, h2, rfl⟩
  have := hR.limb (k := 6) (by norm_num)
  rwa [top_le hx hy h3] at this

private theorem gRootCmp_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {xb mb nb wx wm wn : ℕ}
    (hwx : wx < 2 ^ 64) (hwm : wm < 2 ^ 64) (hwn : wn < 2 ^ 64)
    (hP1 : PfPre DL wx wOneD) (hP2 : PfPre DL wm wn) :
    Spec ρ₀ (gRootCmp DL xb mb nb)
      (fun vs => Has vs xb (ow wx) ∧ Has vs mb (ow wm) ∧ Has vs nb (ow wn))
      (fun o vs => Has vs o (ow (rtCmp DL wx wm wn))) := by
  unfold gRootCmp
  refine Spec.start fun vs0 ⟨hx, hm, hn⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow wOneD) (fun _ _ => rfl) fun ob vs2 e2 hob => ?_
  refine Spec.gen_step (gYcall_spec ρ₀ hL hH hwx (by unfold wOneD; norm_num) hP1)
    (fun vs hv => ⟨hx.mono (by ext_tac), hob.mono hv⟩) fun A vs3 e3 hA => ?_
  refine Spec.gen_step (gYcall_spec ρ₀ hL hH hwm hwn hP2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hn.mono (by ext_tac)⟩)
    fun B vs4 e4 hB => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 24) (n := 5) (by norm_num)) (fun _ _ => trivial)
    fun K vs5 e5 hK => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 5))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac), hK.mono hv⟩) fun AK vs6 e6 hAK => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 5))
    (fun vs hv => ⟨hc.mono (by ext_tac), hB.mono (by ext_tac), hK.mono (by ext_tac)⟩)
    fun BK vs7 e7 hBK => ?_
  have hAl := hA.lt
  have hBl := hB.lt
  have hB6 : LV vs7 (B ++ [c.2.2]) (5 + 1) (pfY DL wm wn) :=
    (hB.mono (by ext_tac)).pad (hc.2.2.mono (by ext_tac)) 1
  have hA6 : LV vs7 (A ++ [c.2.2]) (5 + 1) (pfY DL wx wOneD) :=
    (hA.mono (by ext_tac)).pad (hc.2.2.mono (by ext_tac)) 1
  refine Spec.gen_step (sub_top ρ₀ (c := c) (vx := pfY DL wm wn) (vy := pfY DL wx wOneD + 2 ^ 24)
      (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hB6.mono hv, hAK.mono (by ext_tac)⟩) fun s1 vs8 e8 hs1 => ?_
  refine Spec.gen_step (sub_top ρ₀ (c := c) (vx := pfY DL wx wOneD) (vy := pfY DL wm wn + 2 ^ 24)
      (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA6.mono (by ext_tac), hBK.mono (by ext_tac)⟩)
    fun s2 vs9 e9 hs2 => ?_
  set b2 : ℕ := if pfY DL wm wn + 2 ^ 24 ≤ pfY DL wx wOneD then 1 else 0
  refine Spec.emit_step (w := ow (b2 + b2))
    (fun vs hv => by rw [sem_add (hs2.mono hv) (hs2.mono hv), ow_add]) fun t2 vs10 e10 ht2 => ?_
  refine Spec.last (Spec.emit (ρ₀ := ρ₀) (w := ow (rtCmp DL wx wm wn)) (F := fun _ => True)
      (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun o vs _ h => h.1
  rw [sem_add (hs1.mono (by ext_tac)) (ht2.mono hv), ow_add]
  unfold rtCmp; simp only [b2]; congr 1; omega

/-! ## MathriIR -/

/-- The comparison on the input words `inp 0` (`wx`), `inp 1` (`wm`), `inp 2` (`wn`). -/
def gRootCmpX (DL : L64AccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let mb ⇐ Gen.emit (.inp 1)
  let nb ⇐ Gen.emit (.inp 2)
  gRootCmp DL xb mb nb

/-- The comparison as MathriIR, on the three words on top of the context. -/
def rtCmpIR (DL : L64AccData) (Γ : List Ty) : Exp Γ .u32 :=
  Lin.compile (fun _ e => .trunc e) Γ (gRootCmpX DL 0).1 (gRootCmpX DL 0).2

private theorem rtCmp_lt (DL : L64AccData) (wx wm wn : ℕ) : rtCmp DL wx wm wn < 4 := by
  unfold rtCmp; split_ifs <;> omega

/-- **The comparison in MathriIR**: on the words `wx`, `wm`, `wn` on top of the context, under
`PfPre` for both `Y`, the word `rtCmp`. -/
theorem rtCmpIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {Γ : List Ty} (ρ : Env Γ) {wx wm wn : BitVec 64}
    (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wm) (h2 : ρ.word 2 = wn)
    (hP1 : PfPre DL wx.toNat wOneD) (hP2 : PfPre DL wm.toNat wn.toNat) :
    (rtCmpIR DL Γ).evalP pool ρ = BitVec.ofNat 32 (rtCmp DL wx.toNat wm.toNat wn.toNat) := by
  have hv := rtCmp_lt DL wx.toNat wm.toNat wn.toNat
  have hS : Spec ρ (gRootCmpX DL) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (rtCmp DL wx.toNat wm.toNat wn.toNat))) := by
    unfold gRootCmpX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wm) (fun _ _ => by rw [← h1]; rfl) fun mb vs2 e2 hmb => ?_
    refine Spec.emit_step (w := wn) (fun _ _ => by rw [← h2]; rfl) fun nb vs3 e3 hnb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gRootCmp_spec ρ hL hH wx.isLt wm.isLt wn.isLt hP1 hP2)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by rw [ow']; exact hmb.mono (by ext_tac),
        by rw [ow']; exact hnb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gRootCmpX DL 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold rtCmpIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .trunc e) G.1 G.2
    (· = BitVec.ofNat 32 (rtCmp DL wx.toNat wm.toNat wn.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ow_toNat (lt_of_lt_of_le hv (by norm_num)), BitVec.toNat_ofNat]

set_option compiler.extract_closed false in
/-- The comparison as the cold C function `rootnf_cmp`, on the words of `x`, `m` and `(double)n`
(pushed last first, so that `wx` is `inp 0`). -/
def rtCmpCall (DL : L64AccData) {Γ : List Ty} (ex em en : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["wn", "wm", "wx"]) "rootnf_cmp" .cold
    (rtCmpIR DL [.u64, .u64, .u64])
    (.tcons en (.tcons em (.tcons ex .tnil)))

theorem rtCmpCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {DL : L64AccData}
    (hL : L64LinOK DL = true) (hH : l64HorOK DL.C = true) {Γ : List Ty} (ρ : Env Γ)
    (ex em en : Exp Γ .u64) (hP1 : PfPre DL (ex.evalP pool ρ).toNat wOneD)
    (hP2 : PfPre DL (em.evalP pool ρ).toNat (en.evalP pool ρ).toNat) :
    (rtCmpCall DL ex em en).evalP pool ρ =
      BitVec.ofNat 32 (rtCmp DL (ex.evalP pool ρ).toNat (em.evalP pool ρ).toNat
        (en.evalP pool ρ).toNat) := by
  unfold rtCmpCall
  simp only [Exp.evalP]
  exact rtCmpIR_eval pool hL hH _ rfl rfl rfl hP1 hP2

end Mathri.Rootn
