/-
The straight-line word programs of the paths of the accurate `log |Γ|` (`lgPZero`, `lgPCell`,
`lgPSmall`, `lgPStir`, `lgPReflC`, `lgPReflS`) and their specifications on the input words.
-/
module

public import Mathri.Lgamma.F64.CR.LinEngBase
public import Mathri.Lgamma.F64.CR.LinZero
public import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs of the paths

Each reads the words `lt`, `lx`, `wt`, `r`, `w` as the inputs `0 … 4` and returns the registers
of `V` and `E`. -/

/-- The constants, `w` and `a`, the word of `|x|`. -/
def lgPre : Gen ((ℕ × ℕ × ℕ) × ℕ × ℕ) := do
  let c ⇐ Gen.noted "c = constants, w = the word of x, a = the word of |x|" <|
    gCst
  let w ⇐ Gen.emit (.inp 4)
  let m ⇐ Gen.emit (.const (ow (2 ^ 63 - 1)))
  let a ⇐ Gen.emit (.and w m)
  return (c, w, a)

/-- A zero cell. -/
def lgPZero : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "x negative near a zero of log|Gamma|: polynomial of the zero cell." <|
    Gen.noted "Result (V, E): log|Gamma(x)| ~ V*2^(E - 192)." <|
    lgPre
  let X ⇐ gFix p.1 p.2.2
  let idx ⇐ Gen.noted "idx = the zero cell whose range of words holds |x|" <|
    gZIdx p.2.2
  let V ⇐ gZ p.1 idx X
  let E ⇐ Gen.emit (.const (ow 0))
  return (V, E)

/-- `1/2 ≤ x < 32`. -/
def lgPCell : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "1/2 <= x < 32: log Gamma(x) from the cell table" <|
    lgPre
  let X ⇐ gFix p.1 p.2.2
  let V ⇐ gCellC X
  let E ⇐ Gen.emit (.const (ow 0))
  return (V, E)

/-- `|x| < 1/2`: `log Γ(1 + x) - log |x|`. -/
def lgPSmall (D : PAccData) : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "|x| < 1/2: log|Gamma(x)| = log Gamma(1 + x) - log|x|" <|
    lgPre
  let X ⇐ gFix p.1 p.2.2
  let s ⇐ Gen.noted "xf = x*2^192 signed, A = 1 + x" <|
    Gen.emit (.shr p.2.1 63)
  let xf ⇐ gCneg p.1 s X
  let one ⇐ constLimbs (2 ^ 192) 8
  let A ⇐ gSAdd p.1 one xf
  let g ⇐ gCellC A
  let lx ⇐ Gen.noted "\nl = log|x|" <|
    Gen.emit (.inp 1)
  let l ⇐ gLnC D lx
  let V ⇐ gSSub p.1 g l
  let E ⇐ Gen.emit (.const (ow 0))
  return (V, E)

/-- `x ≥ 32`. -/
def lgPStir (D : PAccData) : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "x >= 32: Stirling's series for log Gamma(x)" <|
    lgPre
  let r ⇐ Gen.noted "r = 1/|x| rounded, the start of the reciprocal; ly = log|x|" <|
    Gen.emit (.inp 3)
  let lx ⇐ Gen.emit (.inp 1)
  let ly ⇐ gLnC D lx
  let plus ⇐ Gen.emit (.const (ow 0))
  let o ⇐ gStirC p.2.2 r plus ly
  return (o.take 8, o.getD 8 0)

/-- `|t|` and `t` from `wt`, then `log Γ(1 + t) + log Γ(1 - t) - log |t|`. -/
def lgPT (D : PAccData) (c : ℕ × ℕ × ℕ) : Gen (List ℕ) := do
  let wt ⇐ Gen.noted "s = log Gamma(1 + t) + log Gamma(1 - t) - log|t|, with t = x - round(x)" <|
    Gen.emit (.inp 2)
  let m ⇐ Gen.emit (.const (ow (2 ^ 63 - 1)))
  let at' ⇐ Gen.emit (.and wt m)
  let st ⇐ Gen.emit (.shr wt 63)
  let Xt ⇐ gFix c at'
  let tf ⇐ gCneg c st Xt
  let one ⇐ constLimbs (2 ^ 192) 8
  let u1 ⇐ gSAdd c one tf
  let g1 ⇐ gCellC u1
  let u2 ⇐ gSSub c one tf
  let g2 ⇐ gCellC u2
  let lt ⇐ Gen.noted "\nl = log|t|" <|
    Gen.emit (.inp 0)
  let l ⇐ gLnC D lt
  let s ⇐ gSAdd c g1 g2
  gSSub c s l

/-- `-32 < x ≤ -1/2`: the reflection with the cell of `1 - x`. -/
def lgPReflC (D : PAccData) : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "-32 < x <= -1/2: reflection, log|Gamma(x)| = s - log Gamma(1 - x)" <|
    lgPre
  let s ⇐ lgPT D p.1
  let X ⇐ Gen.noted "\n1 - x = 1 + |x| lies in the cell table" <|
    gFix p.1 p.2.2
  let one ⇐ constLimbs (2 ^ 192) 8
  let u3 ⇐ gSAdd p.1 one X
  let g3 ⇐ gCellC u3
  let V ⇐ gSSub p.1 s g3
  let E ⇐ Gen.emit (.const (ow 0))
  return (V, E)

/-- `x ≤ -32`: the reflection with Stirling's series for `log Γ(1 - x)`. -/
def lgPReflS (D : PAccData) : Gen (List ℕ × ℕ) := do
  let p ⇐ Gen.noted "x <= -32: reflection, log|Gamma(x)| = s - log Gamma(1 - x)" <|
    lgPre
  let s ⇐ lgPT D p.1
  let r ⇐ Gen.noted "\nlog Gamma(1 + |x|) by Stirling's series (plus = 1)" <|
    Gen.emit (.inp 3)
  let lx ⇐ Gen.emit (.inp 1)
  let ly ⇐ gLnC D lx
  let plus ⇐ Gen.emit (.const (ow 1))
  let o ⇐ gStirC p.2.2 r plus ly
  let V ⇐ gSSub p.1 s (o.take 8)
  let E ⇐ Gen.emit (.const (ow 0))
  return (V, E)

/-! ## The programs mean the model -/

/-- The five inputs. -/
structure LgEnv {Γ : List Ty} (ρ : Env Γ) (w r wt lx lt : ℕ) : Prop where
  lt : ρ.word 0 = ow lt
  lx : ρ.word 1 = ow lx
  wt : ρ.word 2 = ow wt
  r : ρ.word 3 = ow r
  w : ρ.word 4 = ow w

/-- A path program leaves `(V, E) = v`. -/
def LgPost (v : ℤ × ℕ) (o : List ℕ × ℕ) (vs : List (BitVec 64)) : Prop :=
  SV vs o.1 v.1 ∧ Has vs o.2 (ow v.2)

theorem lgPre_spec {Γ : List Ty} (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hw : w < 2 ^ 64) :
    Spec ρ lgPre (fun _ => True) (fun p vs => Cst vs p.1 ∧ Has vs p.2.1 (ow w) ∧
      Has vs p.2.2 (ow (w % 2 ^ 63))) := by
  unfold lgPre
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (gCst_spec ρ) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow w) (fun _ _ => by exact hρ.w) fun wr vs2 e2 hwr => ?_
  refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun m vs3 e3 hm => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 63))
    (fun vs hv => by
      rw [sem_and (hwr.mono (by ext_tac)) (hm.mono hv), ow_and hw (by norm_num)])
    fun ar vs4 e4 ha => ?_
  exact Spec.ret fun vs hv =>
    ⟨hc.mono (by ext_tac), hwr.mono (by ext_tac), ha.mono hv⟩

theorem lgPZero_spec {Γ : List Ty} (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hw : w < 2 ^ 64) (hz : zIdxM (w % 2 ^ 63) < 28) :
    Spec ρ lgPZero (fun vs => vs = [])
      (LgPost (let z := F64.CR.AccData.zcells.getD (zIdxM (w % 2 ^ 63)) []
        zVal z (-(magW (w % 2 ^ 63) : ℤ) * 2 ^ (z.getD 0 0).toNat - z.getD 1 0), 0)) := by
  unfold lgPZero
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  have hA : w % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have hsmall : w % 2 ^ 63 < 0x4040000000000000 := by
    obtain ⟨hm, -, h2⟩ := zc_mem hz
    exact lt_of_le_of_lt h2 (zgood hm).hi3
  refine Spec.gen_step (gFix_spec ρ (c := c) (a := ar) hA (wE_small hsmall))
    (fun vs hv => ⟨hc.mono hv, ha.mono hv⟩) fun X vs2 e2 hX => ?_
  refine Spec.gen_step (gZIdx_spec ρ (a := ar) (A := w % 2 ^ 63) (by omega))
    (fun vs hv => ha.mono (by ext_tac)) fun idx vs3 e3 hidx => ?_
  refine Spec.gen_step (gZ_spec ρ (c := c) (idx := idx) (xa := X) (A := w % 2 ^ 63) hz)
    (fun vs hv => ⟨hc.mono (by ext_tac), hidx.mono hv, hX.mono (by ext_tac)⟩)
    fun V vs4 e4 hV => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun E vs5 e5 hE => ?_
  exact Spec.ret fun vs hv => ⟨hV.mono (by ext_tac), hE.mono hv⟩

theorem lgPCell_spec {Γ : List Ty} (ρ : Env Γ) {w r wt lx lt : ℕ}
    (hρ : LgEnv ρ w r wt lx lt) (hw : w < 2 ^ 64) (h1 : 0x3fe0000000000000 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 0x4040000000000000) :
    Spec ρ lgPCell (fun vs => vs = []) (LgPost (gEval (magW (w % 2 ^ 63)), 0)) := by
  unfold lgPCell
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  have hA : w % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have m1 := magW_ge_half h1
  have m2 := magW_lt_32 h2
  refine Spec.gen_step (gFix_spec ρ (c := c) (a := ar) hA (wE_small h2))
    (fun vs hv => ⟨hc.mono hv, ha.mono hv⟩) fun X vs2 e2 hX => ?_
  have hXS : SV vs2 X (magW (w % 2 ^ 63) : ℤ) := SV.ofNat hX (by omega)
  refine Spec.gen_step (gCellC_sv ρ (a := X) (A := magW (w % 2 ^ 63)) m1 (by omega))
    (fun vs hv => hXS.mono hv) fun V vs3 e3 hV => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun E vs4 e4 hE => ?_
  exact Spec.ret fun vs hv => ⟨hV.mono (by ext_tac), hE.mono hv⟩

private theorem shr63 {w : ℕ} (hw : w < 2 ^ 64) :
    ow w >>> 63 = ow (if decide (2 ^ 63 ≤ w) then 1 else 0) := by
  rw [ow_shr hw]
  congr 1
  by_cases h : 2 ^ 63 ≤ w
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem lgPSmall_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (hD : LgData D)
    {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt)
    (h2 : w % 2 ^ 63 < 0x3fe0000000000000) :
    Spec ρ (lgPSmall D) (fun vs => vs = [])
      (LgPost (gEval (2 ^ 192 + wFix w).toNat - lgLn D (w % 2 ^ 63), 0)) := by
  have hw := hin.w64
  unfold lgPSmall
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  have hA : w % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have m2 := magW_lt_half h2
  have hx : wFix w = if decide (2 ^ 63 ≤ w) then -(magW (w % 2 ^ 63) : ℤ)
      else (magW (w % 2 ^ 63) : ℤ) := by
    rw [wFix_eq]; simp only [decide_eq_true_eq]
  have hxb : -(2 ^ 191 : ℤ) < wFix w ∧ wFix w < 2 ^ 191 := by
    have : (magW (w % 2 ^ 63) : ℤ) < 2 ^ 191 := by exact_mod_cast m2
    rw [hx]; split_ifs <;> omega
  set A : ℕ := (2 ^ 192 + wFix w).toNat with hAd
  have hAc : (A : ℤ) = 2 ^ 192 + wFix w := by rw [hAd]; omega
  have hA1 : 2 ^ 191 ≤ A := by omega
  have hA2 : A < 33 * 2 ^ 192 := by omega
  refine Spec.gen_step (gFix_spec ρ (c := c) (a := ar) hA (wE_small (by omega)))
    (fun vs hv => ⟨hc.mono hv, ha.mono hv⟩) fun X vs2 e2 hX => ?_
  refine Spec.emit_step (w := ow (if decide (2 ^ 63 ≤ w) then 1 else 0))
    (fun vs hv => by rw [sem_shr (hwr.mono (by ext_tac)), shr63 hw])
    fun s vs3 e3 hs => ?_
  refine Spec.gen_step (gCneg_mag_spec ρ (c := c) (s := s) (b := decide (2 ^ 63 ≤ w)) (x := X)
      (n := magW (w % 2 ^ 63)) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv, hX.mono (by ext_tac)⟩)
    fun xf vs4 e4 hxf => ?_
  have hxf' : SV vs4 xf (wFix w) := hxf.eq hx.symm
  refine Spec.gen_step (gConst_spec ρ (c := 2 ^ 192) (n := 8)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (fun _ _ => trivial)
    fun one vs5 e5 hone => ?_
  have honeS : SV vs5 one (2 ^ 192) :=
    (SV.ofNat hone (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 192 < 255))).eq
      (by norm_num)
  refine Spec.gen_step (gSAdd_spec ρ (c := c) (x := one) (y := xf) (a := 2 ^ 192) (b := wFix w)
      (by rw [abs_of_nonneg (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), honeS.mono hv, hxf'.mono (by ext_tac)⟩)
    fun Al vs6 e6 hAl => ?_
  refine Spec.gen_step (gCellC_sv ρ (a := Al) (A := A) hA1 hA2)
    (fun vs hv => (hAl.mono hv).eq hAc.symm) fun g vs7 e7 hg => ?_
  refine Spec.emit_step (w := ow lx) (fun _ _ => by exact hρ.lx) fun lxr vs8 e8 hlx => ?_
  rw [hin.lx] at hlx
  refine Spec.gen_step (gLnC_lg ρ hD (w := lxr) hin.a0 hin.a1) (fun vs hv => hlx.mono hv)
    fun l vs9 e9 hl => ?_
  have hb : |gEval A - lgLn D (w % 2 ^ 63)| < 2 ^ 255 := by
    have h1 := (cell_ok hA1 hA2).2.2
    have h3 := lgLn_bnd hD hin.a0 hin.a1
    exact lt_of_le_of_lt (abs_sub _ _) (lt_of_lt_of_le (add_lt_add_of_lt_of_le h1 h3)
      (by norm_num))
  refine Spec.gen_step (gSSub_spec ρ (c := c) (x := g) (y := l) hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hg.mono (by ext_tac), hl.mono hv⟩)
    fun V vs10 e10 hV => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun E vs11 e11 hE => ?_
  exact Spec.ret fun vs hv => ⟨hV.mono (by ext_tac), hE.mono hv⟩

theorem lgPStir_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (hD : LgData D)
    {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt)
    (h1 : 0x4040000000000000 ≤ w % 2 ^ 63) :
    let a := w % 2 ^ 63
    let v := stirV (wM a) ((wE a : ℤ) - 1075) (lgRho a r) (lgLn D a) false
    Spec ρ (lgPStir D) (fun vs => vs = []) (LgPost (v.1, v.2)) := by
  intro a v
  have hw := hin.w64
  obtain ⟨hr, hrec⟩ := hin.stir h1
  have hpre := stirPre hD h1 hin.a1 hr hrec
  unfold lgPStir
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  refine Spec.emit_step (w := ow r) (fun _ _ => by exact hρ.r) fun rr vs2 e2 hrr => ?_
  refine Spec.emit_step (w := ow lx) (fun _ _ => by exact hρ.lx) fun lxr vs3 e3 hlx => ?_
  rw [hin.lx] at hlx
  refine Spec.gen_step (gLnC_lg ρ hD (w := lxr) hin.a0 hin.a1) (fun vs hv => hlx.mono hv)
    fun ly vs4 e4 hly => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun plus vs5 e5 hp => ?_
  refine Spec.gen_step (gStirC_sv ρ (a := ar) (r := rr) (plus := plus) (lyl := ly) (pl := false)
      hpre)
    (fun vs hv => ⟨ha.mono (by ext_tac), hrr.mono (by ext_tac), hp.mono hv,
      hly.mono (by ext_tac)⟩) fun o vs6 e6 ⟨s1, s2, _⟩ => ?_
  exact Spec.ret fun vs hv => ⟨s1.mono hv, s2.mono hv⟩

theorem lgPT_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (hD : LgData D)
    {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) {c : ℕ × ℕ × ℕ} (hwt : wt < 2 ^ 64)
    (t0 : 0 < wt % 2 ^ 63) (t1 : wt % 2 ^ 63 ≤ 0x3fe0000000000000)
    (hlt : lt = Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits (wt % 2 ^ 63) : Binary64)) :
    let v := gEval (2 ^ 192 + wFix wt).toNat + gEval (2 ^ 192 - wFix wt).toNat -
      lgLn D (wt % 2 ^ 63)
    Spec ρ (lgPT D c) (fun vs => Cst vs c) (fun o vs => SV vs o v ∧ |v| ≤ 2 ^ 226) := by
  intro v
  have hAt : wt % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have m2 : magW (wt % 2 ^ 63) ≤ 2 ^ 191 := magW_half ▸ magW_mono t1
  have t2 : wt % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have hx : wFix wt = if decide (2 ^ 63 ≤ wt) then -(magW (wt % 2 ^ 63) : ℤ)
      else (magW (wt % 2 ^ 63) : ℤ) := by
    rw [wFix_eq]; simp only [decide_eq_true_eq]
  have hxb : -(2 ^ 191 : ℤ) ≤ wFix wt ∧ wFix wt ≤ 2 ^ 191 := by
    have : (magW (wt % 2 ^ 63) : ℤ) ≤ 2 ^ 191 := by exact_mod_cast m2
    rw [hx]; split_ifs <;> omega
  set A : ℕ := (2 ^ 192 + wFix wt).toNat with hAd
  set B : ℕ := (2 ^ 192 - wFix wt).toNat with hBd
  have hAc : (A : ℤ) = 2 ^ 192 + wFix wt := by rw [hAd]; omega
  have hBc : (B : ℤ) = 2 ^ 192 - wFix wt := by rw [hBd]; omega
  have hA1 : 2 ^ 191 ≤ A := by omega
  have hA2 : A < 33 * 2 ^ 192 := by omega
  have hB1 : 2 ^ 191 ≤ B := by omega
  have hB2 : B < 33 * 2 ^ 192 := by omega
  have b1 := (cell_ok hA1 hA2).2.2
  have b2 := (cell_ok hB1 hB2).2.2
  have b3 := lgLn_bnd hD t0 t2
  have bs : |gEval A + gEval B| ≤ 2 ^ 225 :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add b1.le b2.le) (by norm_num))
  have bv : |v| ≤ 2 ^ 226 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add bs b3) (by norm_num))
  unfold lgPT
  refine Spec.start fun vs0 hc => ?_
  refine Spec.emit_step (w := ow wt) (fun _ _ => by exact hρ.wt) fun wtr vs1 e1 hwtr => ?_
  refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun m vs2 e2 hm => ?_
  refine Spec.emit_step (w := ow (wt % 2 ^ 63))
    (fun vs hv => by
      rw [sem_and (hwtr.mono (by ext_tac)) (hm.mono hv), ow_and hwt (by norm_num)])
    fun atr vs3 e3 hat => ?_
  refine Spec.emit_step (w := ow (if decide (2 ^ 63 ≤ wt) then 1 else 0))
    (fun vs hv => by rw [sem_shr (hwtr.mono (by ext_tac)), shr63 hwt])
    fun st vs4 e4 hst => ?_
  refine Spec.gen_step (gFix_spec ρ (c := c) (a := atr) hAt (wE_small (by omega)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hat.mono (by ext_tac)⟩) fun Xt vs5 e5 hXt => ?_
  refine Spec.gen_step (gCneg_mag_spec ρ (c := c) (s := st) (b := decide (2 ^ 63 ≤ wt))
      (x := Xt) (n := magW (wt % 2 ^ 63)) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hst.mono (by ext_tac), hXt.mono hv⟩)
    fun tf vs6 e6 htf => ?_
  have htf' : SV vs6 tf (wFix wt) := htf.eq hx.symm
  refine Spec.gen_step (gConst_spec ρ (c := 2 ^ 192) (n := 8)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (fun _ _ => trivial)
    fun one vs7 e7 hone => ?_
  have honeS : SV vs7 one (2 ^ 192) :=
    (SV.ofNat hone (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 192 < 255))).eq
      (by norm_num)
  refine Spec.gen_step (gSAdd_spec ρ (c := c) (x := one) (y := tf) (a := 2 ^ 192) (b := wFix wt)
      (by rw [abs_of_nonneg (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), honeS.mono hv, htf'.mono (by ext_tac)⟩)
    fun u1 vs8 e8 hu1 => ?_
  refine Spec.gen_step (gCellC_sv ρ (a := u1) (A := A) hA1 hA2)
    (fun vs hv => (hu1.mono hv).eq hAc.symm) fun g1 vs9 e9 hg1 => ?_
  refine Spec.gen_step (gSSub_spec ρ (c := c) (x := one) (y := tf) (a := 2 ^ 192) (b := wFix wt)
      (by rw [abs_of_nonneg (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), honeS.mono (by ext_tac), htf'.mono (by ext_tac)⟩)
    fun u2 vs10 e10 hu2 => ?_
  refine Spec.gen_step (gCellC_sv ρ (a := u2) (A := B) hB1 hB2)
    (fun vs hv => (hu2.mono hv).eq hBc.symm) fun g2 vs11 e11 hg2 => ?_
  refine Spec.emit_step (w := ow lt) (fun _ _ => by exact hρ.lt) fun ltr vs12 e12 hltr => ?_
  rw [hlt] at hltr
  refine Spec.gen_step (gLnC_lg ρ hD (w := ltr) t0 t2) (fun vs hv => hltr.mono hv)
    fun l vs13 e13 hl => ?_
  refine Spec.gen_step (gSAdd_spec ρ (c := c) (x := g1) (y := g2)
      (lt_of_le_of_lt bs (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hg1.mono (by ext_tac), hg2.mono (by ext_tac)⟩)
    fun s vs14 e14 hs => ?_
  exact Spec.last (gSSub_spec ρ (c := c) (x := s) (y := l)
      (a := gEval A + gEval B) (b := lgLn D (wt % 2 ^ 63)) (lt_of_le_of_lt bv (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv, hl.mono (by ext_tac)⟩)
    fun _ _ _ h => ⟨h, bv⟩

theorem lgPReflC_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (hD : LgData D)
    {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt)
    (hn : 2 ^ 63 ≤ w) (h1 : 0x3fe0000000000000 ≤ w % 2 ^ 63)
    (hz : ¬ zIdxM (w % 2 ^ 63) < 28) (h2 : w % 2 ^ 63 < 0x4040000000000000) :
    Spec ρ (lgPReflC D) (fun vs => vs = [])
      (LgPost (gEval (2 ^ 192 + wFix wt).toNat + gEval (2 ^ 192 - wFix wt).toNat -
        lgLn D (wt % 2 ^ 63) - gEval (2 ^ 192 + magW (w % 2 ^ 63)), 0)) := by
  have hw := hin.w64
  obtain ⟨hwt, t0, t1, -, hlt⟩ := hin.refl hn h1 hz
  have hA : w % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have m1 := magW_ge_half h1
  have m2 := magW_lt_32 h2
  set A : ℕ := 2 ^ 192 + magW (w % 2 ^ 63) with hAd
  have hA1 : 2 ^ 191 ≤ A := by omega
  have hA2 : A < 33 * 2 ^ 192 := by omega
  unfold lgPReflC
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  refine Spec.gen_step (lgPT_spec ρ hD hρ (c := c) hwt t0 t1 hlt)
    (fun vs hv => hc.mono hv) fun s vs2 e2 ⟨hs, sb⟩ => ?_
  refine Spec.gen_step (gFix_spec ρ (c := c) (a := ar) hA (wE_small h2))
    (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono (by ext_tac)⟩) fun X vs3 e3 hX => ?_
  have hXS : SV vs3 X (magW (w % 2 ^ 63) : ℤ) := SV.ofNat hX (by omega)
  refine Spec.gen_step (gConst_spec ρ (c := 2 ^ 192) (n := 8)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (fun _ _ => trivial)
    fun one vs4 e4 hone => ?_
  have honeS : SV vs4 one (2 ^ 192) :=
    (SV.ofNat hone (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 192 < 255))).eq
      (by norm_num)
  refine Spec.gen_step (gSAdd_spec ρ (c := c) (x := one) (y := X) (a := 2 ^ 192)
      (b := (magW (w % 2 ^ 63) : ℤ)) (by rw [abs_of_nonneg (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), honeS.mono hv, hXS.mono (by ext_tac)⟩)
    fun u3 vs5 e5 hu3 => ?_
  refine Spec.gen_step (gCellC_sv ρ (a := u3) (A := A) hA1 hA2)
    (fun vs hv => (hu3.mono hv).eq (by rw [hAd]; push_cast; rfl))
    fun g3 vs6 e6 hg3 => ?_
  have b3 := (cell_ok hA1 hA2).2.2
  refine Spec.gen_step (gSSub_spec ρ (c := c) (x := s) (y := g3)
      (lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt (add_le_add sb b3.le) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono (by ext_tac), hg3.mono hv⟩)
    fun V vs7 e7 hV => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun E vs8 e8 hE => ?_
  exact Spec.ret fun vs hv => ⟨hV.mono (by ext_tac), hE.mono hv⟩

theorem lgPReflS_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (hD : LgData D)
    {w r wt lx lt : ℕ} (hρ : LgEnv ρ w r wt lx lt) (hin : LgIn w r wt lx lt)
    (hn : 2 ^ 63 ≤ w) (hz : ¬ zIdxM (w % 2 ^ 63) < 28)
    (h1 : 0x4040000000000000 ≤ w % 2 ^ 63) :
    let a := w % 2 ^ 63
    let g := stirV (wM a) ((wE a : ℤ) - 1075) (lgRho a r) (lgLn D a) true
    Spec ρ (lgPReflS D) (fun vs => vs = [])
      (LgPost (gEval (2 ^ 192 + wFix wt).toNat + gEval (2 ^ 192 - wFix wt).toNat -
        lgLn D (wt % 2 ^ 63) - g.1, 0)) := by
  intro a g
  have hw := hin.w64
  obtain ⟨hwt, t0, t1, a52, hlt⟩ := hin.refl hn (by omega) hz
  obtain ⟨hr, hrec⟩ := hin.stir h1
  have hpre := stirPre hD h1 hin.a1 hr hrec
  have hE : (wE a : ℤ) - 1075 < 0 := by
    have : wE a < 1075 := by unfold wE; omega
    omega
  unfold lgPReflS
  refine Spec.start fun vs0 _ => ?_
  refine Spec.gen_step (lgPre_spec ρ hρ hw) (fun _ _ => trivial)
    fun ⟨c, wr, ar⟩ vs1 e1 ⟨hc, hwr, ha⟩ => ?_
  dsimp only at hc hwr ha ⊢
  refine Spec.gen_step (lgPT_spec ρ hD hρ (c := c) hwt t0 t1 hlt)
    (fun vs hv => hc.mono hv) fun s vs2 e2 ⟨hs, sb⟩ => ?_
  refine Spec.emit_step (w := ow r) (fun _ _ => by exact hρ.r) fun rr vs3 e3 hrr => ?_
  refine Spec.emit_step (w := ow lx) (fun _ _ => by exact hρ.lx) fun lxr vs4 e4 hlx => ?_
  rw [hin.lx] at hlx
  refine Spec.gen_step (gLnC_lg ρ hD (w := lxr) hin.a0 hin.a1) (fun vs hv => hlx.mono hv)
    fun ly vs5 e5 hly => ?_
  refine Spec.emit_step (w := ow 1) (fun _ _ => rfl) fun plus vs6 e6 hp => ?_
  refine Spec.gen_step (gStirC_sv ρ (a := ar) (r := rr) (plus := plus) (lyl := ly) (pl := true)
      hpre)
    (fun vs hv => ⟨ha.mono (by ext_tac), hrr.mono (by ext_tac), hp.mono hv,
      hly.mono (by ext_tac)⟩) fun o vs7 e7 ⟨s1, _, s3⟩ => ?_
  have gb : |g.1| ≤ 2 ^ 254 + 2 ^ 248 := s3 hE
  refine Spec.gen_step (gSSub_spec ρ (c := c) (x := s) (y := o.take 8)
      (lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt (add_le_add sb gb) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono (by ext_tac), s1.mono hv⟩)
    fun V vs8 e8 hV => ?_
  refine Spec.emit_step (w := ow 0) (fun _ _ => rfl) fun E vs9 e9 hE' => ?_
  exact Spec.ret fun vs hv => ⟨hV.mono (by ext_tac), hE'.mono hv⟩

end Mathri.Lgamma
