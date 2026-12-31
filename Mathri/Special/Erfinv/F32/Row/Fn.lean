/-
The binary32 kernel of `erf⁻¹`, `erfc⁻¹` and `Φ⁻¹` (docs/erfinv.md): the result in binary64 within `2^-40`
relatively, from one table of 256 rows of 8 coefficients.

    |z| ≤ 1/2:   z·P(z² - c)        z = erf(result); 33 rows, c a multiple of 1/128
    otherwise    ±P(q - c)          q = 1 - |z| from 2^-24 on: 184 rows, 8 to a binade
                                    q = -ln(1 - |z|) below:     22 rows, 8 to a binade

The row of `q` comes from the first bits of its word, `c` the middle of the row: the same for both `q`, whose
rows do not meet, and between them there is room for the rows of `z²`. `P` has degree 7, by Estrin's scheme,
with FMA or without (`nf`).

The programs (`fnZ`) take this value when no binary32 value or midpoint is near (`tie`), else the binary64 `slow`.
-/
module

public import Mathri.Special.Erfinv.F32.Row.Near
public import Mathri.Special.Erfinv.F32.Row.Eval
public import Mathri.Pow.F32.Fn
public import Mathri.F64.Word
import Mathri.F32.Word
import Mathri.F32.Cmp
public import Mathri.Log2.F32.Inst

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-! ## The models -/

/-- `1.5·2^45`: added to `z²`, it leaves `128·z²`, rounded, in the low bits. -/
abbrev wB : ℕ := 0x42c8000000000000

/-- The row of `z`, near zero. -/
def cenI (z : Binary64) : BitVec 64 := (bits64 (z * z + f64w wB) &&& 63#64) + 184#64
/-- The argument of its polynomial. -/
def cenT (z : Binary64) : Binary64 := z * z - (z * z + f64w wB - f64w wB)
/-- The row of `q`. -/
def tailI (q : Binary64) : BitVec 64 := bits64 q >>> 49 - 7992#64
/-- The argument of its polynomial. -/
def tailT (q : Binary64) : Binary64 :=
  q - d64 ((bits64 q &&& 0xfffe000000000000#64) ||| 0x1000000000000#64).toNat

/-- The coefficient `k` of the row that starts at the word `r`. -/
def coefW (T : List (BitVec 64)) (r : BitVec 32) (k : ℕ) : Binary64 :=
  d64 (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat

/-- The polynomial of the row `i`. -/
def rowF (nf : Bool) (T : List (BitVec 64)) (i : BitVec 64) (t : Binary64) : Binary64 :=
  let r := i.setWidth 32 <<< 3
  est nf t (coefW T r 0) (coefW T r 1) (coefW T r 2) (coefW T r 3) (coefW T r 4) (coefW T r 5)
    (coefW T r 6) (coefW T r 7)

/-- `|z| ≤ 1/2`. -/
def cenP (z : Binary64) : Bool := decide ((absW z).toNat < 0x3fe0000000000001)

/-- The kernel. -/
def kerF (nf : Bool) (T : List (BitVec 64)) (q z : Binary64) : Binary64 :=
  (if cenP z = true then z else d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat) *
    rowF nf T (if cenP z = true then cenI z else tailI q) (if cenP z = true then cenT z else tailT q)

/-- `log2` of a binary32 value. -/
def lg2 (x : Binary32) : Binary64 := Pow.pwLog Log2.F32.Inst.W x

/-- `erfc⁻¹ v`: `z = 1 - v`, `q = min(v, 2 - v)` or its logarithm. -/
def erfcF (nf : Bool) (T : List (BitVec 64)) (v : Binary32) : Binary64 :=
  let w := ExecFloat.Binary.toNatBits v
  kerF nf T
    (if w < 0x33800000 then d64 0xbfe62e42fefa39ef * lg2 v
      else if w < 0x3f800000 then extF v else f64w 0x4000000000000000 - extF v)
    (f64w wOne64 - extF v)

/-- `erf⁻¹ x`. -/
def erfF (nf : Bool) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  kerF nf T (f64w wOne64 - extF (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31))) (extF x)

/-- `Φ⁻¹ x = -√2·erfc⁻¹ (2x)`. -/
def ndtrF (nf : Bool) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  f64w 0xbff6a09e667f3bcd * erfcF nf T (x + x)

/-- The binary64 that the programs round: the kernel's on `d` off the ties, else that of `slow`. -/
def fnZ (d : ℕ → Bool) (y s : Binary32 → Binary64) (x : Binary32) : Binary64 :=
  if d (ExecFloat.Binary.toNatBits x) = true then if tie (y x) = true then s x else y x else s x

/-! ## The terms -/

variable {Γ : List Ty}

/-- The coefficient `k`. -/
def coefIR (T : List (BitVec 64)) (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "erfinvf_rows" T (.iadd r (.word (BitVec.ofNat 32 k))))

/-- The kernel, on `[z, q]`. -/
def kerBody (nf : Bool) (T : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .note (.rem "|z| <= 1/2: the row of z^2 rounded to a multiple of 1/128, which the addition of") <|
  .note (.rem "1.5*2^45 leaves in the low bits of s; tc = z^2 minus that.") <|
  .let_ "cen" (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3fe0000000000001#64)) <|
  -- [cen, z, q]
  .let_ "zz" (.mul64 (v# 1) (v# 1)) <|
  .let_ "s" (.add64 (v# 0) (.f64 wB)) <|
  -- [s, zz, cen, z, q]
  .let_ "ic" (.iadd (.and (.bits64 (v# 0)) (.word 63#64)) (.word 184#64)) <|
  .let_ "tc" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wB))) <|
  -- [tc, ic, s, zz, cen, z, q]
  .note (.rem "\nElse the row of q, 8 to a binade; tq = q minus the middle of the row.") <|
  .let_ "w" (.bits64 (v# 6)) <|
  .let_ "iq" (.isub (.shr (v# 0) 49) (.word 7992#64)) <|
  .let_ "tq" (.sub64 (v# 8) (.ofBits64 (.or (.and (v# 1) (.word 0xfffe000000000000#64)) (.word 0x1000000000000#64)))) <|
  -- [tq, iq, w, tc, ic, s, zz, cen, z, q]
  .let_ "sg" (.ofBits64 (.or (.word 0x3ff0000000000000#64) (.and (.bits64 (v# 8)) (.word wSgn64)))) <|
  -- [sg, tq, iq, w, tc, ic, s, zz, cen, z, q]
  .let_ "i" (.ite (v# 8) (v# 5) (v# 2)) <|
  .let_ "t" (.ite (v# 9) (v# 5) (v# 2)) <|
  .let_ "m" (.ite (v# 10) (v# 11) (v# 2)) <|
  -- [m, t, i, …]
  .note (.rem "\nThe polynomial of degree 7 of the row in t, by Estrin's scheme.") <|
  .let_ "r" (.shl (.trunc (v# 2)) 3) <|
  .let_ "t2" (.mul64 (v# 2) (v# 2)) <|
  -- [t2, r, m, t, …]
  .mul64 (v# 2) (fmaNIR nf (.mul64 (v# 0) (v# 0))
    (fmaNIR nf (v# 0) (fmaNIR nf (v# 3) (coefIR T (v# 1) 7) (coefIR T (v# 1) 6))
      (fmaNIR nf (v# 3) (coefIR T (v# 1) 5) (coefIR T (v# 1) 4)))
    (fmaNIR nf (v# 0) (fmaNIR nf (v# 3) (coefIR T (v# 1) 3) (coefIR T (v# 1) 2))
      (fmaNIR nf (v# 3) (coefIR T (v# 1) 1) (coefIR T (v# 1) 0))))

/-- A call of the kernel. -/
def kerIR (nf : Bool) (T : List (BitVec 64)) (q z : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["q", "z"]) (if nf then "erfinvf_row_nf" else "erfinvf_row") .hot
    (kerBody nf T) (.tcons q (.tcons z .tnil))

/-- `erfc⁻¹ v`, on `[v]`. -/
def erfcBody (nf : Bool) (T : List (BitVec 64)) : Exp [.f32] .f64 :=
  .note (.rem "erfc^-1(v), 0 < v < 2: z = 1 - v = erf of the result; q = min(v, 2 - v), the smaller") <|
  .note (.rem "tail, or -log(v) for v < 2^-24.") <|
  .let_ "w" (.bits (v# 0)) <|
  .let_ "vd" (.ext (v# 1)) <|
  .let_ "up" (.sub64 (.f64 0x4000000000000000) (v# 0)) <|
  -- [up, vd, w, v]
  .let_ "u" (.ite (.ult (v# 2) (.word 0x3f800000#32)) (v# 1) (v# 0)) <|
  -- [u, up, vd, w, v]
  .let_ "q" (.ite (.ult (v# 3) (.word 0x33800000#32))
    (.mul64 (.ofBits64 (.word 0xbfe62e42fefa39ef#64))
      (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2" .hot (Pow.pwLogIR Log2.F32.Inst.W)
        (.tcons (v# 4) (.tcons (v# 3) .tnil)))) (v# 0)) <|
  -- [q, u, up, vd, w, v]
  kerIR nf T (v# 0) (.sub64 (.f64 wOne64) (v# 3))

/-- A call of it. -/
def erfcIR (nf : Bool) (T : List (BitVec 64)) (v : Exp Γ .f32) : Exp Γ .f64 :=
  .call (ps := [.f32]) (params := ["v"]) (if nf then "erfcinvf_ker_nf" else "erfcinvf_ker") .hot
    (erfcBody nf T) (.tcons v .tnil)

/-- `erf⁻¹ x`, on `[ux, x]`. -/
def erfIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  kerIR nf T (.sub64 (.f64 wOne64) (.ext (.ofBits (.and (v# 0) (.word 0x7fffffff#32))))) (.ext (v# 1))

/-- `Φ⁻¹ x`, on `[ux, x]`. -/
def ndtrIR (nf : Bool) (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  .mul64 (.f64 0xbff6a09e667f3bcd) (erfcIR nf T (.add (v# 1) (v# 1)))

/-- `pickZ`: the listed binary64, else that of `k`. -/
def pickIR (H : ExHash) (E : List (ℕ × ℕ)) (k : Exp (.u32 :: Γ) .f64) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "Exceptions (perfect hash): a listed input gives its double.") <|
  .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0)) (.ofBits64 (cpValIR H E)) k

/-- The binary64 program `B` behind the exceptions `E`, on `[x]`: what decides the ties. -/
def slowBody (nm : String) (B : Exp [.f64] .f64) (H : ExHash) (E : List (ℕ × ℕ)) : Exp [.f32] .f64 :=
  .let_ "" (.bits (v# 0)) (pickIR H E (coreIR nm B))

/-- `fnZ`, on `[ux, x]`: the kernel `y` where `dom` holds, and a call of `slow` for the rest. -/
def fnZIR (nm : String) (slow : Exp [.f32] .f64) (dom : Exp [.u32, .f32] .bool)
    (y : Exp [.u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .ite (.expect dom true)
    (.let_ "y" y <|
      .note (.rem "\nDoes y, within 2^-39 of the result, decide its rounding? It does when the 28 bits of its") <|
      .note (.rem "word beyond those of a float and a midpoint are not near 0.") <|
      .ite (.expect (.ult (.and (.iadd (.bits64 (v# 0)) (.word 0x8000#64)) (.word 0xfffffff#64))
          (.word 0x10000#64)) false)
        (.call (ps := [.f32]) (params := ["x"]) nm .cold slow (.tcons (v# 2) .tnil)) (v# 0))
    (.call (ps := [.f32]) (params := ["x"]) nm .cold slow (.tcons (v# 1) .tnil))

/-- `_cr`. -/
def crZIR (z : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 := .let_ "" (.bits (v# 0)) (.rnd z)

/-- `_in`, with the test `dom` of `ux`. -/
def inZIR (dom : Exp [.f64, .u32, .f32] .bool) (z : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0)) <|
  .let_ "v" z <|
  .ite dom F32.tail2IR (.let_ "" (.rnd (v# 0)) (.tcons (v# 0) (.tcons (v# 0) .tnil)))

/-! ## The terms are the models -/

abbrev pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem kerIR_eval (nf : Bool) (T : List (BitVec 64)) (q z : Exp Γ .f64) (ρ : Env Γ) :
    (kerIR nf T q z).evalP pool ρ = kerF nf T (q.evalP pool ρ) (z.evalP pool ρ) := by
  show (kerBody nf T).evalP pool (.cons (z.evalP pool ρ) (.cons (q.evalP pool ρ) .nil)) = _
  generalize z.evalP pool ρ = z'
  generalize q.evalP pool ρ = q'
  have hc : decide (BitVec.toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z') &&& 0x7fffffffffffffff#64) <
      (0x3fe0000000000001#64).toNat) = cenP z' := rfl
  have h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (z' * z' + ExecFloat.Binary.ofNatBits wB)) &&& 63#64) +
      184#64 = cenI z' := rfl
  have h2 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q') >>> 49 - 7992#64 = tailI q' := rfl
  have h3 : z' * z' - (z' * z' + ExecFloat.Binary.ofNatBits wB - ExecFloat.Binary.ofNatBits wB) = cenT z' := rfl
  have h4 : q' - ExecFloat.Binary.ofNatBits (BitVec.toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q') &&&
      0xfffe000000000000#64 ||| 0x1000000000000#64)) = tailT q' := rfl
  have h5 : ∀ (r : BitVec 32) (k : ℕ), (ExecFloat.Binary.ofNatBits
      (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat : Binary64) = coefW T r k := fun _ _ => rfl
  simp only [kerBody, Exp.evalP, Env.get, fmaNIR_eval, coefIR]
  simp only [hc, h1, h2, h3, h4, h5]
  rfl

/-- The call of the logarithm. -/
private theorem lgCall_eval (v : Exp Γ .f32) (w : Exp Γ .u32) (ρ : Env Γ) :
    (Exp.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2" .hot (Pow.pwLogIR Log2.F32.Inst.W)
      (.tcons v (.tcons w .tnil)) : Exp Γ .f64).evalP pool ρ = lg2 (v.evalP pool ρ) :=
  Pow.pwLogIR_ok Log2.F32.Inst.W (w.evalP pool ρ) (v.evalP pool ρ)

theorem erfcIR_eval (nf : Bool) (T : List (BitVec 64)) (v : Exp Γ .f32) (ρ : Env Γ) :
    (erfcIR nf T v).evalP pool ρ = erfcF nf T (v.evalP pool ρ) := by
  show (erfcBody nf T).evalP pool (.cons (v.evalP pool ρ) .nil) = _
  generalize v.evalP pool ρ = v'
  unfold erfcBody
  have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v')).toNat = ExecFloat.Binary.toNatBits v' := F32.word32_toNat v'
  have n1 : (0x3f800000#32 : BitVec 32).toNat = 0x3f800000 := rfl
  have n2 : (0x33800000#32 : BitVec 32).toNat = 0x33800000 := rfl
  have n3 : (0xbfe62e42fefa39ef#64 : BitVec 64).toNat = 0xbfe62e42fefa39ef := rfl
  generalize hL : (Exp.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2" .hot
    (Pow.pwLogIR Log2.F32.Inst.W) (.tcons (v# 4) (.tcons (v# 3) .tnil)) :
      Exp [.f64, .f64, .f64, .u32, .f32] .f64) = L
  have hl : ∀ ρ : Env [.f64, .f64, .f64, .u32, .f32], L.evalP pool ρ = lg2 (ρ.get (.succ (.succ (.succ (.succ .zero))))) :=
    fun ρ => hL ▸ lgCall_eval _ _ ρ
  simp only [Exp.evalP, kerIR_eval, hl, Env.get, hw, n1, n2, n3, decide_eq_true_eq]
  unfold erfcF
  rfl

theorem erfIR_eval (nf : Bool) (T : List (BitVec 64)) (x : Binary32) :
    (erfIR nf T).evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      erfF nf T x := by
  simp only [erfIR, Exp.evalP, Env.get, kerIR_eval]
  rw [F32.word_abs_toNat _ (F32.bits32_lt x)]
  rfl

theorem ndtrIR_eval (nf : Bool) (T : List (BitVec 64)) (ux : BitVec 32) (x : Binary32) :
    (ndtrIR nf T).evalP pool (.cons ux (.cons x .nil)) = ndtrF nf T x := by
  simp only [ndtrIR, Exp.evalP, Env.get, erfcIR_eval]
  rfl

theorem pickIR_eval {H : ExHash} {E : List (ℕ × ℕ)} (hok : cpHashOK H E = true)
    (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (pickIR H E k).evalP pool (.cons ux ρ) =
      match cpLook E ux with
      | some z => f64w z
      | none => k.evalP pool (.cons ux ρ) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  have hlt := H.slot_lt hb ux
  have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
  have hv := cpValIR_evalM .nearest pool hb E ux ρ
  rw [evalM_rn] at hv
  simp only [pickIR, cpSlotIR, Exp.evalP, Env.get, hs, cpKeys_length, hv, Nat.mod_eq_of_lt hlt,
    decide_eq_true_eq]
  by_cases hk : (cpKeys H E).getD (H.slot ux).toNat 0 = ux
  · rw [ite_eq_left hk] at hL
    rw [ite_eq_left hk]
    cases hz : cpLook E ux with
    | none => rw [hz] at hL; simp at hL
    | some z =>
      rw [hz, Option.map_some, Option.some_inj] at hL
      obtain ⟨q, hq, -, e⟩ := F32.cpLook_some' hz
      have hzq : z < 2 ^ 64 := e ▸ hfit q hq
      rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
  · rw [ite_eq_right hk] at hL
    rw [ite_eq_right hk]
    cases hz : cpLook E ux with
    | none => rfl
    | some z => rw [hz] at hL; simp at hL

theorem slowBody_eval {nm : String} {B : Exp [.f64] .f64} {G : Binary64 → Binary64}
    (hB : ∀ u, B.evalP pool (.cons u .nil) = G u) {H : ExHash} {E : List (ℕ × ℕ)}
    (hok : cpHashOK H E = true) (x : Binary32) :
    (slowBody nm B H E).evalP pool (.cons x .nil) = pickZ E (ExecFloat.Binary.toNatBits x) (G (extF x)) := by
  show (pickIR H E (coreIR nm B)).evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (.cons x .nil)) = _
  rw [pickIR_eval hok]
  unfold pickZ
  cases cpLook E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z => rfl
  | none => exact hB (extF x)

theorem fnZIR_eval {nm : String} {slow : Exp [.f32] .f64} {s : Binary32 → Binary64}
    (hs : ∀ x, slow.evalP pool (.cons x .nil) = s x) {dom : Exp [.u32, .f32] .bool} {d : ℕ → Bool}
    (hd : ∀ x : Binary32, dom.evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      d (ExecFloat.Binary.toNatBits x)) {y : Exp [.u32, .f32] .f64} {yF : Binary32 → Binary64}
    (hy : ∀ x : Binary32, y.evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = yF x)
    (x : Binary32) :
    (fnZIR nm slow dom y).evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      fnZ d yF s x := by
  have ht : ∀ y : Binary64, decide (((bits64 y + 0x8000#64) &&& 0xfffffff#64).toNat <
      (0x10000#64 : BitVec 64).toNat) = tie y := fun _ => rfl
  simp only [fnZIR, Exp.evalP, Env.get, hd, hy]
  unfold fnZ
  rw [← ht (yF x), ← hs x]
  rfl

variable {z : Exp [.u32, .f32] .f64} {Z : Binary32 → Binary64}

theorem crZIR_run (hz : ∀ x : Binary32, z.evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (.cons x .nil)) = Z x) (name : String) (x : Binary32) :
    (⟨name, crZIR z⟩ : Fn1).run x = rndF (Z x) := congrArg rndF (hz x)

theorem inZIR_run (hz : ∀ x : Binary32, z.evalP pool (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (.cons x .nil)) = Z x) {dom : Exp [.f64, .u32, .f32] .bool} {d : ℕ → Bool}
    (hd : ∀ (v : Binary64) (x : Binary32), dom.evalP pool
      (.cons v (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
        d (ExecFloat.Binary.toNatBits x)) (name : String) (x : Binary32) :
    (⟨name, inZIR dom z⟩ : Fn1I).run x =
      if d (ExecFloat.Binary.toNatBits x) = true then
        ((F32.tail2FM .nearest (Z x)).1, (F32.tail2FM .nearest (Z x)).2.1)
      else (rndF (Z x), rndF (Z x)) := by
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM inZIR
  have hr : ∀ a : Binary64, F64.rndM .nearest a = rndF a := fun _ => rfl
  simp only [Exp.evalM, Env.get, evalM_rn _ z, hz, evalM_rn _ dom, hd]
  split_ifs with h
  · rw [F32.tail2IR_evalM]
  · rfl

end Mathri.Special.Erfinv.F32.Row
