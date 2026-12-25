/-
The last stage of `erfc_cr`'s accurate path above `7/16` as a straight-line word program (`gEcOut`):
from the two words of `Th = ⌊T/2^128⌋`, the word of `J = ⌊Y/2^128⌋` and the exponent `E` of `x`,
the word `ecOut (Th·2^q/2^10) a eb` of `Mathri.Erfc.ecuN` (`gEcOut_spec`).

`Th·2^q/2^10` is `Th` shifted right by `10 - q`: its low word `Glo` and its high word `Ghi`. The
decision tests `Glo` and `Ghi mod 2^a` against all zeros and all ones with `ltu`, without branches.
-/
module

public import Mathri.Erfc.F64.CR.Acc
public import Mathri.IR.LinLong
import Mathri.IR.LinWord
import Mathri.Erfc.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000

/-- The output stage, `c` the constants (`gCst`). -/
def gEcOut (c : ℕ × ℕ × ℕ) (lo hi J E : ℕ) : Gen ℕ := do
  let c63 ⇐ Gen.noted "\nOutput: hi:lo = floor(T/2^128). q = 0, 1 or 2 normalizes it, without branches:\nghi:glo = floor(hi:lo * 2^q / 2^10)."
    (Gen.emit (.const (ow (2 ^ 63))))
  let c62 ⇐ Gen.emit (.const (ow (2 ^ 62)))
  let b1 ⇐ Gen.emit (.ltu hi c63)
  let b2 ⇐ Gen.emit (.ltu hi c62)
  let q ⇐ Gen.emit (.add b1 b2)
  let k10 ⇐ Gen.emit (.const (ow 10))
  let k ⇐ Gen.emit (.sub k10 q)
  let k64 ⇐ Gen.emit (.const (ow 64))
  let k' ⇐ Gen.emit (.sub k64 k)
  let l1 ⇐ Gen.emit (.shrv lo k)
  let l2 ⇐ Gen.emit (.shlv hi k')
  let glo ⇐ Gen.emit (.add l1 l2)
  let ghi ⇐ Gen.emit (.shrv hi k)
  let k896 ⇐ Gen.noted "\ncc = 899 + max(E - 896, 127) + q. a = max(cc - J, 0) is the extra shift of a\nsubnormal result, eb = max(J - cc, 0) its exponent field."
    (Gen.emit (.const (ow 896)))
  let d ⇐ Gen.emit (.sub E k896)
  let k127 ⇐ Gen.emit (.const (ow 127))
  let lt ⇐ Gen.emit (.ltu d k127)
  let S ⇐ Gen.emit (.sel lt k127 d)
  let k899 ⇐ Gen.emit (.const (ow 899))
  let c1 ⇐ Gen.emit (.add k899 S)
  let cc ⇐ Gen.emit (.add c1 q)
  let lt2 ⇐ Gen.emit (.ltu J cc)
  let a0 ⇐ Gen.emit (.sub cc J)
  let a ⇐ Gen.emit (.sel lt2 a0 c.2.2)
  let e0 ⇐ Gen.emit (.sub J cc)
  let eb ⇐ Gen.emit (.sel lt2 c.2.2 e0)
  let p ⇐ Gen.noted "\nThe cell is decided if the bits below it (low = ghi mod 2^a, and glo) are neither\nall zeros nor all ones; ltu gives these tests without branches."
    (Gen.emit (.shlv c.2.1 a))
  let ma ⇐ Gen.emit (.sub p c.2.1)
  let low ⇐ Gen.emit (.and ghi ma)
  let nz1 ⇐ Gen.emit (.ltu c.2.2 glo)
  let nz2 ⇐ Gen.emit (.ltu c.2.2 low)
  let d1 ⇐ Gen.emit (.add nz1 nz2)
  let all ⇐ Gen.emit (.const (ow (2 ^ 64 - 1)))
  let ne1 ⇐ Gen.emit (.ltu glo all)
  let ne2 ⇐ Gen.emit (.ltu low ma)
  let d2 ⇐ Gen.emit (.add ne1 ne2)
  let ok ⇐ Gen.emit (.sel d1 d2 c.2.2)
  let n0 ⇐ Gen.noted "\nResult: the cell number n = eb*2^53 + floor(ghi / 2^a), or 2^64 - 1 when undecided."
    (Gen.emit (.shrv ghi a))
  let n1 ⇐ Gen.emit (.shl eb 53)
  let n ⇐ Gen.emit (.add n0 n1)
  Gen.emit (.sel ok n all)

/-- `⌊(H·2^64 + L)/2^k⌋` in two words. -/
private theorem shr128 (H L k : ℕ) (hL : L < 2 ^ 64) (hk : k ≤ 64) :
    (H * 2 ^ 64 + L) / 2 ^ k / 2 ^ 64 = H / 2 ^ k ∧
      (H * 2 ^ 64 + L) / 2 ^ k % 2 ^ 64 = (L / 2 ^ k + H * 2 ^ (64 - k)) % 2 ^ 64 := by
  have e64 : (2 : ℕ) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hP : 0 < 2 ^ (64 - k) := by positivity
  have hK : 0 < 2 ^ k := by positivity
  have h1 : (H * 2 ^ 64 + L) / 2 ^ k = L / 2 ^ k + H * 2 ^ (64 - k) := by
    rw [e64, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hK]
  have hl : L / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hK, ← e64]; exact hL
  refine ⟨?_, by rw [h1]⟩
  rw [h1, e64, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- What `gEcOut` computes, from `Th`, `J` and `E`. -/
def ecOutN (Th J E : ℕ) : ℕ :=
  let q := ecq Th
  let c := 899 + (if E ≤ 1023 then 127 else E - 896) + q
  ecOut (Th * 2 ^ q / 2 ^ 10) (c - J) (J - c)

theorem ecuN_eq (D : Mathri.Exp2.A64Data) (I : ℕ) (cells : List XACell) (w : ℕ) :
    ecuN D I cells w = ecOutN (ecT D I cells w / 2 ^ 128) (ecY I w / 2 ^ 128) (ecE w) := rfl

private theorem ow_ltu' {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (ow a).toNat < (ow b).toNat then (1 : BitVec 64) else 0) = ow (if a < b then 1 else 0) :=
  ow_ltu ha hb

private theorem ite01_lt {p : Prop} [Decidable p] : (if p then 1 else 0 : ℕ) < 2 ^ 64 := by
  split_ifs <;> norm_num

theorem gEcOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {lo hi J E : ℕ} {H L JV EV : ℕ}
    (hH : H < 2 ^ 64) (hL : L < 2 ^ 64) (hJ1 : 976 ≤ JV) (hJ2 : JV ≤ 2047) (hE1 : 1021 ≤ EV)
    (hE2 : EV ≤ 1027) :
    Spec ρ₀ (gEcOut c lo hi J E)
      (fun vs => Cst vs c ∧ Has vs lo (ow L) ∧ Has vs hi (ow H) ∧ Has vs J (ow JV) ∧ Has vs E (ow EV))
      (fun o vs => Has vs o (ow (ecOutN (H * 2 ^ 64 + L) JV EV))) := by
  have hTh : (H * 2 ^ 64 + L) / 2 ^ 64 = H := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hL, Nat.zero_add]
  set q := ecq (H * 2 ^ 64 + L) with hqd
  have hq : q = (if H < 2 ^ 63 then 1 else 0) + (if H < 2 ^ 62 then 1 else 0) := by
    rw [hqd, ecq, hTh]
  have hq2 : q ≤ 2 := by rw [hq]; split_ifs <;> norm_num
  set S := (if EV ≤ 1023 then 127 else EV - 896) with hSd
  have hS : S = (if EV - 896 < 127 then 127 else EV - 896) := by rw [hSd]; split_ifs <;> omega
  have hS2 : S ≤ 131 := by rw [hSd]; split_ifs <;> omega
  set cc := 899 + S + q with hcc
  set k := 10 - q with hk
  set G := (H * 2 ^ 64 + L) * 2 ^ q / 2 ^ 10 with hG
  have hGk : G = (H * 2 ^ 64 + L) / 2 ^ k := by
    rw [hG, show (2 : ℕ) ^ 10 = 2 ^ q * 2 ^ k by rw [← pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
  obtain ⟨g1, g2⟩ := shr128 H L k hL (by omega)
  rw [← hGk] at g1 g2
  set Ghi := H / 2 ^ k with hGhi
  set Glo := (L / 2 ^ k + H * 2 ^ (64 - k)) % 2 ^ 64 with hGlo
  have hGhi64 : Ghi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hH
  have hGlo64 : Glo < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  set a := cc - JV with ha
  set eb := JV - cc with heb
  have ha56 : a ≤ 56 := by omega
  have hpa : 2 ^ a < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpa1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  set low := Ghi % 2 ^ a with hlow
  have hlowa : low ≤ 2 ^ a - 1 := by have := Nat.mod_lt Ghi (show 0 < 2 ^ a by positivity); omega
  unfold gEcOut
  refine Spec.start fun vs0 ⟨hc, hlo, hhi, hJ, hE⟩ => ?_
  refine Spec.emit_step (w := ow (2 ^ 63)) (fun _ _ => rfl) fun c63 vs1 e1 hc63 => ?_
  refine Spec.emit_step (w := ow (2 ^ 62)) (fun _ _ => rfl) fun c62 vs2 e2 hc62 => ?_
  refine Spec.emit_step (w := ow (if H < 2 ^ 63 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hhi.mono (by ext_tac)) (hc63.mono (by ext_tac)), ow_ltu' hH (by norm_num)])
    fun b1 vs3 e3 hb1 => ?_
  refine Spec.emit_step (w := ow (if H < 2 ^ 62 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hhi.mono (by ext_tac)) (hc62.mono (by ext_tac)), ow_ltu' hH (by norm_num)])
    fun b2 vs4 e4 hb2 => ?_
  refine Spec.emit_step (w := ow q)
    (fun vs hv => by rw [sem_add (hb1.mono (by ext_tac)) (hb2.mono (by ext_tac)), ow_add, hq])
    fun qw vs5 e5 hqw => ?_
  refine Spec.emit_step (w := ow 10) (fun _ _ => rfl) fun k10 vs6 e6 hk10 => ?_
  refine Spec.emit_step (w := ow k)
    (fun vs hv => by rw [sem_sub (hk10.mono (by ext_tac)) (hqw.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun kw vs7 e7 hkw => ?_
  refine Spec.emit_step (w := ow 64) (fun _ _ => rfl) fun k64 vs8 e8 hk64 => ?_
  refine Spec.emit_step (w := ow (64 - k))
    (fun vs hv => by rw [sem_sub (hk64.mono (by ext_tac)) (hkw.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun kw' vs9 e9 hkw' => ?_
  refine Spec.emit_step (w := ow (L / 2 ^ k))
    (fun vs hv => by
      rw [sem_shrv (hlo.mono (by ext_tac)) (hkw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr hL])
    fun l1 vs10 e10 hl1 => ?_
  refine Spec.emit_step (w := ow (H * 2 ^ (64 - k)))
    (fun vs hv => by
      rw [sem_shlv (hhi.mono (by ext_tac)) (hkw'.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shl])
    fun l2 vs11 e11 hl2 => ?_
  refine Spec.emit_step (w := ow Glo)
    (fun vs hv => by
      rw [sem_add (hl1.mono (by ext_tac)) (hl2.mono (by ext_tac)), ow_add, hGlo]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]))
    fun glo vs12 e12 hglo => ?_
  refine Spec.emit_step (w := ow Ghi)
    (fun vs hv => by
      rw [sem_shrv (hhi.mono (by ext_tac)) (hkw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr hH])
    fun ghi vs13 e13 hghi => ?_
  refine Spec.emit_step (w := ow 896) (fun _ _ => rfl) fun k896 vs14 e14 hk896 => ?_
  refine Spec.emit_step (w := ow (EV - 896))
    (fun vs hv => by
      rw [sem_sub (hE.mono (by ext_tac)) (hk896.mono (by ext_tac)), ow_sub (by omega) (by omega)])
    fun d vs15 e15 hd => ?_
  refine Spec.emit_step (w := ow 127) (fun _ _ => rfl) fun k127 vs16 e16 hk127 => ?_
  refine Spec.emit_step (w := ow (if EV - 896 < 127 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hd.mono (by ext_tac)) (hk127.mono (by ext_tac)), ow_ltu' (by omega) (by norm_num)])
    fun lt vs17 e17 hlt => ?_
  refine Spec.emit_step (w := ow S)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hk127.mono (by ext_tac)) (hd.mono (by ext_tac)),
        ow_sel ite01_lt, hS]
      split_ifs <;> simp_all)
    fun Sw vs18 e18 hSw => ?_
  refine Spec.emit_step (w := ow 899) (fun _ _ => rfl) fun k899 vs19 e19 hk899 => ?_
  refine Spec.emit_step (w := ow (899 + S))
    (fun vs hv => by rw [sem_add (hk899.mono (by ext_tac)) (hSw.mono (by ext_tac)), ow_add])
    fun c1 vs20 e20 hc1 => ?_
  refine Spec.emit_step (w := ow cc)
    (fun vs hv => by rw [sem_add (hc1.mono (by ext_tac)) (hqw.mono (by ext_tac)), ow_add])
    fun ccw vs21 e21 hccw => ?_
  refine Spec.emit_step (w := ow (if JV < cc then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hJ.mono (by ext_tac)) (hccw.mono (by ext_tac)), ow_ltu' (by omega) (by omega)])
    fun lt2 vs22 e22 hlt2 => ?_
  refine Spec.emit_step (w := ow cc - ow JV)
    (fun vs hv => by rw [sem_sub (hccw.mono (by ext_tac)) (hJ.mono (by ext_tac))])
    fun a0 vs23 e23 ha0 => ?_
  refine Spec.emit_step (w := ow a)
    (fun vs hv => by
      rw [sem_sel (hlt2.mono (by ext_tac)) (ha0.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)),
        ow_sel ite01_lt]
      by_cases h : JV < cc
      · rw [ite_t (by simp [h]), ow_sub h.le (by omega)]
      · rw [ite_f (by simp [h]), show a = 0 by omega]; rfl)
    fun aw vs24 e24 haw => ?_
  refine Spec.emit_step (w := ow JV - ow cc)
    (fun vs hv => by rw [sem_sub (hJ.mono (by ext_tac)) (hccw.mono (by ext_tac))])
    fun e0 vs25 e25 he0 => ?_
  refine Spec.emit_step (w := ow eb)
    (fun vs hv => by
      rw [sem_sel (hlt2.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (he0.mono (by ext_tac)),
        ow_sel ite01_lt]
      by_cases h : JV < cc
      · rw [ite_t (by simp [h]), show eb = 0 by omega]; rfl
      · rw [ite_f (by simp [h]), ow_sub (by omega) (by omega)])
    fun ebw vs26 e26 hebw => ?_
  refine Spec.emit_step (w := ow (2 ^ a))
    (fun vs hv => by
      rw [sem_shlv (hc.2.1.mono (by ext_tac)) (haw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64) = ow 1 from rfl, ow_shl, Nat.one_mul])
    fun p vs27 e27 hp => ?_
  refine Spec.emit_step (w := ow (2 ^ a - 1))
    (fun vs hv => by
      rw [sem_sub (hp.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), show (1 : BitVec 64) = ow 1 from rfl,
        ow_sub hpa1 hpa])
    fun ma vs28 e28 hma => ?_
  refine Spec.emit_step (w := ow low)
    (fun vs hv => by
      rw [sem_and (hghi.mono (by ext_tac)) (hma.mono (by ext_tac)), ow_and hGhi64 (by omega)])
    fun loww vs29 e29 hloww => ?_
  have hlow64 : low < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if 0 < Glo then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.2.2.mono (by ext_tac)) (hglo.mono (by ext_tac)), ]
      exact ow_ltu' (a := 0) (by norm_num) hGlo64)
    fun nz1 vs30 e30 hnz1 => ?_
  refine Spec.emit_step (w := ow (if 0 < low then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.2.2.mono (by ext_tac)) (hloww.mono (by ext_tac)), ]
      exact ow_ltu' (a := 0) (by norm_num) hlow64)
    fun nz2 vs31 e31 hnz2 => ?_
  refine Spec.emit_step (w := ow ((if 0 < Glo then 1 else 0) + (if 0 < low then 1 else 0)))
    (fun vs hv => by rw [sem_add (hnz1.mono (by ext_tac)) (hnz2.mono (by ext_tac)), ow_add])
    fun d1 vs32 e32 hd1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 64 - 1)) (fun _ _ => rfl) fun all vs33 e33 hall => ?_
  refine Spec.emit_step (w := ow (if Glo < 2 ^ 64 - 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hglo.mono (by ext_tac)) (hall.mono (by ext_tac)), ow_ltu' hGlo64 (by norm_num)])
    fun ne1 vs34 e34 hne1 => ?_
  refine Spec.emit_step (w := ow (if low < 2 ^ a - 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hloww.mono (by ext_tac)) (hma.mono (by ext_tac)), ow_ltu' hlow64 (by omega)])
    fun ne2 vs35 e35 hne2 => ?_
  refine Spec.emit_step (w := ow ((if Glo < 2 ^ 64 - 1 then 1 else 0) + (if low < 2 ^ a - 1 then 1 else 0)))
    (fun vs hv => by rw [sem_add (hne1.mono (by ext_tac)) (hne2.mono (by ext_tac)), ow_add])
    fun d2 vs36 e36 hd2 => ?_
  have hcond : ecCond G a ↔ ((0 < Glo ∨ 0 < low) ∧ (Glo < 2 ^ 64 - 1 ∨ low < 2 ^ a - 1)) := by
    unfold ecCond; rw [g1, g2]; omega
  set okv : ℕ := if 0 < (if 0 < Glo then 1 else 0) + (if 0 < low then 1 else 0) then
    (if Glo < 2 ^ 64 - 1 then 1 else 0) + (if low < 2 ^ a - 1 then 1 else 0) else 0 with hokv
  have hok2 : okv < 2 ^ 64 := by rw [hokv]; split_ifs <;> norm_num
  have hokc : 0 < okv ↔ ecCond G a := by rw [hcond, hokv]; split_ifs <;> omega
  refine Spec.emit_step (w := ow okv)
    (fun vs hv => by
      rw [sem_sel (hd1.mono (by ext_tac)) (hd2.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), hokv]
      split_ifs <;> rfl)
    fun ok vs37 e37 hok => ?_
  refine Spec.emit_step (w := ow (Ghi / 2 ^ a))
    (fun vs hv => by
      rw [sem_shrv (hghi.mono (by ext_tac)) (haw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr hGhi64])
    fun n0 vs38 e38 hn0 => ?_
  refine Spec.emit_step (w := ow (eb * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (hebw.mono (by ext_tac)), ow_shl]) fun n1 vs39 e39 hn1 => ?_
  refine Spec.emit_step (w := ow (Ghi / 2 ^ a + eb * 2 ^ 53))
    (fun vs hv => by rw [sem_add (hn0.mono (by ext_tac)) (hn1.mono (by ext_tac)), ow_add])
    fun n vs40 e40 hn => ?_
  refine (Spec.emit (ρ₀ := ρ₀) (F := fun _ => True) (fun _ _ _ => trivial)).conseq
    (fun vs hv => ⟨?_, trivial⟩) (fun o vs h => h.1)
  rw [sem_sel (hok.mono (by ext_tac)) (hn.mono (by ext_tac)) (hall.mono (by ext_tac)),
    ow_sel hok2, ecOutN, ecOut_eq]
  simp only [← hqd, ← hSd, ← hcc, ← hG, ← ha, ← heb, g1]
  by_cases h : ecCond G a
  · rw [ite_t (hokc.2 h), ite_t h]
  · rw [ite_f (fun h' => h (hokc.1 h')), ite_f h]

end Mathri.Erfc
