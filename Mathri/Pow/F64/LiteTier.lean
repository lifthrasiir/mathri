/-
The polynomials of the kernels in plain binary64 (`Mathri.Pow.F64.LiteKer`) and their errors, roundings included:
`p12` (degrees 6 and 3) and `p25` (degrees 4 and 2); `p12n` and `p25n` are the same without FMA.
-/
module

public import Mathri.Pow.F64.LiteKer
import Mathri.Pow.F64.LitePoly
public import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def p12 : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r2 (d64 0xbfcec722e9e810e8)
    (ExecFloat.Binary.fma r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9)))
    (ExecFloat.Binary.fma r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe))
  P r := ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 0x3fac6b0917b1ec95) (d64 0x3fcebfbe43f48104))
    (d64 0x3fe62e42fefa39a0)
  QIR r r2 := .fma64 r2 (.fma64 r2 (.f64 0xbfcec722e9e810e8)
    (.fma64 r (.f64 0x3fd27776a586fa04) (.f64 0xbfd71547652796d9)))
    (.fma64 r (.f64 0x3fdec709dc3837ba) (.f64 0xbfe71547652b82fe))
  PIR r := .fma64 r (.fma64 r (.f64 0x3fac6b0917b1ec95) (.f64 0x3fcebfbe43f48104)) (.f64 0x3fe62e42fefa39a0)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def p25 : Poly where
  Q r r2 := ExecFloat.Binary.fma r2 (d64 0xbfd715539d922800)
    (ExecFloat.Binary.fma r (d64 0x3fdec712772f03d0) (d64 0xbfe71547652a8261))
  P r := ExecFloat.Binary.fma r (d64 0x3fcebfbe5221433d) (d64 0x3fe62e43585e2fae)
  QIR r r2 := .fma64 r2 (.f64 0xbfd715539d922800)
    (.fma64 r (.f64 0x3fdec712772f03d0) (.f64 0xbfe71547652a8261))
  PIR r := .fma64 r (.f64 0x3fcebfbe5221433d) (.f64 0x3fe62e43585e2fae)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def p12n : Poly where
  Q r r2 := r2 * (r2 * d64 0xbfcec722e9e810e8 + (r * d64 0x3fd27776a586fa04 + d64 0xbfd71547652796d9)) +
    (r * d64 0x3fdec709dc3837ba + d64 0xbfe71547652b82fe)
  P r := r * (r * d64 0x3fac6b0917b1ec95 + d64 0x3fcebfbe43f48104) + d64 0x3fe62e42fefa39a0
  QIR r r2 := .add64 (.mul64 r2 (.add64 (.mul64 r2 (.f64 0xbfcec722e9e810e8))
    (.add64 (.mul64 r (.f64 0x3fd27776a586fa04)) (.f64 0xbfd71547652796d9))))
    (.add64 (.mul64 r (.f64 0x3fdec709dc3837ba)) (.f64 0xbfe71547652b82fe))
  PIR r := .add64 (.mul64 r (.add64 (.mul64 r (.f64 0x3fac6b0917b1ec95)) (.f64 0x3fcebfbe43f48104)))
    (.f64 0x3fe62e42fefa39a0)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

def p25n : Poly where
  Q r r2 := r2 * d64 0xbfd715539d922800 + (r * d64 0x3fdec712772f03d0 + d64 0xbfe71547652a8261)
  P r := r * d64 0x3fcebfbe5221433d + d64 0x3fe62e43585e2fae
  QIR r r2 := .add64 (.mul64 r2 (.f64 0xbfd715539d922800))
    (.add64 (.mul64 r (.f64 0x3fdec712772f03d0)) (.f64 0xbfe71547652a8261))
  PIR r := .add64 (.mul64 r (.f64 0x3fcebfbe5221433d)) (.f64 0x3fe62e43585e2fae)
  evQ _ _ _ _ := rfl
  evP _ _ _ := rfl

private def q12 : List SL.Op := sl% [r] {
  r2 := r * r;
  a := fma(r, 0x3fd27776a586fa04, 0xbfd71547652796d9);
  b := fma(r2, 0xbfcec722e9e810e8, a);
  c := fma(r, 0x3fdec709dc3837ba, 0xbfe71547652b82fe);
  q := fma(r2, b, c);
}
private def q25 : List SL.Op := sl% [r] {
  r2 := r * r;
  c := fma(r, 0x3fdec712772f03d0, 0xbfe71547652a8261);
  q := fma(r2, 0xbfd715539d922800, c);
}
private def e12 : List SL.Op := sl% [r] {
  a := fma(r, 0x3fac6b0917b1ec95, 0x3fcebfbe43f48104);
  b := fma(r, a, 0x3fe62e42fefa39a0);
  q := r * b;
}
private def e25 : List SL.Op := sl% [r] {
  b := fma(r, 0x3fcebfbe5221433d, 0x3fe62e43585e2fae);
  q := r * b;
}

private def q12n : List SL.Op := sl% [r] {
  r2 := r * r;
  m1 := r * 0x3fd27776a586fa04;
  a := m1 + 0xbfd71547652796d9;
  m2 := r2 * 0xbfcec722e9e810e8;
  b := m2 + a;
  m3 := r * 0x3fdec709dc3837ba;
  c := m3 + 0xbfe71547652b82fe;
  m4 := r2 * b;
  q := m4 + c;
}
private def q25n : List SL.Op := sl% [r] {
  r2 := r * r;
  m1 := r * 0x3fdec712772f03d0;
  c := m1 + 0xbfe71547652a8261;
  m2 := r2 * 0xbfd715539d922800;
  q := m2 + c;
}
private def e12n : List SL.Op := sl% [r] {
  m1 := r * 0x3fac6b0917b1ec95;
  a := m1 + 0x3fcebfbe43f48104;
  m2 := r * a;
  b := m2 + 0x3fe62e42fefa39a0;
  q := r * b;
}
private def e25n : List SL.Op := sl% [r] {
  m := r * 0x3fcebfbe5221433d;
  b := m + 0x3fe62e43585e2fae;
  q := r * b;
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

private theorem iq12 (xs : List Binary64) (r : ℝ) : (SL.irun q12 xs [r]).getD 0 0 = lQ12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q12 xs [r]
  rw [h]
  simp only [q12, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd27776a586fa04 (1299475261931137 / 4503599627370496) (by decide +kernel),
    cw 0xbfd71547652796d9 (-6497320848299737 / 18014398509481984) (by decide +kernel),
    cw 0xbfcec722e9e810e8 (-1082900258554397 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3837ba (4331547232312285 / 9007199254740992) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel)]
  unfold lQ12; push_cast; ring

private theorem iq25 (xs : List Binary64) (r : ℝ) : (SL.irun q25 xs [r]).getD 0 0 = lQ25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q25 xs [r]
  rw [h]
  simp only [q25, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fdec712772f03d0 (541445714014269 / 1125899906842624) (by decide +kernel),
    cw 0xbfe71547652a8261 (-6497320848491105 / 9007199254740992) (by decide +kernel),
    cw 0xbfd715539d922800 (-3172545573445 / 8796093022208) (by decide +kernel)]
  unfold lQ25; push_cast; ring

private theorem ie12 (xs : List Binary64) (r : ℝ) : (SL.irun e12 xs [r]).getD 0 0 = r * lP12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e12 xs [r]
  rw [h]
  simp only [e12, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fac6b0917b1ec95 (7998986144312469 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbe43f48104 (2163768301527105 / 9007199254740992) (by decide +kernel),
    cw 0x3fe62e42fefa39a0 (195103586505165 / 281474976710656) (by decide +kernel)]
  unfold lP12; push_cast; ring

private theorem ie25 (xs : List Binary64) (r : ℝ) : (SL.irun e25 xs [r]).getD 0 0 = r * lP25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e25 xs [r]
  rw [h]
  simp only [e25, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fcebfbe5221433d (8655073443922749 / 36028797018963968) (by decide +kernel),
    cw 0x3fe62e43585e2fae (3121658133944279 / 4503599627370496) (by decide +kernel)]
  unfold lP25; push_cast; ring

private theorem iq12n (xs : List Binary64) (r : ℝ) : (SL.irun q12n xs [r]).getD 0 0 = lQ12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q12n xs [r]
  rw [h]
  simp only [q12n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fd27776a586fa04 (1299475261931137 / 4503599627370496) (by decide +kernel),
    cw 0xbfd71547652796d9 (-6497320848299737 / 18014398509481984) (by decide +kernel),
    cw 0xbfcec722e9e810e8 (-1082900258554397 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3837ba (4331547232312285 / 9007199254740992) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel)]
  unfold lQ12; push_cast; ring

private theorem iq25n (xs : List Binary64) (r : ℝ) : (SL.irun q25n xs [r]).getD 0 0 = lQ25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq q25n xs [r]
  rw [h]
  simp only [q25n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fdec712772f03d0 (541445714014269 / 1125899906842624) (by decide +kernel),
    cw 0xbfe71547652a8261 (-6497320848491105 / 9007199254740992) (by decide +kernel),
    cw 0xbfd715539d922800 (-3172545573445 / 8796093022208) (by decide +kernel)]
  unfold lQ25; push_cast; ring

private theorem ie12n (xs : List Binary64) (r : ℝ) : (SL.irun e12n xs [r]).getD 0 0 = r * lP12 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e12n xs [r]
  rw [h]
  simp only [e12n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fac6b0917b1ec95 (7998986144312469 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbe43f48104 (2163768301527105 / 9007199254740992) (by decide +kernel),
    cw 0x3fe62e42fefa39a0 (195103586505165 / 281474976710656) (by decide +kernel)]
  unfold lP12; push_cast; ring

private theorem ie25n (xs : List Binary64) (r : ℝ) : (SL.irun e25n xs [r]).getD 0 0 = r * lP25 r := by
  obtain ⟨ps, h⟩ := SL.irun_eq e25n xs [r]
  rw [h]
  simp only [e25n, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3fcebfbe5221433d (8655073443922749 / 36028797018963968) (by decide +kernel),
    cw 0x3fe62e43585e2fae (3121658133944279 / 4503599627370496) (by decide +kernel)]
  unfold lP25; push_cast; ring

private def aL : SL.AV := ⟨3 * 2 ^ 246, 0, 0, 0, 1074⟩
private def aE : SL.AV := ⟨2 ^ 256 / 511 + 1, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem kq12 : SL.chk cfg q12 [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem kq25 : SL.chk cfg q25 [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem ke12 : SL.chk cfg e12 [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel
private theorem ke25 : SL.chk cfg e25 [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel

private theorem kq12n : SL.chk cfg q12n [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem kq25n : SL.chk cfg q25n [aL] 0 0 (74 * 2 ^ 256 / 100) 0 (2 ^ 204) = true := by decide +kernel
private theorem ke12n : SL.chk cfg e12n [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel
private theorem ke25n : SL.chk cfg e25n [aE] 0 0 (13599 * 2 ^ 256 / 10000000) 0 (2 ^ 195) = true := by
  decide +kernel

private theorem ok1 : cfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg; push_cast; norm_num,
  .inr (by unfold cfg; norm_num)⟩

private theorem use {os : List SL.Op} {a : SL.AV} {r : Binary64} {m e M : ℕ} {I : ℝ} (fr : Fin64 r)
    (ha : a = ⟨M, 0, 0, 0, 1074⟩) (hr : |val r| ≤ M / 2 ^ 256) (hi : (SL.irun os [r] [val r]).getD 0 0 = I)
    (hk : SL.chk cfg os [a] 0 0 m 0 e = true) : Fin64 ((SL.run os [r]).getD 0 (SL.word 0)) ∧
      |I| ≤ m / 2 ^ 256 ∧ |val ((SL.run os [r]).getD 0 (SL.word 0)) - I| ≤ e / 2 ^ 256 := by
  have G : SL.Goods 1 [a] [r] [val r] := by
    subst ha
    exact ⟨SL.good_exact fr (by rw [pow_zero, mul_one]; exact hr) (by simp) zero_le_one (by norm_num), trivial⟩
  obtain ⟨f, a1, -, a2⟩ := SL.chk_spec ok1 G hk
  rw [hi] at a1 a2
  exact ⟨f, by simpa using a1, by simpa using a2⟩

private theorem okQ {q I κ r L c : ℝ} (hr : |r| ≤ 3 / 1024) (hI : |I| ≤ 74 / 100) (hq : |q - I| ≤ 1 / 2 ^ 52)
    (hκ : |r * c + r ^ 2 * I - L| ≤ κ * |r|) :
    |q| ≤ 3 / 4 ∧ |r * c + r ^ 2 * q - L| ≤ (κ + 3 / 1024 / 2 ^ 52) * |r| := by
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hI], ?_⟩
  have h2 : |r ^ 2| ≤ 3 / 1024 * |r| := by
    rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have a := pm h2 hq
  have b := abs_add_le (r * c + r ^ 2 * I - L) (r ^ 2 * (q - I))
  rw [show r * c + r ^ 2 * I - L + r ^ 2 * (q - I) = r * c + r ^ 2 * q - L by ring] at b
  linarith only [a, b, hκ]

theorem p12_ok : p12.OK (1 / 2 ^ 55 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 45 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ12 (val r)) fr rfl (hr.trans (by norm_num)) (iq12 _ _) kq12
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ12_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP12 (val r)) fr rfl (hr.trans (by norm_num)) (ie12 _ _) ke12
    have h := lP12_spec (hr.trans (by norm_num))
    have a' : |val r * lP12 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p12.P r) - val r * lP12 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p12.P r)) (val r * lP12 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

theorem p25_ok : p25.OK (37 / 10 ^ 13 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 33 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ25 (val r)) fr rfl (hr.trans (by norm_num)) (iq25 _ _) kq25
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ25_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP25 (val r)) fr rfl (hr.trans (by norm_num)) (ie25 _ _) ke25
    have h := lP25_spec (hr.trans (by norm_num))
    have a' : |val r * lP25 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p25.P r) - val r * lP25 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p25.P r)) (val r * lP25 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

theorem p12n_ok : p12n.OK (1 / 2 ^ 55 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 45 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ12 (val r)) fr rfl (hr.trans (by norm_num)) (iq12n _ _) kq12n
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ12_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP12 (val r)) fr rfl (hr.trans (by norm_num)) (ie12n _ _) ke12n
    have h := lP12_spec (hr.trans (by norm_num))
    have a' : |val r * lP12 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p12n.P r) - val r * lP12 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p12n.P r)) (val r * lP12 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

theorem p25n_ok : p25n.OK (37 / 10 ^ 13 + 3 / 1024 / 2 ^ 52) (1 / 2 ^ 33 + 1 / 2 ^ 61) where
  q r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := lQ25 (val r)) fr rfl (hr.trans (by norm_num)) (iq25n _ _) kq25n
    exact ⟨f, okQ hr (a.trans (by norm_num)) (b.trans (by norm_num)) (lQ25_spec hr)⟩
  p r fr hr := by
    obtain ⟨f, a, b⟩ := use (I := val r * lP25 (val r)) fr rfl (hr.trans (by norm_num)) (ie25n _ _) ke25n
    have h := lP25_spec (hr.trans (by norm_num))
    have a' : |val r * lP25 (val r)| ≤ 13599 / 10000000 := a.trans (by norm_num)
    have b' : |val (r * p25n.P r) - val r * lP25 (val r)| ≤ 1 / 2 ^ 61 := b.trans (by norm_num)
    have c := abs_sub_le (val (r * p25n.P r)) (val r * lP25 (val r)) ((2 : ℝ) ^ val r - 1)
    exact ⟨f, by have := abs_le_of_sub b'; linarith only [this, a'], by linarith only [b', c, h]⟩

end Mathri.Pow.F64.Lite
