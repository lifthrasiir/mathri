/-
The polynomials of the row kernels as programs, by Estrin's scheme in `s = h²`: degree 1, 3 and 4
(`rp1IR`, `rp3IR`, `rp4IR`), each with FMA or without and within about
`2·2^-53` of the exact polynomial (`rp1_err`, …), and
the kernel `kerPIR` around one.
-/
module

public import Mathri.Atan2.Row.Poly

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel `Mathri.Atan2.Row.kerP` around a polynomial of `s`, in a context `[g, C, t, c, b, a, …]`. -/
def kerPIR (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (fm : Bool := true) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [h, g, C, t, c, b, a], [s, h, g, C, t, c, b, a]
  .let_ "h" (.note (.rem "h = (a - c*b)/(a*c + b): arctan(a/b) = arctan c + arctan h.") (quotIR fm))
  (.let_ "s" (.note (.rem "Result: (C + g*t) + g*h*p(h^2).") (.mul64 (v# 0) (v# 0)))
  (maIR fm (.mul64 (v# 2) (v# 1)) pe (maIR fm (v# 2) (v# 4) (v# 3))))

/-- `pe` computes `pf`. -/
def PolyFnOK (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (pf : Binary64 → Binary64) : Prop :=
  ∀ {Γ : List Ty} (s : Binary64) (ρ : Env Γ), pe.eval (.cons s ρ) = pf s

theorem kerPIR_eval {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (h : PolyFnOK pe pf) (fm : Bool) {Γ : List Ty} (a b c t C g : Binary64) (ρ : Env Γ) :
    (kerPIR pe fm).eval (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kerP (quotF a b c fm) (pf (quotF a b c fm * quotF a b c fm)) t C g fm := by
  have e := h (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
    (quotF a b c fm * quotF a b c fm) (.cons (quotF a b c fm) (.cons g (.cons C (.cons t (.cons c
      (.cons b (.cons a ρ)))))))
  rw [← e]
  cases fm <;> rfl

private theorem self_err (v : ℝ) : |v - v| ≤ 0 := by rw [sub_self, abs_zero]

/-! ## Degree 1 -/

def rp1 (k0 k1 : Nat) (s : Binary64) (fm : Bool := true) : Binary64 := ma fm s (f64w k1) (f64w k0)

def rp1IR (k0 k1 : Nat) (fm : Bool := true) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  maIR fm (v# 0) (.f64 k1) (.f64 k0)

theorem rp1_ok (k0 k1 : Nat) (fm : Bool := true) :
    PolyFnOK (rp1IR k0 k1 fm) (fun s => rp1 k0 k1 s fm) := fun _ _ => by cases fm <;> rfl

theorem rp1_err {fm : Bool} {k0 k1 P : Nat} {a0 a1 : ℤ} (d0 : decodes k0 (a0 / 2 ^ P) = true)
    (d1 : decodes k1 (a1 / 2 ^ P) = true) {K0 : ℝ} (b0 : |(a0 : ℝ) / 2 ^ P| ≤ K0) (hK : K0 ≤ 1.001)
    (b1 : |(a1 : ℝ) / 2 ^ P| ≤ 0.34) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (rp1 k0 k1 (h * h) fm) ∧ |val (rp1 k0 k1 (h * h) fm)| ≤ 2 ∧
      |val (rp1 k0 k1 (h * h) fm) - evS [a0, a1] (val h * val h) / 2 ^ P| ≤ (K0 + 0.002) / 2 ^ 53 := by
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  push_cast at v0 v1
  obtain ⟨fs, bs, es⟩ := sq_step fh hh
  have h0 : 0 ≤ K0 := (abs_nonneg _).trans b0
  obtain ⟨f, m, e⟩ := ma_step fm (M := 2) (e := (K0 + 0.002) / 2 ^ 53) fs f1 f0 bs es (Pm := 0.34)
    (by rw [v1]; exact b1) (self_err _) (Qm := K0)
    (by rw [v0]; exact b0) (self_err _)
    (by linarith only [hK, show (3 : ℝ) ≤ 2 ^ 60 by norm_num])
    (by have : (1 : ℝ) / 2 ^ 200 ≤ 0.00001 / 2 ^ 53 := by norm_num
        linarith only [this, h0])
    (by have : (1 : ℝ) / 2 ^ 200 ≤ 0.00001 / 2 ^ 53 := by norm_num
        have h2 : (3 : ℝ) / 2 ^ 53 ≤ 0.1 := by norm_num
        linarith only [this, h2, h0, hK])
  refine ⟨f, m, ?_⟩
  have e2 : evS [a0, a1] (val h * val h) / 2 ^ P =
      val h * val h * val (f64w k1) + val (f64w k0) := by
    show _ = val h * val h * val (ExecFloat.Binary.ofNatBits k1 : Binary64) +
      val (ExecFloat.Binary.ofNatBits k0 : Binary64)
    rw [v0, v1]; simp only [evS]; ring
  rw [e2]; exact e

/-! ## Degree 3 -/

def rp3 (k0 k1 k2 k3 : Nat) (s : Binary64) (fm : Bool := true) : Binary64 :=
  ma fm (s * s) (ma fm s (f64w k3) (f64w k2)) (ma fm s (f64w k1) (f64w k0))

def rp3IR (k0 k1 k2 k3 : Nat) (fm : Bool := true) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  maIR fm (.mul64 (v# 0) (v# 0)) (maIR fm (v# 0) (.f64 k3) (.f64 k2)) (maIR fm (v# 0) (.f64 k1) (.f64 k0))

theorem rp3_ok (k0 k1 k2 k3 : Nat) (fm : Bool := true) :
    PolyFnOK (rp3IR k0 k1 k2 k3 fm) (fun s => rp3 k0 k1 k2 k3 s fm) := fun _ _ => by cases fm <;> rfl

private theorem small : (1 : ℝ) / 2 ^ 200 ≤ 0.00001 / 2 ^ 53 ∧ (3 : ℝ) / 2 ^ 53 ≤ 0.00001 := by
  constructor <;> norm_num

theorem rp3_err {fm : Bool} {k0 k1 k2 k3 P : Nat} {a0 a1 a2 a3 : ℤ} (d0 : decodes k0 (a0 / 2 ^ P) = true)
    (d1 : decodes k1 (a1 / 2 ^ P) = true) (d2 : decodes k2 (a2 / 2 ^ P) = true)
    (d3 : decodes k3 (a3 / 2 ^ P) = true) {K0 : ℝ} (b0 : |(a0 : ℝ) / 2 ^ P| ≤ K0) (hK : K0 ≤ 1.001)
    (b1 : |(a1 : ℝ) / 2 ^ P| ≤ 0.34) (b2 : |(a2 : ℝ) / 2 ^ P| ≤ 0.21)
    (b3 : |(a3 : ℝ) / 2 ^ P| ≤ 0.15) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (rp3 k0 k1 k2 k3 (h * h) fm) ∧ |val (rp3 k0 k1 k2 k3 (h * h) fm)| ≤ 2 ∧
      |val (rp3 k0 k1 k2 k3 (h * h) fm) - evS [a0, a1, a2, a3] (val h * val h) / 2 ^ P| ≤
        (2 * K0 + 0.005) / 2 ^ 53 := by
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  push_cast at v0 v1 v2 v3
  obtain ⟨fs, bs, es⟩ := sq_step fh hh
  obtain ⟨fz, bz, ez⟩ := sq2_step fs bs es
  have h0 : 0 ≤ K0 := (abs_nonneg _).trans b0
  obtain ⟨t1, t2⟩ := small
  have big : (3 : ℝ) ≤ 2 ^ 60 := by norm_num
  obtain ⟨fn, mn, en⟩ := ma_step fm (M := K0 + 0.0006) (e := (K0 + 0.002) / 2 ^ 53) fs f1 f0 bs es
    (Pm := 0.34) (by rw [v1]; exact b1) (self_err _) (Qm := K0)
    (by rw [v0]; exact b0) (self_err _)
    (by linarith only [hK, big]) (by linarith only [t1, h0]) (by linarith only [t1, t2, h0, hK])
  obtain ⟨f32, mm, em⟩ := ma_step fm (M := 0.22) (e := 0.3 / 2 ^ 53) fs f3 f2 bs es
    (Pm := 0.15) (by rw [v3]; exact b3) (self_err _) (Qm := 0.21)
    (by rw [v2]; exact b2) (self_err _)
    (by linarith only [big]) (by linarith only [t1]) (by linarith only [t1, t2])
  obtain ⟨f, m, e⟩ := ma_step fm (M := 2) (e := (2 * K0 + 0.005) / 2 ^ 53) fz f32 fn bz ez mm em mn en
    (by linarith only [hK, big]) (by linarith only [t1, t2, h0]) (by linarith only [t1, t2, h0, hK])
  refine ⟨f, m, ?_⟩
  have e2 : evS [a0, a1, a2, a3] (val h * val h) / 2 ^ P =
      val h * val h * (val h * val h) * (val h * val h * val (f64w k3) + val (f64w k2)) +
        (val h * val h * val (f64w k1) + val (f64w k0)) := by
    show _ = val h * val h * (val h * val h) *
      (val h * val h * val (ExecFloat.Binary.ofNatBits k3 : Binary64) +
        val (ExecFloat.Binary.ofNatBits k2 : Binary64)) +
      (val h * val h * val (ExecFloat.Binary.ofNatBits k1 : Binary64) +
        val (ExecFloat.Binary.ofNatBits k0 : Binary64))
    rw [v0, v1, v2, v3]; simp only [evS]; ring
  rw [e2]; exact e

/-! ## Degree 4 -/

def rp4 (k0 k1 k2 k3 k4 : Nat) (s : Binary64) (fm : Bool := true) : Binary64 :=
  ma fm (s * s) (ma fm (s * s) (f64w k4) (ma fm s (f64w k3) (f64w k2)))
    (ma fm s (f64w k1) (f64w k0))

def rp4IR (k0 k1 k2 k3 k4 : Nat) (fm : Bool := true) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "s2" (.mul64 (v# 0) (v# 0))
  (maIR fm (v# 0) (maIR fm (v# 0) (.f64 k4) (maIR fm (v# 1) (.f64 k3) (.f64 k2)))
    (maIR fm (v# 1) (.f64 k1) (.f64 k0)))

theorem rp4_ok (k0 k1 k2 k3 k4 : Nat) (fm : Bool := true) :
    PolyFnOK (rp4IR k0 k1 k2 k3 k4 fm) (fun s => rp4 k0 k1 k2 k3 k4 s fm) := fun _ _ => by
  cases fm <;> rfl

theorem rp4_err {fm : Bool} {k0 k1 k2 k3 k4 P : Nat} {a0 a1 a2 a3 a4 : ℤ} (d0 : decodes k0 (a0 / 2 ^ P) = true)
    (d1 : decodes k1 (a1 / 2 ^ P) = true) (d2 : decodes k2 (a2 / 2 ^ P) = true)
    (d3 : decodes k3 (a3 / 2 ^ P) = true) (d4 : decodes k4 (a4 / 2 ^ P) = true) {K0 : ℝ}
    (b0 : |(a0 : ℝ) / 2 ^ P| ≤ K0) (hK : K0 ≤ 1.001) (b1 : |(a1 : ℝ) / 2 ^ P| ≤ 0.34)
    (b2 : |(a2 : ℝ) / 2 ^ P| ≤ 0.21) (b3 : |(a3 : ℝ) / 2 ^ P| ≤ 0.15)
    (b4 : |(a4 : ℝ) / 2 ^ P| ≤ 0.12) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (rp4 k0 k1 k2 k3 k4 (h * h) fm) ∧ |val (rp4 k0 k1 k2 k3 k4 (h * h) fm)| ≤ 2 ∧
      |val (rp4 k0 k1 k2 k3 k4 (h * h) fm) - evS [a0, a1, a2, a3, a4] (val h * val h) / 2 ^ P| ≤
        (2 * K0 + 0.005) / 2 ^ 53 := by
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  push_cast at v0 v1 v2 v3 v4
  obtain ⟨fs, bs, es⟩ := sq_step fh hh
  obtain ⟨fz, bz, ez⟩ := sq2_step fs bs es
  have h0 : 0 ≤ K0 := (abs_nonneg _).trans b0
  obtain ⟨t1, t2⟩ := small
  have big : (3 : ℝ) ≤ 2 ^ 60 := by norm_num
  obtain ⟨fn, mn, en⟩ := ma_step fm (M := K0 + 0.0006) (e := (K0 + 0.002) / 2 ^ 53) fs f1 f0 bs es
    (Pm := 0.34) (by rw [v1]; exact b1) (self_err _) (Qm := K0)
    (by rw [v0]; exact b0) (self_err _)
    (by linarith only [hK, big]) (by linarith only [t1, h0]) (by linarith only [t1, t2, h0, hK])
  obtain ⟨f32, mm, em⟩ := ma_step fm (M := 0.22) (e := 0.3 / 2 ^ 53) fs f3 f2 bs es
    (Pm := 0.15) (by rw [v3]; exact b3) (self_err _) (Qm := 0.21)
    (by rw [v2]; exact b2) (self_err _)
    (by linarith only [big]) (by linarith only [t1]) (by linarith only [t1, t2])
  obtain ⟨fq, mq, eq⟩ := ma_step fm (M := 0.23) (e := 0.6 / 2 ^ 53) fz f4 f32 bz ez
    (Pm := 0.12) (by rw [v4]; exact b4) (self_err _) mm em
    (by linarith only [big]) (by linarith only [t1]) (by linarith only [t1, t2])
  obtain ⟨f, m, e⟩ := ma_step fm (M := 2) (e := (2 * K0 + 0.005) / 2 ^ 53) fz fq fn bz ez mq eq mn en
    (by linarith only [hK, big]) (by linarith only [t1, t2, h0]) (by linarith only [t1, t2, h0, hK])
  refine ⟨f, m, ?_⟩
  have e2 : evS [a0, a1, a2, a3, a4] (val h * val h) / 2 ^ P =
      val h * val h * (val h * val h) * (val h * val h * (val h * val h) * val (f64w k4) +
        (val h * val h * val (f64w k3) + val (f64w k2))) +
        (val h * val h * val (f64w k1) + val (f64w k0)) := by
    show _ = val h * val h * (val h * val h) *
      (val h * val h * (val h * val h) * val (ExecFloat.Binary.ofNatBits k4 : Binary64) +
        (val h * val h * val (ExecFloat.Binary.ofNatBits k3 : Binary64) +
        val (ExecFloat.Binary.ofNatBits k2 : Binary64))) +
      (val h * val h * val (ExecFloat.Binary.ofNatBits k1 : Binary64) +
        val (ExecFloat.Binary.ofNatBits k0 : Binary64))
    rw [v0, v1, v2, v3, v4]; simp only [evS]; ring
  rw [e2]; exact e

end Mathri.Atan2.Row
