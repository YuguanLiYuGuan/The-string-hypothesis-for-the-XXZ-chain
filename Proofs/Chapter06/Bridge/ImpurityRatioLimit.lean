import Bridge.Uncond
import StringsIX.TrIXResult
import StringsIX.BandIXResult
import AnnalsGibbs.ClaudeTBAImpR

/-!
Lemma 6.3 (lem:imp, 13c_distinct.tex:46-92) for the chain, for all real b and z.

Z_d(y, b, z) of (6.7) is the limit R → ∞ of the ratio of the partition function of the ring with R sites and one more site of
dimension d to that of the ring.  With the clustering estimates (`Clu.bergamaschiChen`) StringsIX proves the lemma for the
rational, the sine and the hyperbolic weight (`insertion`).

For Δ = cos πα, 0 < α < 1, `Zd α z d b y` is Z_d(y, b, z).  It has the properties that `Imp.Impurity` asks for, except the first
identity of (6.11): regularity (`regular`), the value χ_d(z) at b = 0, the relation (6.9) and the formula (6.10) (`ident`).
-/

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open XXZ.AnnalsGibbs.TBA.Imp XXZ.AnnalsGibbs.TBA.Plane
open XXZ.AnnalsGibbs.TBA.Raw (phiH)
open Distinct.ColumnTrace.Charge.Grid.Impurity (Z Z_atZero regular_open)
open Distinct.ColumnTrace.Charge.Grid.Impurity.SeriesEnd (Insertion all_sources)

/-- **Lemma 6.3 for the chain with the rational, the sine or the hyperbolic weight, for all real b and z**: the limit (6.7) exists
locally uniformly where g_d(y) ≠ 0, is holomorphic in y, real analytic in b and not identically zero in y, and (6.8) holds. -/
theorem insertion {W : Q.Weights}
    (hp : W = Q.rational ∨ (∃ t : ℝ, W = Q.trigonometric t) ∨ ∃ t : ℝ, W = Q.hyperbolic t) (hw : W.s W.η ≠ 0) (b z : ℝ) :
    Insertion (Distinct.ColumnTrace.Charge.Grid.Impurity.Seam.physical_of_cases hp) hw b z :=
  StringsIX.TraceLimit.insertion hp hw (fun t => temperatures z _ t) b

variable {α z : ℝ}

/-- The function Z_d(y, b, z) of (6.7) at Δ = cos πα. -/
def Zd (α z : ℝ) (d : ℕ) (b : ℝ) (y : ℂ) : ℂ := Z (Q.hyperbolic (π * α)) z b d y

theorem eta_eq (α : ℝ) : (Q.hyperbolic (π * α)).η = eta α := mul_comm _ _

theorem phi_eq (α : ℝ) : Distinct.phi (Q.hyperbolic (π * α)) = phiH := rfl

theorem phiH_neg (w : ℂ) : phiH (-w) = -phiH w := by rw [phiH, phiH, neg_div, Complex.sinh_neg]

theorem good_iff (α : ℝ) (d : ℕ) (y : ℂ) : Distinct.Good (Q.hyperbolic (π * α)) d y ↔ gI α d y ≠ 0 := by
  rw [Distinct.Good, phi_eq, eta_eq, gI, mul_ne_zero_iff]

theorem clean_iff (α : ℝ) (i : ℤ) (δ : ℂ) : Distinct.Impurity.clean (Q.hyperbolic (π * α)) i δ ↔ Reg α i δ := by
  rw [Distinct.Impurity.clean, phi_eq, eta_eq, Reg, show -δ - 2 * i * eta α = -(δ + 2 * i * eta α) by ring, phiH_neg, neg_ne_zero]

theorem site_eq (α : ℝ) (y : ℂ) : Distinct.site (Distinct.phi (Q.hyperbolic (π * α))) (Q.hyperbolic (π * α)).η
    ((Q.hyperbolic (π * α)).s (Q.hyperbolic (π * α)).η) y = fI α y := by
  rw [eta_eq]; rfl

theorem minor_eq (α : ℝ) (G : ℝ → ℕ → ℂ → ℂ) (b : ℝ) {i j : ℤ} (h : i < j) (δ : ℂ) :
    Distinct.minor (G b) (Q.hyperbolic (π * α)).η i j δ = FF α (fun d b y => G b d y) i j b δ := by
  rw [FF, ite_eq_left h, Distinct.minor, eta_eq, Int.cast_add]

/-- Tr e^{zD_d} = χ_d(z). -/
theorem trace_eq (z : ℝ) (d : ℕ) : Distinct.trace z d = TBA.chi z d := by
  rw [Distinct.trace, TBA.chi]
  split_ifs with h
  · simp [h]
  · have hs : Real.sinh (z / 2) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; simpa using h
    rw [eq_div_iff hs, Finset.sum_mul]
    have e : ∀ k ∈ Finset.range d, Real.exp (z * (k - ((d:ℝ) - 1) / 2)) * Real.sinh (z / 2) =
        Real.exp (z * ((k + 1 : ℕ) - (d:ℝ) / 2)) / 2 - Real.exp (z * (k - (d:ℝ) / 2)) / 2 := by
      intro k _
      rw [Real.sinh_eq, show z * ((k + 1 : ℕ) - (d:ℝ) / 2) = z * (k - ((d:ℝ) - 1) / 2) + z / 2 by push_cast; ring,
        show z * (k - (d:ℝ) / 2) = z * (k - ((d:ℝ) - 1) / 2) + -(z / 2) by ring, Real.exp_add, Real.exp_add]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun k : ℕ => Real.exp (z * (k - (d:ℝ) / 2)) / 2), Real.sinh_eq,
      show z * ((d:ℝ) - d / 2) = d * z / 2 by ring, show z * (((0 : ℕ) : ℝ) - d / 2) = -(d * z / 2) by push_cast; ring]
    ring

theorem sine_pos (h0 : 0 < α) (h1 : α < 1) : 0 < Real.sin (π * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem sine_eq (α : ℝ) : (Q.hyperbolic (π * α)).s (Q.hyperbolic (π * α)).η = Complex.I * (Real.sin (π * α) : ℝ) := by
  change Complex.sinh (Complex.I * ((π * α : ℝ) : ℂ)) = _
  rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, mul_comm]

theorem sine_ne (h0 : 0 < α) (h1 : α < 1) : (Q.hyperbolic (π * α)).s (Q.hyperbolic (π * α)).η ≠ 0 := by
  rw [sine_eq]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (sine_pos h0 h1).ne')

/-- All statements of Lemma 6.3 and the identities (6.9), (6.10), as one structure of StringsIX. -/
theorem source (h0 : 0 < α) (h1 : α < 1) (z b : ℝ) :
    ∃ P : Distinct.Source (Q.hyperbolic (π * α)) b, P.Z = Z (Q.hyperbolic (π * α)) z ∧ P.Identities := by
  obtain ⟨P, h2, -, h3⟩ := all_sources (.inr (.inr ⟨_, rfl⟩)) (sine_ne h0 h1)
    (StringsIX.TraceLimit.ends fun t => temperatures z _ t) b
  exact ⟨P, h2, h3⟩

/-- Z_d is holomorphic in y, differentiable in real b, and ∂_b Z_d is holomorphic in y, where g_d(y) ≠ 0 (Lemma 6.3). -/
theorem regular (h0 : 0 < α) (h1 : α < 1) (z b : ℝ) {d : ℕ} {y : ℂ} (hy : gI α d y ≠ 0) :
    DifferentiableAt ℂ (Zd α z d b) y ∧ DifferentiableAt ℝ (fun b => Zd α z d b y) b ∧
      DifferentiableAt ℂ (fun y => deriv (fun b => Zd α z d b y) b) y := by
  obtain ⟨P, h2, -⟩ := source h0 h1 z b
  have e : ∀ (d : ℕ) (b : ℝ) (y : ℂ), Zd α z d b y = P.Z b d y := fun d b y => by rw [h2]; rfl
  simp only [show Zd α z d b = fun y => P.Z b d y from funext fun y => e d b y, e]
  have hg := (good_iff α d y).2 hy
  refine ⟨(P.analytic d y hg).1.differentiableAt, (P.deriv d y hg).differentiableAt, ?_⟩
  refine (P.analytic d y hg).2.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [(regular_open _ d).mem_nhds hg] with y' hy' using (P.deriv d y' hy').deriv

/-- Z_d is real analytic in b on ℝ where g_d(y) ≠ 0 (Lemma 6.3). -/
theorem analytic_b (h0 : 0 < α) (h1 : α < 1) (z : ℝ) {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : gI α d y ≠ 0) :
    AnalyticOnNhd ℝ (fun b => Zd α z d b y) univ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact fun b _ => (((insertion (.inr (.inr ⟨_, rfl⟩)) (sine_ne h0 h1) b z).2 m).2 y ((good_iff α _ y).2 hy)).1

/-- **(6.7) at b = 0, (6.9) and (6.10) for the chain with Δ = cos πα**, 0 < α < 1, rational or not, for all real b and z. -/
theorem ident (h0 : 0 < α) (h1 : α < 1) (z : ℝ) : Ident α z (Zd α z) where
  zero := by
    intro d y hd _
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Zd, Z_atZero, trace_eq]
  plucker := by
    intro d b δ hd h1' h2 _ _ _ _
    obtain ⟨P, hP, hI⟩ := source h0 h1 z b
    rw [dfd_iff (by norm_num)] at h1'
    rw [dfd_iff (by exact_mod_cast (by omega : 0 < d))] at h2
    have hd' : (1:ℤ) < d := by exact_mod_cast (by omega : 1 < d)
    have := (hI.plucker (-1) 0 1 d (by norm_num) (by norm_num) hd'.le δ ((clean_iff α _ δ).2 h1'.1)
      ((clean_iff α _ δ).2 h2.1) ((clean_iff α _ δ).2 h1'.2) ((clean_iff α _ δ).2 h2.2)).self_of_nhds
    rw [minor_eq α P.Z b (by norm_num), minor_eq α P.Z b (by omega), minor_eq α P.Z b (by omega),
      minor_eq α P.Z b (by norm_num), minor_eq α P.Z b hd', minor_eq α P.Z b (by norm_num), hP] at this
    exact this
  one := by
    intro b y hy
    obtain ⟨P, hP, hI⟩ := source h0 h1 z b
    have := (hI.one y ((good_iff α 1 y).2 hy)).self_of_nhds
    rw [site_eq, hP] at this
    exact this

#print axioms insertion
#print axioms regular
#print axioms analytic_b
#print axioms ident
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
