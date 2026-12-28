import AnnalsGibbs.ClaudeTBAGapD21
import AnnalsGibbs.ClaudeTBARaw

/-!
Two complements to `ClaudeTBAGapD21`.  The carrier of the Gibbs measure for negative anisotropy at every (b,z) ≠ (0,0)
(01_introduction.tex, l. 76-78), and the change of the rapidity x = a v for the kernels (7.2), (7.3) themselves, which are
logarithmic derivatives with respect to the rapidity (14o_scattering.tex, l. 5-19).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- The easy plane with Δ = cos πα ≤ 0, 1/2 ≤ α < 1: at every (b,z) ≠ (0,0); p = P is needed at the rational angles in (0,1/2]. -/
theorem carrier_plane_neg {J h hl hR φ : ℝ} {per : Bool} (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hl hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) {α : ℝ} {N : ℕ∞}
    (hL : Plane.IsLen (1-α) N) (B : ∀ n, EigBasis (bH J h hl hR (Real.cos (π * α)) φ per n)) {b z : ℝ}
    (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) := by
  refine (eqFun_plane hL).carrier_neg hJ (fun b z => ?_) B
    (Plane.entropy_lt hL (-b) (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨neg_eq_zero.1 h.1, by simpa using h.2⟩)
  rw [show -Real.cos (π * α) = Real.cos (π * (1-α)) by rw [show π * (1-α) = π - π * α by ring, Real.cos_pi_sub]]
  exact pressure_all hJ h hl hR φ per (fun α a1 a2 a3 => hr α a1 a2 a3 b z) hL.pos hL.le_half

/-- Δ = -1: at every (b,z) ≠ (0,0). -/
theorem carrier_isotropic_neg {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {J h hL hR φ : ℝ} {per : Bool} (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per 1 b z) atTop
      (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR (-1) φ per n)) {b z : ℝ} (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  (eqFun_isotropic hl hT).carrier_neg hJ (fun b z => by rw [neg_neg]; exact hP b z) B
    (entropy_lt_isotropic hl hT (-b) (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨neg_eq_zero.1 h.1, by simpa using h.2⟩)

/-- Δ < -1: at every (b,z) ≠ (0,0). -/
theorem carrier_easyAxis_neg {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) {J h hL hR φ : ℝ} {per : Bool}
    (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop
      (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR (-Δ) φ per n)) {b z : ℝ} (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  (eqFun_easyAxis hΔ hl hT).carrier_neg hJ (fun b z => by rw [neg_neg]; exact hP b z) B
    (entropy_lt_easyAxis hΔ hl hT (-b) (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨neg_eq_zero.1 h.1, by simpa using h.2⟩)

end XXZ.AnnalsGibbs.TBA.Chain

namespace XXZ.AnnalsGibbs.TBA.Raw
open Scat Finset

/-- The logarithmic derivative of z ↦ f(az). -/
theorem logDeriv_scale (f : ℂ → ℂ) (a z : ℂ) : logDeriv (fun z => f (a * z)) z = a * logDeriv f (a * z) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_comp_mul_left, smul_eq_mul, mul_div_assoc]

/-- **The kernel (7.2) in the rapidity v, x = a v** (14o_scattering.tex, l. 5-6): the logarithmic derivative with respect to v of
the factor at x = a v is a times the kernel at x, so that the passage from v to x divides it by a. -/
theorem rawA_scale (ϕ : ℂ → ℂ) (t a : ℝ) (n : ℤ) (φ v : ℝ) :
    -(1 / (2 * π * Complex.I)) * logDeriv (fun z : ℂ => ϕ (a * z + φ * Complex.I + n * (t * Complex.I)) /
      ϕ (a * z + φ * Complex.I - n * (t * Complex.I))) v = a * rawA ϕ t n φ (a * v) := by
  unfold rawA
  rw [logDeriv_scale (fun z : ℂ => ϕ (z + φ * Complex.I + n * (t * Complex.I)) / ϕ (z + φ * Complex.I - n * (t * Complex.I))) a v]
  push_cast; ring

/-- **The kernel (7.3) in the rapidity v, x = a v**, from the product of the scattering factors of two strings. -/
theorem rawS_scale (ϕ : ℂ → ℂ) (t a : ℝ) (n m : ℕ) (φ φ' v : ℝ) :
    -(1 / (2 * π * Complex.I)) * logDeriv (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
      (ϕ (a * z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * (t * Complex.I)) /
        ϕ (a * z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * (t * Complex.I)))) v =
      a * rawS ϕ t n m φ φ' (a * v) := by
  unfold rawS
  rw [logDeriv_scale (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
    (ϕ (z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * (t * Complex.I)) /
      ϕ (z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * (t * Complex.I)))) a v]
  push_cast; ring

/-- The same for the sum (7.3) over the kernels (7.2). -/
theorem rawB_scale (ϕ : ℂ → ℂ) (t a : ℝ) (n n' : ℕ) (φ φ' v : ℝ) :
    ∑ l ∈ range (min n n' + 1), (w (min n n') l : ℂ) * (-(1 / (2 * π * Complex.I)) *
      logDeriv (fun z : ℂ => ϕ (a * z + (φ + φ' : ℝ) * Complex.I + (|(n:ℤ) - n'| + 2*l : ℤ) * (t * Complex.I)) /
        ϕ (a * z + (φ + φ' : ℝ) * Complex.I - (|(n:ℤ) - n'| + 2*l : ℤ) * (t * Complex.I))) v) =
      a * rawB ϕ t n n' φ φ' (a * v) := by
  unfold rawB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rawA_scale]; ring

/-- The density of the same measure in the variable v is a ρ(av): ∫ f(av) aρ(av) dv = ∫ f ρ dx for every f. -/
theorem density_scale {a : ℝ} (ha : 0 < a) (ρ f : ℝ → ℝ) : ∫ v, f (a * v) * (a * ρ (a * v)) = ∫ x, f x * ρ x := by
  rw [← (scale_rapidity ha 0 (fun x => f x * ρ x) 0).1]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

open Plane in
/-- The easy plane, a = πα: the kernels a_i and B_ij of the species in the rapidity v are a·a_i(av) and a·B_ij(av). -/
theorem plane_scale (α : ℝ) (i j : Species) (v : ℝ) :
    -(1 / (2 * π * Complex.I)) * logDeriv (fun z : ℂ => phiH ((π * α : ℝ) * z + (i.phase α : ℝ) * Complex.I +
        ((i.len α : ℕ) : ℤ) * ((π * α : ℝ) * Complex.I)) / phiH ((π * α : ℝ) * z + (i.phase α : ℝ) * Complex.I -
          ((i.len α : ℕ) : ℤ) * ((π * α : ℝ) * Complex.I))) v = ((π * α * i.a α (π * α * v) : ℝ) : ℂ) ∧
    ∑ l ∈ range (min (i.len α) (j.len α) + 1), (w (min (i.len α) (j.len α)) l : ℂ) * (-(1 / (2 * π * Complex.I)) *
      logDeriv (fun z : ℂ => phiH ((π * α : ℝ) * z + (i.phase α + j.phase α : ℝ) * Complex.I +
          (|((i.len α : ℕ) : ℤ) - (j.len α : ℕ)| + 2*l : ℤ) * ((π * α : ℝ) * Complex.I)) /
        phiH ((π * α : ℝ) * z + (i.phase α + j.phase α : ℝ) * Complex.I -
          (|((i.len α : ℕ) : ℤ) - (j.len α : ℕ)| + 2*l : ℤ) * ((π * α : ℝ) * Complex.I))) v) =
      ((π * α * Species.B α i j (π * α * v) : ℝ) : ℂ) := by
  constructor
  · rw [rawA_scale phiH (π * α) (π * α) (i.len α) (i.phase α) v, rawA_plane]; push_cast; ring
  · rw [rawB_scale phiH (π * α) (π * α) (i.len α) (j.len α) (i.phase α) (j.phase α) v, rawB_plane]; push_cast; ring

end XXZ.AnnalsGibbs.TBA.Raw

#print axioms XXZ.AnnalsGibbs.TBA.Chain.carrier_plane_neg
#print axioms XXZ.AnnalsGibbs.TBA.Chain.carrier_isotropic_neg
#print axioms XXZ.AnnalsGibbs.TBA.Chain.carrier_easyAxis_neg
#print axioms XXZ.AnnalsGibbs.TBA.Raw.rawS_scale
#print axioms XXZ.AnnalsGibbs.TBA.Raw.density_scale
#print axioms XXZ.AnnalsGibbs.TBA.Raw.plane_scale
end
