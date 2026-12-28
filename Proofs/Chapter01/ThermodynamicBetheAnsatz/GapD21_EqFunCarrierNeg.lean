import AnnalsGibbs.ClaudeTBAGapD18
import AnnalsGibbs.ClaudeTBAGapD10
import AnnalsGibbs.ClaudeTBAGapD9
import AnnalsGibbs.ClaudeTBAGapD7
import AnnalsGibbs.ClaudeTBAGapD4
import AnnalsGibbs.ClaudeTBAGapD2
import AnnalsGibbs.ClaudeTBAHot
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Four short statements of the introduction and of Section 7: the Gibbs weights of two eigenstates can differ by a factor
exponential in L (01_introduction.tex, l. 76-77); the logarithmic moment generating function of N (14_limits.tex, l. 2-3),
with the pressure of the chain; the carrier of the Gibbs measure for negative Δ (01_introduction.tex, l. 77-78); the change of
scale of the rapidity (14o_scattering.tex, l. 5-6).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- A joint eigenvector without down spins has the energy of the vacuum, 0 for the periodic chain and g_- + g_+ for open ends. -/
theorem E_vac {n : ℕ} (B : EigBasis (bH J h hL hR Δ φ per n)) {i : Conf (n+2)} (hi : B.M i = 0) :
    B.E i = if per then 0 else hL / J + hR / J := by
  set v : Conf (n+2) := fun _ => false with hv
  have hc : cnt v = 0 := by simp [cnt, hv]
  have h1 : ∀ σ, σ ≠ v → B.U σ i = 0 := fun σ hσ => by
    have h2 := congrFun (congrFun B.hM σ) i
    rw [num_diag, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, mul_comm] at h2
    have h3 : cnt σ ≠ 0 := fun h4 => hσ (funext fun j => by
      have h5 := (Finset.sum_eq_zero_iff.1 h4) j (Finset.mem_univ j)
      by_contra h6
      rw [Bool.not_eq_false] at h6
      simp [h6] at h5)
    by_contra h4
    have h5 := mul_left_cancel₀ h4 h2
    have h6 : ((cnt σ : ℕ) : ℝ) - ((n+2 : ℕ):ℝ)/2 = ((0:ℕ):ℝ) - ((n+2 : ℕ):ℝ)/2 := by exact_mod_cast h5
    exact h3 (by exact_mod_cast (sub_left_inj.1 h6))
  have h2 : B.U v i ≠ 0 := fun h0 => by
    have h3 := congrFun (congrFun B.unit i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero fun σ _ => ?_] at h3
    · exact zero_ne_one h3
    · by_cases hσ : σ = v
      · rw [hσ, h0, mul_zero]
      · rw [h1 σ hσ, mul_zero]
  have h3 := congrFun (congrFun B.hE v) i
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single v (fun σ _ hσ => by rw [h1 σ hσ, mul_zero]) (by simp)] at h3
  have h4 : bH J h hL hR Δ φ per n v v = ((if per then 0 else hL / J + hR / J : ℝ) : ℂ) := by
    have h5 := congrFun (vacuum J h hL hR Δ φ per n) v
    rw [Matrix.mulVec_single_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h5
    exact h5
  rw [h4, mul_comm] at h3
  exact_mod_cast (mul_left_cancel₀ h2 h3).symm

/-- **Two eigenstates whose Gibbs weights differ by a factor exponential in L** (01_introduction.tex, l. 76-77): the weights
of the vectors with N = L and N = 0 have the quotient e^{zL + 2b(g_- + g_+)}, without the boundary term for the periodic chain.
It is exponential in L when z ≠ 0.  Under e^{-βH} one has z = -βh. -/
theorem weights_differ (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z : ℝ) (n : ℕ) :
    ∃ i j, (B n).wt b z i = Real.exp (z * (n+2 : ℕ) + 2 * b * (if per then 0 else hL / J + hR / J)) * (B n).wt b z j := by
  have h1 : (sec (B n) (n+2)).Nonempty := by rw [← Finset.card_pos, card_sec]; simp
  have h2 : (sec (B n) 0).Nonempty := by rw [← Finset.card_pos, card_sec]; simp
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hi' : (B n).M i = n + 2 := by simpa [sec] using hi
  have hj' : (B n).M j = 0 := by simpa [sec] using hj
  have hE : (B n).E i = -(if per then 0 else hL / J + hR / J) := by
    have h3 := E_vac (revB B n) (i := i) (by rw [(revB_spec B n).2.1, hi', Nat.sub_self])
    rw [(revB_spec B n).1] at h3
    rw [h3]
    cases per
    · simp only [Bool.false_eq_true, ite_false]; ring
    · simp
  refine ⟨i, j, ?_⟩
  unfold EigBasis.wt
  rw [hi', hj', hE, E_vac (B n) hj', ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **The logarithmic moment generating function of N** (14_limits.tex, l. 2-3) with the pressure p of the chain:
L⁻¹ log E e^{δ(N - L/2)} → p(b,z+δ) - p(b,z), for all real b, z, δ. -/
theorem mgf_press (hJ : J ≠ 0) (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z δ : ℝ) :
    Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop
      (𝓝 (press Δ b (z+δ) - press Δ b z)) :=
  (mgf_limits (fun b z => press_tendsto hJ h hL hR (fun _ => φ) per Δ b z) B b z δ).1

/-- The carrier of the Gibbs measure for the opposite sign of Δ (01_introduction.tex, l. 77-78): let p = P for all b, z at -Δ,
with the equilibrium functions Q, and let the entropy at the reflected parameters (-b,-|z|) be smaller than log 2.  Then the
Gibbs measure at (b,z) for Δ is carried by sets of eigenvectors whose number is o(2^L). -/
theorem EqFun.carrier_neg {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) (hJ : J ≠ 0)
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per (-Δ) b z) atTop (𝓝 (P b z))) (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n))
    {b z : ℝ} (hS : S (-b) (-|z|) < Real.log 2) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  Q.neg.carrier hJ (pressure_neg hJ hP) B hS

end XXZ.AnnalsGibbs.TBA.Chain

namespace XXZ.AnnalsGibbs.TBA.Raw

/-- **The change of scale x = a v of the rapidity** (14o_scattering.tex, l. 5-6), which divides densities and kernels by a: for
ρ_T(v) = a ρ(av) and K_T(v) = a K(av) the integrals ∫ρ_T and ∫ρ agree, and (K_T * ρ_T)(v) = a (K * ρ)(av). -/
theorem scale_rapidity {a : ℝ} (ha : 0 < a) (K ρ : ℝ → ℝ) (v : ℝ) :
    (∫ v', a * ρ (a * v')) = ∫ x, ρ x ∧
      ∫ v', (a * K (a * (v - v'))) * (a * ρ (a * v')) = a * ∫ y, K (a * v - y) * ρ y := by
  have h : ∀ f : ℝ → ℝ, ∫ v', a * f (a * v') = ∫ x, f x := fun f => by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 ha), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
  refine ⟨h ρ, ?_⟩
  rw [← h fun y => K (a * v - y) * ρ y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v' => ?_)
  change (a * K (a * (v - v'))) * (a * ρ (a * v')) = a * (a * (K (a * v - a * v') * ρ (a * v')))
  rw [mul_sub]; ring

#print axioms XXZ.AnnalsGibbs.TBA.Chain.E_vac
#print axioms XXZ.AnnalsGibbs.TBA.Chain.weights_differ
#print axioms XXZ.AnnalsGibbs.TBA.Chain.mgf_press
#print axioms XXZ.AnnalsGibbs.TBA.Chain.EqFun.carrier_neg
#print axioms scale_rapidity

end XXZ.AnnalsGibbs.TBA.Raw
end
