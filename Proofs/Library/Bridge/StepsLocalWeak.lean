import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
Convergence of moment generating functions implies convergence in law.

Let μ_n and γ be probability measures on ℝ whose exponential moments are finite, and ∫e^{tx}dμ_n → ∫e^{tx}dγ for every real t.
Then μ_n → γ weakly (`weak_of_mgf`).  Tightness follows from the moments for t = ±1.  For a cluster point ν, truncation of e^{tx}
at the level K with error K⁻¹∫e^{2tx}dμ_n gives ∫e^{tx}dν = ∫e^{tx}dγ, and the moment generating function determines the measure
(Mathlib).
-/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps

/-- min(e^{tx},K) as a bounded continuous function. -/
def expCut (t : ℝ) {K : ℝ} (hK : 0 ≤ K) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (Real.exp (t*x)) K) (by fun_prop) K fun x => by
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le hK)]
    exact min_le_right _ _

theorem expCut_apply (t : ℝ) {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : expCut t hK x = min (Real.exp (t*x)) K := rfl

theorem expCut_error {t K : ℝ} (hK : 0 < K) (x : ℝ) : Real.exp (t*x) - min (Real.exp (t*x)) K ≤ K⁻¹ * Real.exp (2*t*x) := by
  have h : Real.exp (2*t*x) = Real.exp (t*x) * Real.exp (t*x) := by rw [← Real.exp_add]; ring_nf
  have h0 := Real.exp_pos (t*x)
  rw [h, inv_mul_eq_div, le_div_iff₀ hK]
  rcases le_total (Real.exp (t*x)) K with h1 | h1
  · rw [min_eq_left h1, sub_self, zero_mul]; positivity
  · rw [min_eq_right h1]
    nlinarith

variable {μ : ℕ → ProbabilityMeasure ℝ} {γ : ProbabilityMeasure ℝ}
  (hi : ∀ n t, Integrable (fun x => Real.exp (t*x)) (μ n : Measure ℝ))
  (hγ : ∀ t, Integrable (fun x => Real.exp (t*x)) (γ : Measure ℝ))
  (h : ∀ t : ℝ, Tendsto (fun n => ∫ x, Real.exp (t*x) ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, Real.exp (t*x) ∂(γ : Measure ℝ))))

include h

theorem mgf_bounded (t : ℝ) : ∃ B, 0 < B ∧ ∀ n, ∫ x, Real.exp (t*x) ∂(μ n : Measure ℝ) ≤ B := by
  obtain ⟨B, hB⟩ := (h t).bddAbove_range
  exact ⟨max B 1, by positivity, fun n => (hB ⟨n, rfl⟩).trans (le_max_left _ _)⟩

include hi

theorem tight_of_mgf : IsTightMeasureSet {(μ n : Measure ℝ) | n} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨B, hB, h1⟩ := mgf_bounded h 1
  obtain ⟨D, hD, h2⟩ := mgf_bounded h (-1)
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  let a := (B+D)/ε.toReal
  have ha : 0 < a := by positivity
  refine ⟨Set.Icc (-Real.log a) (Real.log a), isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := (μ n : Measure ℝ)) (f := fun x => Real.exp (1*x) + Real.exp (-1*x))
    (.of_forall fun x => by positivity) ((hi n 1).add (hi n (-1))) a
  rw [integral_add (hi n 1) (hi n (-1))] at h3
  have h4 : (μ n : Measure ℝ).real {x | a ≤ Real.exp (1*x) + Real.exp (-1*x)} ≤ ε.toReal := by
    have h5 := h3.trans (add_le_add (h1 n) (h2 n))
    have h6 : B + D = a * ε.toReal := by simp only [a]; field_simp
    rw [h6] at h5
    exact le_of_mul_le_mul_left h5 ha
  refine (measure_mono fun x hx => ?_).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hε').1 h4)
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
  change a ≤ Real.exp (1*x) + Real.exp (-1*x)
  rcases hx with hx | hx
  · have h5 : a ≤ Real.exp (-1*x) := by
      rw [← Real.log_le_iff_le_exp ha]; linarith
    linarith [Real.exp_pos (1*x)]
  · have h5 : a ≤ Real.exp (1*x) := by
      rw [← Real.log_le_iff_le_exp ha]; linarith
    linarith [Real.exp_pos (-1*x)]

include hγ

/-- **Convergence of the moment generating functions implies weak convergence.** -/
theorem weak_of_mgf : Tendsto μ atTop (𝓝 γ) := by
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hc : IsCompact (closure {μ n | n}) := isCompact_closure_of_isTightMeasureSet (by simpa using tight_of_mgf hi h)
  obtain ⟨ν, -, hν : Tendsto _ _ _⟩ := hc.ultrafilter_le_nhds (U.map μ) (.trans (by simp) (monotone_principal subset_closure))
  suffices (ν : Measure ℝ) = γ by convert hν; ext; rw [this]
  have hν' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν
  let E : ℝ → ℝ := fun t => ∫ x, Real.exp (t*x) ∂(γ : Measure ℝ)
  have b1 : ∀ t K (hK : 0 < K), ∫ x, expCut t hK.le x ∂(ν : Measure ℝ) ≤ E t ∧
      E t - K⁻¹ * E (2*t) ≤ ∫ x, expCut t hK.le x ∂(ν : Measure ℝ) := fun t K hK => by
    have e1 := hν' (expCut t hK.le)
    have i1 : ∀ n, Integrable (fun x => expCut t hK.le x) (μ n : Measure ℝ) := fun n => (expCut t hK.le).integrable _
    constructor
    · refine le_of_tendsto_of_tendsto e1 ((h t).mono_left hU) (.of_forall fun n => ?_)
      exact integral_mono (i1 n) (hi n t) fun x => min_le_left _ _
    · refine le_of_tendsto_of_tendsto (((h t).sub ((h (2*t)).const_mul K⁻¹)).mono_left hU) e1 (.of_forall fun n => ?_)
      have h5 : ∫ x, Real.exp (t*x) ∂(μ n : Measure ℝ) - ∫ x, expCut t hK.le x ∂(μ n : Measure ℝ) ≤
          K⁻¹ * ∫ x, Real.exp (2*t*x) ∂(μ n : Measure ℝ) := by
        rw [← integral_sub (hi n t) (i1 n), ← integral_const_mul]
        exact integral_mono ((hi n t).sub (i1 n)) ((hi n (2*t)).const_mul _) fun x => expCut_error hK x
      dsimp only
      linarith
  have key : ∀ t, ∫ x, Real.exp (t*x) ∂(ν : Measure ℝ) = E t := fun t => by
    have hp : ∀ n : ℕ, (0:ℝ) < n + 1 := fun n => by positivity
    have c1 : Tendsto (fun n : ℕ => ∫ x, expCut t (hp n).le x ∂(ν : Measure ℝ)) atTop (𝓝 (E t)) := by
      have h6 : Tendsto (fun n : ℕ => E t - ((n:ℝ)+1)⁻¹ * E (2*t)) atTop (𝓝 (E t)) := by
        have := (tendsto_const_nhds (x := E t)).sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (E (2*t)))
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds (fun n => (b1 t _ (hp n)).2)
        fun n => (b1 t _ (hp n)).1
    have c2 : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (expCut t (hp n).le x) ∂(ν : Measure ℝ)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂(ν : Measure ℝ))) := by
      refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
      · exact (ENNReal.measurable_ofReal.comp (expCut t (hp n).le).continuous.measurable).aemeasurable
      · refine .of_forall fun x m n hmn => ENNReal.ofReal_le_ofReal ?_
        exact min_le_min_left _ (by simpa using hmn)
      · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈Real.exp (t*x)⌉₊] with n hn
        rw [expCut_apply, min_eq_left ((Nat.ceil_le.1 hn).trans (by linarith))]
    have c3 : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (expCut t (hp n).le x) ∂(ν : Measure ℝ) =
        ENNReal.ofReal (∫ x, expCut t (hp n).le x ∂(ν : Measure ℝ)) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal ((expCut t (hp n).le).integrable _)
        (.of_forall fun x => le_min (Real.exp_pos _).le (hp n).le)).symm
    simp only [c3] at c2
    have c4 := tendsto_nhds_unique c2 (ENNReal.tendsto_ofReal c1)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (Real.exp_pos _).le) (by fun_prop), c4,
      ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos _).le)]
  refine (Measure.ext_of_complexMGF_id_eq (funext fun z => ?_)).symm
  refine eqOn_complexMGF_of_mgf (X := id) (Y := id) (funext fun t => (key t).symm) ?_
  have h7 : integrableExpSet id (γ : Measure ℝ) = Set.univ := Set.eq_univ_of_forall fun t => hγ t
  rw [Set.mem_ofPred_eq, h7, interior_univ]
  exact Set.mem_univ _

#print axioms weak_of_mgf

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
