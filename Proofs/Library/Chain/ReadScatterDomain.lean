import ReadScatterProduct

/-! Uniqueness and comparison with the original quotients on their actual domain. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

variable {P Q F G : ℂ → ℂ} {x : ℝ} {a b : ℂ}

/-- A second continuous representative agrees at the centre and on a neighbourhood. -/
theorem Reduced.unique (h : Reduced P Q F x a) (hc : ContinuousAt G (x : ℂ))
    (he : ∀ᶠ z in 𝓝[≠] (x : ℂ), G z = P z / Q z) : G =ᶠ[𝓝 (x : ℂ)] F := by
  apply (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h.hol.continuousAt).mp
  filter_upwards [h.agree, he] with z hz he'
  exact he'.trans hz.2.symm

theorem Reduced.log_of_continuous (h : Reduced P Q F x a) (hc : ContinuousAt G (x : ℂ))
    (he : ∀ᶠ z in 𝓝[≠] (x : ℂ), G z = P z / Q z) :
    -(1 / (2 * π * Complex.I)) * logDeriv G x = a := by
  have H := h.unique hc he
  rw [← h.kernel, logDeriv_apply, logDeriv_apply, H.deriv_eq, H.eq_of_nhds]

theorem Reduced.cross (h : Reduced P Q F x a) (hp : ContinuousAt P (x:ℂ))
    (hq : ContinuousAt Q (x:ℂ)) : P =ᶠ[𝓝 (x:ℂ)] fun z => F z * Q z := by
  apply (hp.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (h.hol.continuousAt.mul hq)).mp
  filter_upwards [h.agree] with z hz
  exact ((eq_div_iff hz.1).1 hz.2).symm

/-- The unreduced formula is valid if the denominator of the actual double product
is nonzero. One does not need to test all integer shifts or exclude every x = 0. -/
theorem rawS_regular {ϕ : ℂ → ℂ} {t φ ψ : ℝ} {n m : ℕ}
    (h : Pair ϕ t φ ψ n m F x b) (hd : Differentiable ℂ ϕ)
    (hq : bot (shift ϕ t (φ - ψ)) n m x ≠ 0) : rawS ϕ t n m φ ψ x = b := by
  rw [rawS_as_quotient]
  apply h.log_of_continuous _ (Eventually.of_forall fun _ => rfl)
  exact ContinuousAt.div
    (AnalyticAt.continuousAt (𝕜 := ℂ) (Finset.analyticAt_fun_prod _ fun _ _ =>
      Finset.analyticAt_fun_prod _ fun _ _ => shift_hol hd _ _ _ _))
    (AnalyticAt.continuousAt (𝕜 := ℂ) (Finset.analyticAt_fun_prod _ fun _ _ =>
      Finset.analyticAt_fun_prod _ fun _ _ => shift_hol hd _ _ _ _)) hq

/-- Why one cannot drop the domain condition on the old expression itself. -/
theorem rawS_totalized {ϕ : ℂ → ℂ} {t φ ψ : ℝ} {n m : ℕ}
    (hq : bot (shift ϕ t (φ - ψ)) n m x = 0) : rawS ϕ t n m φ ψ x = 0 := by
  rw [rawS_as_quotient, logDeriv_apply, hq, div_zero, div_zero, mul_zero]

#print axioms Reduced.unique
#print axioms Reduced.log_of_continuous
#print axioms Reduced.cross
#print axioms rawS_regular
#print axioms rawS_totalized
end XXZ.AnnalsGibbs.TBA.Scatter
end
