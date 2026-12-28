import Bridge.StepsAngleTerm

/-!
(5.25) for the finite chain (12_endpoints.tex:66-71), at every rational angle α = p/s with 0 < α ≤ 1/2, for all real z, all x₀ ≠ 0
and every number n of temperature pairs.  There is no premise on the chain.

The notation is that of `StepsAngleTerm.lean`: `atMid c x₀` has the extra site at w = x₀ + iπ, B ζ is any continuation of the
simple eigenline of the column with n temperature pairs and the extra site of highest weight ε/2 at the field ζ, and `extT` is
𝒯_D(λ; ε, ζ; y) on it.  `mu false` and `mu true` are μ_0 and μ_s of (5.17).

* `oddtaylor_plane`: (5.25), ∂_{[n]} δ_* log 𝒯_2(0) = ∂_b^n (μ_0(w;b,z) - μ_s(w;b,z)) at b = 0, for every such B; the
  displacements are λ_i = 2i sin(πα)β_i.
* `oddTaylor_actual`: the assertion `Plane.Term.OddTaylor` of the library.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane Src Fus Rows Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch normPair)
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid odd_taylor returns)
open XXZ.StringsIX.QtmClose (weights)

variable {n : ℕ} {c : XXZ.StringsIX.Resonance.Model} {α x₀ : ℝ} {J : ℕ}

/-- **(5.25) for the finite chain** (12_endpoints.tex:66-71): for every continuation B of the simple line, the mixed derivative of
first order in the inverse temperatures β_1, …, β_n of the pairs of δ_* log 𝒯_2(0), δ_*F = [ε](F(ε,z) - F(ε,-z)), at β = 0 is the
n-th derivative of μ_0(w;b,z) - μ_s(w;b,z) at b = 0, w = x₀ + iπ, x₀ ≠ 0. -/
theorem oddtaylor_plane (hs : c.strip) (hα : c.t = π * α) (hx : x₀ ≠ 0) (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) :
    Taylor.mixed n (fun β : Fin n → ℝ => logDeriv (fun ε => extT c α x₀ z B 2 (Term.lamT α β) z ε 0) 0 -
        logDeriv (fun ε => extT c α x₀ z B 2 (Term.lamT α β) (-z) ε 0) 0) =
      iteratedDeriv n (fun b : ℝ => (atMid c x₀).mu false b z (Real.cos c.t) - (atMid c x₀).mu true b z (Real.cos c.t)) 0 := by
  have h0 : (atMid c x₀).scale 0 ≠ 0 := by
    rw [XXZ.StringsIX.Resonance.Model.scale_zero]; exact (atMid c x₀).bulk_ne
  have h1 := (atMid c x₀).a_scale.continuousAt.eventually_ne h0
  have hC : DifferentiableAt ℂ (fun ε => (atMid c x₀).scale ε * normPair (atMid c x₀) n) 0 :=
    (atMid c x₀).a_scale.differentiableAt.mul_const _
  have hC0 : (atMid c x₀).scale 0 * normPair (atMid c x₀) n ≠ 0 := mul_ne_zero h0 (XXZ.StringsIX.Highest.normPair_ne _ n)
  have l : ∀ {ζ : ℝ} (v : Branch (atMid c x₀) ζ n),
      AnalyticAt ℂ (XXZ.StringsIX.Projected.leading (fun p => Complex.log (v.value p))) (0 : Variables n) := fun v =>
    leading_reg (v.value_analytic.clog (by rw [v.value_zero]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)))
  have hb : Tendsto (fun β : Fin n → ℝ => (fun i => (β i : ℂ) : Variables n)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
  have key : (fun β : Fin n → ℝ => logDeriv (fun ε => extT c α x₀ z B 2 (Term.lamT α β) z ε 0) 0 -
        logDeriv (fun ε => extT c α x₀ z B 2 (Term.lamT α β) (-z) ε 0) 0) =ᶠ[𝓝 0] fun β : Fin n → ℝ =>
      XXZ.StringsIX.Projected.leading (fun p => Complex.log ((B z).value p)) (fun i => (β i : ℂ)) -
        XXZ.StringsIX.Projected.leading (fun p => Complex.log ((B (-z)).value p)) fun i => (β i : ℂ) := by
    filter_upwards [hb.eventually (value_regular (B z)), hb.eventually (value_regular (B (-z)))] with β h2 h3
    have e := toBeta_lamT (n := n) (c := c) hα β
    have h4 (ζ : ℝ) : ∀ᶠ ε in 𝓝 (0:ℂ), numT (atMid c x₀) (qtm (atMid c x₀) z n 1) B 2 (Term.lamT α β) ε ζ 0 =
        (atMid c x₀).scale ε * normPair (atMid c x₀) n * (B ζ).value (ε, fun i => (β i : ℂ)) :=
      h1.mono fun ε hε => by rw [numT_two (atMid c x₀) _ B _ hε ζ]; exact congrArg _ (congrArg _ (congrArg _ e))
    exact dlogT_branch hx hC hC0 (h4 z) (h4 (-z)) h2 h3
  rw [Taylor.mixed_congr key, mixed_real (l (B z)) (l (B (-z)))]
  exact odd_taylor hs hx (temperatures z _ 0) (B z) (B (-z))

/-- **`Plane.Term.OddTaylor` for the finite chain, without a premise**, D(b,w̃) = μ_0(w̃ + iπ; b, z) - μ_s(w̃ + iπ; b, z). -/
theorem oddTaylor_actual (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = dimD α J) (z : ℝ) :
    Term.OddTaylor α J c.p z fun b w => returns c b z w :=
  oddTaylor_of_termData hs hα (temperatures z _ 0) fun _ hx n => by
    obtain ⟨B, U, h⟩ := termData_actual hs hα hsJ z hx n
    exact ⟨B, U, _, _, h⟩

#print axioms oddtaylor_plane
#print axioms oddTaylor_actual
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
