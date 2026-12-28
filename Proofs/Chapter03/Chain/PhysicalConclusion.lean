import JointExpansion
import ComplexPairTrace

/-! The uniform expansion with the actual XXZ matrix trace and the
sector asymptotic including the logarithmic correction. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product
set_option maxHeartbeats 950000

theorem physical_pair_trace (Δ : ℝ) (n : ℕ) (hn : 0 < n) :
    matrixPairZ Δ n = pairTrace Δ n := by
  funext v
  have hf : AnalyticOnNhd ℂ (fun c : ℂ => pairTrace Δ n (c,v.2)) Set.univ := by
    intro c _
    have hc : AnalyticAt ℂ (fun a : ℂ => (a,v.2)) c := by fun_prop
    exact (pairTrace_analytic Δ n (c,v.2)).comp_of_eq hc rfl
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => by simpa using hx)
  have he := (matrixPairZ_analytic Δ n v.2).eq_of_frequently_eq (z₀ := (0:ℂ)) hf
    (fun hh => (ht.eventually hh).exists.elim fun x hx =>
      hx ((matrixPairZ_real x Δ n v.2).trans (pairTrace_real x Δ n hn v.2).symm))
  exact congrFun he v.1

theorem gibbs_joint_expansion (b Δ z : ℝ) :
    ∃ p A : Params → ℂ, AnalyticAt ℂ p (b,z) ∧ AnalyticAt ℂ A (b,z) ∧
      (∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), p (r.1,r.2) = (pressure r.1 Δ r.2 : ℂ) ∧
        ∃ a : ℝ, 0 < a ∧ A (r.1,r.2) = (a : ℂ)) ∧
      ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ u in 𝓝 ((b:ℂ),(z:ℂ)), ∀ n : ℕ, 0 < n →
        ‖matrixPairZ Δ n u / Complex.exp (n * p u) - A u‖ ≤ C * Real.exp (-γ * n) := by
  obtain ⟨p,A,h⟩ := joint_expansion b Δ z
  obtain ⟨C,γ,hC,hγ,hh⟩ := h.est
  refine ⟨p,A,h.reg,h.amp,?_,C,γ,hC,hγ,?_⟩
  · have hc : Continuous (fun r : ℝ × ℝ => ((r.1:ℂ),(r.2:ℂ))) := by fun_prop
    have hv := h.reg.eventually_analyticAt.and (h.amp.eventually_analyticAt.and
      ((h.amp.continuousAt.eventually_ne h.ne).and hh.eventually_nhds))
    filter_upwards [h.real_eq.eventually_nhds,(hc.tendsto (b,z)).eventually hv] with r hr hp
    have hg : JointExpansion r.1 Δ r.2 p A :=
      ⟨hp.1,hp.2.1,hp.2.2.1,hr,C,γ,hC,hγ,hp.2.2.2⟩
    exact ⟨hr.self_of_nhds,hg.real_amplitude⟩
  · filter_upwards [hh] with u hu n hn
    rw [physical_pair_trace Δ n hn]
    exact hu n hn

theorem gibbs_sector_expansion (b Δ gL gR φ : ℝ) (periodic : Bool)
    {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hM : Tendsto (fun n : ℕ => (M n:ℝ) / n) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (Z : ℕ → ℝ) (K : ℝ),
      z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z ∧
      Tendsto Z atTop (𝓝 z) ∧
      (∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n : ℝ) / n - 1/2) (Z n)) ∧
      0 < K ∧ (∀ᶠ n : ℕ in atTop,
        |Real.log (sectorZ (M n) (exponent b 0 Δ gL gR φ periodic n)) -
          n * (pressure b Δ (Z n) - Z n * ((M n : ℝ) / n - 1/2)) +
          Real.log n / 2| ≤ K) ∧
      Tendsto (canonical b Δ gL gR φ periodic M) atTop (𝓝 (pressure b Δ z - z * (ν - 1/2))) :=
  (gibbs_local_clt b Δ gL gR φ periodic hν hν' hM).sector_expansion

end XXZ.AnnalsGibbs.Original
