import ProofPropagationTrace

/-! The original free-end matrix trace on a common neighbourhood of
real Δ and the complex pair (b,z), uniformly in every positive length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter
open Gibbs Gibbs.Bond Product
open scoped Classical Topology

variable {b Δ z θ r : ℝ} {f : H} {μ : ℂ}

set_option maxHeartbeats 1450000

theorem uniform_expansion (b Δ z : ℝ) :
    ∃ (p A : ℝ → Params → ℂ) (C γ : ℝ), 0 < C ∧ 0 < γ ∧
      (∀ᶠ q in 𝓝 (Δ,(b:ℂ),(z:ℂ)), AnalyticAt ℂ (p q.1) q.2 ∧
        AnalyticAt ℂ (A q.1) q.2 ∧ A q.1 q.2 ≠ 0 ∧ ∀ n : ℕ, 0 < n →
          ‖matrixPairZ q.1 n q.2 / Complex.exp (n * p q.1 q.2) - A q.1 q.2‖ ≤
            C * Real.exp (-γ*n)) ∧
      ∀ᶠ r in 𝓝 (Δ,b,z), p r.1 (r.2.1,r.2.2) = (pressure r.2.1 r.1 r.2.2 : ℂ) ∧
        ∃ a : ℝ, 0 < a ∧ A r.1 (r.2.1,r.2.2) = (a : ℂ) := by
  let p₀ : RealParams := (Δ,b,z)
  obtain ⟨t,P,h⟩ := op_branch p₀
  obtain ⟨C,γ,hC,hγ,her⟩ := uniform_error h
  have hreg := regular h
  have hreal := pressure_real h
  refine ⟨branchPressure t,amplitude t P,C,γ,hC,hγ,?_,?_⟩
  · filter_upwards [hreg,her] with q hr he
    refine ⟨hr.1,hr.2.1,hr.2.2,fun n hn => ?_⟩
    rw [physical_pair_trace q.1 n hn]
    exact he n hn
  filter_upwards [hreal.eventually_nhds,
    (mixed_continuous.tendsto p₀).eventually (hreg.and her.eventually_nhds)] with r hr hq
  have he : JointExpansion r.2.1 r.1 r.2.2 (branchPressure t r.1) (amplitude t P r.1) := by
    refine ⟨hq.1.1,hq.1.2.1,hq.1.2.2,?_,C,γ,hC,hγ,?_⟩
    · have hi : Continuous (fun s : ℝ × ℝ => (r.1,s)) := continuous_const.prodMk continuous_id
      exact (hi.tendsto r.2).eventually hr
    have hi : Continuous (fun s : Params => (r.1,s)) := continuous_const.prodMk continuous_id
    exact (hi.tendsto (toMixed r).2).eventually hq.2
  exact ⟨hr.self_of_nhds,he.real_amplitude⟩

#print axioms uniform_expansion
end XXZ.AnnalsGibbs.Original.Propagation
end
