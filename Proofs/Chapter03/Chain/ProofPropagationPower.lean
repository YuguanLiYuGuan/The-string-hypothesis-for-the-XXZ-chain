import ProofPropagationBox
import PhysicalConclusion

/-! A common power estimate around any real (Δ,b,z). The operator
branch is analytic in the bounded operator, so it suffices to know
continuity in Δ and analyticity in each pair (b,z). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Propagation
open MeasureTheory Set Filter
open scoped Classical Topology

variable {b Δ z θ r : ℝ} {f : H} {μ : ℂ}

open Gibbs.Centered.Cluster

abbrev Branch (p : RealParams) (t : Operator → ℂ) (P : Operator → Operator) :=
  AnalyticBranch (id : Operator → Operator) (transfer (point p)) (radius p)
    (leftEnd p.2.1 p.2.2) rightEnd t P

variable {p : RealParams} {t : Operator → ℂ} {P : Operator → Operator}

theorem uniform_power (h : Branch p t P) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ q in 𝓝 (point p), ∀ n : ℕ,
      ‖((t (transfer q))⁻¹ • transfer q)^n - P (transfer q)‖ ≤ C * Real.exp (-γ*n) := by
  let T (q : Parameters) := (t (transfer q))⁻¹ • transfer q
  let A (q : Parameters) := P (transfer q)
  let L := leftEnd p.2.1 p.2.2
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  have hev : ∀ᶠ q in 𝓝 (point p), ContinuousAt T q ∧ ContinuousAt A q ∧
      Gap ⟨T q, A q,L,rightEnd⟩ := by
    filter_upwards [(continuous_transfer.tendsto (point p)).eventually
      (h.near.and (h.root.eventually_analyticAt.and h.projection.eventually_analyticAt))] with q hq
    exact ⟨((hq.2.1.continuousAt.comp continuous_transfer.continuousAt).inv₀
      hq.1.1).smul continuous_transfer.continuousAt,
      hq.2.2.continuousAt.comp continuous_transfer.continuousAt, hq.1.2⟩
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hev
  let K := Metric.closedBall (point p) ε
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : Nonempty K := ⟨⟨point p,Metric.mem_closedBall_self hε.le⟩⟩
  let V (q : K) : Transfer H := ⟨T q,A q,L,rightEnd⟩
  have hv : Family V := by
    refine ⟨?_,?_,continuous_const,continuous_const,fun q => (he q.property).2.2⟩
    · exact continuous_iff_continuousAt.mpr fun q =>
        (he q.property).1.comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.mpr fun q =>
        (he q.property).2.1.comp continuous_subtype_val.continuousAt
  obtain ⟨C,γ,hC,hγ,hv'⟩ := hv.approximation
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (point p) hε] with q hq
  exact (hv' ⟨q,hq⟩).gap

#print axioms uniform_power
end XXZ.AnnalsGibbs.Original.Propagation
end
