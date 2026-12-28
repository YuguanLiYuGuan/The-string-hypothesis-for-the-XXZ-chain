import InsComplex
import LocalCluster
import PhysicalConclusion

/-! Proposition 3.2 (iv). Ratios of the complex physical traces at every translate. -/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Original Original.Insertion Product

/-- Outside lengths p+1 and q+1 vary independently. The bulk expectation depends
only on X, with a shared complex neighbourhood for all intervals. -/
theorem complex_bulk (b z Δ : ℝ) :
    ∃ K γ ε : ℝ, 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      let U := Metric.ball ((b:ℂ),(z:ℂ)) ε
      (∀ w ∈ U, ∀ n : ℕ, matrixPairZ Δ (n+1) w ≠ 0) ∧
      ∀ d : ℕ, 0 < d → ∀ X : Physical d, ∃ a : Params → ℂ, AnalyticOnNhd ℂ a U ∧
        ∀ w ∈ U, ‖a w‖ ≤ K^(d+1) * ‖X‖ ∧
          ∀ p q : ℕ, let L := p+(d+1)+q+1
          ‖pairNumerator Δ (placed L p X) w / matrixPairZ Δ L w - a w‖ ≤
            K^(d+1) * ‖X‖ * Real.exp (-γ*((min p q + 1 : ℕ):ℝ)) := by
  obtain ⟨t,P,u,ψ,K,γ,ε,hK,hγ,hε,_,_,_,_,hs⟩ := physical_insertions b Δ z
  refine ⟨K,γ,ε,hK,hγ,hε,?_⟩
  intro U
  refine ⟨fun w hw => (complex_ratios (hs w hw)).1, fun d hd X =>
    ⟨fun w => physicalBulk Δ t P w X, fun w hw => ((hs w hw).single d X).2.1, ?_⟩⟩
  intro w hw
  obtain ⟨_, _, hn, _, h⟩ := (hs w hw).single d X
  refine ⟨hn, fun p q => ?_⟩
  dsimp only
  rw [(complex_ratios (hs w hw)).2.1 p q d hd X]
  exact (h p q).2

#print axioms complex_bulk
#print axioms Original.gibbs_joint_expansion
#print axioms Original.gibbs_cluster_box
#print axioms Original.Insertion.rank_one_bulk
#print axioms Original.Insertion.gibbs_insertion_expansion
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
