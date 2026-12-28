import StringsIX.SelectMaximum
import StringsIX.SelectJoint

/-! Analytic simultaneous diagonalization on an interval, conditional
only on the single matrix curve statement. No finiteness is imposed
on the set of matrix curves sharing the pointwise bases. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {J : Type} [Fintype J] {S : Set ℝ} {A : ℝ → Matrix J J ℂ}
  {v : ℝ → EuclideanSpace ℂ J} {x : ℝ}

theorem action_analytic (ha : ∀ i j, AnalyticAt ℝ (fun r => A r i j) x)
    (hv : ∀ i, AnalyticAt ℝ (fun r => v r i) x) (j : J) :
    AnalyticAt ℝ (fun r => (A r *ᵥ (v r).ofLp) j) x := by
  simp only [mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (ha j k).mul (hv k)

theorem expectation_analytic (ha : ∀ i j, AnalyticAt ℝ (fun r => A r i j) x)
    (hv : ∀ i, AnalyticAt ℝ (fun r => v r i) x) :
    AnalyticAt ℝ (fun r => expectation (A r) (v r).ofLp) x := by
  simp only [expectation,dotProduct]
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hv j)).mul
    (action_analytic ha hv j)

theorem simultaneous (hr : Rellich J) (ho : IsOpen S) (hc : IsPreconnected S) (hs : S.Nonempty)
    (B : ℝ → ONB J) :
    ∃ C : ℝ → ONB J, (∀ x ∈ S, ∀ i j, AnalyticAt ℝ (fun r => C r i j) x) ∧
      ∀ T g, Entries S T → Diagonalizes S T B g →
        ∃ f, Diagonalizes S T C f ∧ ∀ x ∈ S, ∀ i, AnalyticAt ℝ (fun r => f r i) x := by
  obtain ⟨C,x,hx,hC,hn⟩ := maximizer hr ho hc hs B
  refine ⟨C,hC,fun T g hT hg => ?_⟩
  let f (r : ℝ) (i : J) := expectation (T r) (C r i).ofLp
  have hf (y) (hy : y ∈ S) (i) : AnalyticAt ℝ (fun r => f r i) y :=
    expectation_analytic (v:=fun r => C r i) (hT y hy) (hC y hy i)
  refine ⟨f,?_,hf⟩
  intro y hy i
  funext j
  have hl : AnalyticOnNhd ℝ (fun r => (T r *ᵥ (C r i).ofLp) j) S :=
    fun r h => action_analytic (v:=fun t => C t i) (hT r h) (hC r h i) j
  have hr' : AnalyticOnNhd ℝ (fun r => f r i * C r i j) S :=
    fun r h => (hf r h i).mul (hC r h i j)
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr' hc hx _ hy
  filter_upwards [hn] with r h
  obtain ⟨z,hz⟩ := h T g hT hg i
  dsimp only [f]
  rw [expectation_eq ((C r).orthonormal.1 i) hz]
  exact congrFun hz j

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.expectation_analytic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.simultaneous
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
