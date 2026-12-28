import StringsIX.SpinImpNorm
import StringsIX.SpinImpAnalytic

/-! Uniform dependence of the local perturbation on rapidity.
Both its norm and the distance between two perturbations are
independent of the number of interior spins. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
open scoped Matrix.Norms.Operator in
theorem generator_continuous (R : ℕ) (W : Q.Weights) {y : ℂ} (hy : Good W (m+1) y) :
    ContinuousAt (fun t => J (R:=R) (d:=m+1) W t -
      extend (Fin (m+1)) (ordinaryJ W)) y :=
  ((generator_analytic R W hy).sub (analyticAt_const
    (v:=extend (Fin (m+1)) (ordinaryJ (R:=R) W)))).continuousAt

open scoped Matrix.Norms.L2Operator

theorem norm_change (W : Q.Weights) (R d : ℕ) (x y : ℂ) :
    ‖localV W R d x - localV W R d y‖ =
    ‖perturbation (d:=d) W x - perturbation (d:=d) W y‖ := by
  let A := copies (Edge d) (Spins R)
  let e := splitSites R d
  rw [as_blocks,as_blocks]
  change ‖(A (perturbation W x) - A (perturbation W y)).submatrix e e‖ = _
  rw [norm_rename,←map_sub]
  exact norm_extend (D:=Spins R) _

theorem same_distance (W : Q.Weights) (R S d : ℕ) (x y : ℂ) :
    dist (localV W R d x) (localV W R d y) = dist (localV W S d x) (localV W S d y) := by
  rw [dist_eq_norm,dist_eq_norm,norm_change,norm_change]

variable {K : Set ℂ}
theorem perturbation_continuous (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hg : ∀ y ∈ K, Good W (m+1) y) (R : ℕ) :
    ContinuousOn (localV W R (m+1)) K := by
  have hc : ContinuousOn (fun y => J (R:=R+2) (d:=m+1) W y -
      extend (Fin (m+1)) (ordinaryJ W)) K := by
    intro y hy
    exact (generator_continuous (R+2) W (hg y hy)).continuousWithinAt
  exact hc.congr fun y hy => (difference hW hw (hg y hy) R).symm

theorem compact_bound (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) y, y ∈ K →
      ‖J (R:=R+2) W y - extend (Fin (m+1)) (ordinaryJ W)‖ ≤ C := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (perturbation_continuous hW hw hg 0)
  refine ⟨max C 0,le_max_right _ _,fun R y hy => ?_⟩
  rw [norm_difference hW hw (hg y hy),←local_norm W 0]
  exact (hC y hy).trans (le_max_left _ _)

theorem compact_uniform (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R : ℕ) x, x ∈ K → ∀ y, y ∈ K → dist x y < δ →
      dist (localV W R (m+1) x) (localV W R (m+1) y) < ε := by
  have hu := hk.uniformContinuousOn_of_continuous (perturbation_continuous hW hw hg 0)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun R x hx y hy hxy => ?_⟩
  rw [same_distance W R 0]
  exact h x hx y hy hxy

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.norm_change
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.same_distance
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.perturbation_continuous
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.compact_bound
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.compact_uniform
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
