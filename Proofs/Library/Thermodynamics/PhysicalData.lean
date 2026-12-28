import XXZ.PhaseFourPhysical
import XXZ.PhaseFourGAngleWindowBranches

/-! The rate for the meromorphic determinant is the arithmetic mean
of the actual normalized log determinants, with their multiplicities. -/
noncomputable section
open Filter Polynomial Matrix Complex Finset
open scoped Topology
namespace XXZ.Step65.Physical
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det Ray Arithmetic
variable {n : ℕ} {α : ℂ} {a : ℝ}

namespace Data
open Step70.Angles
variable (s : Data n a)

theorem homogeneous (i : Word n) :
    site n (cosh (atAngle a)) (s.w i) = X^(2*n) :=
  EvalAt.homogeneous (s.coordinates i) ((real_frame s.frame (Ray.parameter a).symm).2 i).ne

theorem nonzero (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (i : Word n) :
    (B (s.w i)).det ≠ 0 :=
  EvalAt.unit (s.coordinates i) ((real_frame s.frame (Ray.parameter a).symm).2 i).ne
    (pivots n ha hi).sinh_ne

def jac (i : Word n) := (J (cosh (atAngle a)) (s.w i)).det

theorem product (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    Jvalue n a = ∏ i, s.jac i := by
  classical
  have hp := pivots n ha hi
  have hm : AtCenter (atAngle a) jdet (Classical.choose (Classical.choose_spec hp.operators)) :=
    (Classical.choose_spec (Classical.choose_spec hp.operators)).2
  rw [Jvalue,dite_eq_left hp]
  apply by_columns ((real_frame s.frame (Ray.parameter a).symm).1.self_of_nhds.ne_zero)
  exact fun i => eval_j hm (EvalAt.jacobian (s.coordinates i))

theorem unit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (i : Word n) :
    s.jac i ≠ 0 := by
  have h := regular_ne n ha hi
  rw [s.product ha hi] at h
  exact prod_ne_zero_iff.mp h i (mem_univ _)

def logRate (i : Word n) := Real.log ‖s.jac i‖ / (n:ℝ)^2

theorem mean (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    Jnorm n a = branchMean s.logRate := by
  rw [Jnorm,s.product ha hi,norm_prod,Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (s.unit ha hi i)),
    branchMean,Near.W,show (Fintype.card (Word n):ℝ) = dimR n from
      congrArg (Nat.cast : ℕ → ℝ) (sector_card (2*n) n)]
  simp only [logRate,← Finset.sum_div]
  ring

end Data
end XXZ.Step65.Physical
end
