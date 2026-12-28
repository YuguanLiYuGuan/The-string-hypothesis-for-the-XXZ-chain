import AnnalsGibbs.DVIIIExchange
import AnnalsGibbs.DVIIIRatRLL
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Reading edition, Appendix A. Simultaneous translation of both arguments
fixes their difference. In the second argument, it suffices to avoid a
countable set of real translations in order to use the earlier RLL identity. -/
noncomputable section
namespace XXZ.Reading.RLL
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open AnnalsGibbs.Product
open AnnalsGibbs.Q.Generic.ABA.Limit (s s_ne s_analytic s_zero s_I)
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w z : ℂ}

variable {X : Type} [TopologicalSpace X]

theorem continuous_liftA (N : ℕ) {A : X → Local M} (ha : Continuous A) :
    Continuous (fun x => liftA N (A x)) := by
  apply continuous_matrix
  intro i j
  simp only [liftA, Matrix.of_apply]
  split
  · exact ha.matrix_elem _ _
  · exact continuous_const

theorem continuous_liftB (M : ℕ) {B : X → Local N} (hb : Continuous B) :
    Continuous (fun x => liftB M (B x)) := by
  apply continuous_matrix
  intro i j
  simp only [liftB, Matrix.of_apply]
  split
  · exact hb.matrix_elem _ _
  · exact continuous_const

theorem continuous_liftR {R : X → PairMatrix M N} (hr : Continuous R) :
    Continuous (fun x => liftR (R x)) := by
  apply continuous_matrix
  intro i j
  simp only [liftR, Matrix.of_apply]
  split
  · exact hr.matrix_elem _ _
  · exact continuous_const

theorem hyperbolic (M N : ℕ) (v w : ℂ) (hs : sinh η ≠ 0) :
    liftR (matrix M N η (v-w)) * liftA N (L M η v) * liftB M (L N η w) =
      liftB M (L N η w) * liftA N (L M η v) * liftR (matrix M N η (v-w)) := by
  let R := liftR (matrix M N η (v-w))
  let A := fun t : ℝ => liftA N (L M η (v+t))
  let B := fun t : ℝ => liftB M (L N η (w+t))
  have ha : Continuous A := continuous_liftA N (continuous_matrix fun i j =>
    Spin.L_continuous continuous_const (continuous_const.add continuous_ofReal) i j)
  have hb : Continuous B := continuous_liftB M (continuous_matrix fun i j =>
    Spin.L_continuous continuous_const (continuous_const.add continuous_ofReal) i j)
  let bad := fun k : ℕ => -(w + k*η).re
  have he : Set.EqOn (fun t => R * A t * B t) (fun t => B t * A t * R)
      (Set.range bad)ᶜ := by
    intro t ht
    have hw : Sine.Shifts η (w+t) := by
      intro k
      apply sinh_off
      rw [add_right_comm, add_re, ofReal_re]
      intro e
      exact ht ⟨k, (neg_eq_of_add_eq_zero_right e)⟩
    have h := Sine.lift_exchange M N (v:=v+t) hs hw
    rw [add_sub_add_right_eq_sub] at h
    exact h
  have h := he.closure ((continuous_const.mul ha).mul hb) ((hb.mul ha).mul continuous_const)
    ((Set.countable_range bad).dense_compl ℝ 0)
  simpa only [R, A, B, ofReal_zero, add_zero] using h

#print axioms continuous_liftA
#print axioms continuous_liftB
#print axioms continuous_liftR
#print axioms hyperbolic
end XXZ.Reading.RLL
end
