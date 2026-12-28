import StringsIX.ZeroIXMoment
import StringsIX.ZeroIXLog
import StringsIX.ZeroIXBonds
import StringsIX.ZeroIXBound

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

def partition (R : ℕ) (z Δ : ℝ) (x : ℂ) (U : Finset (Fin R)) :=
  evaluate R z (x • part Δ U)

theorem partition_diff (z Δ : ℝ) (U : Finset (Fin R)) :
    Differentiable ℂ (fun x => partition R z Δ x U) := by
  simpa only [zero_add,partition] using eval_diff z 0 (part Δ U)

theorem splits (z Δ : ℝ) (x : ℂ) (U V : Finset (Fin R))
    (hd : Disjoint U V) (hv : Disjoint (U.biUnion (touching sites)) V) :
    partition R z Δ x (U ∪ V) = partition R z Δ x U * partition R z Δ x V := by
  have hh : part Δ (U ∪ V) = part Δ U + part Δ V := sum_union hd
  have hc : Commute (x • part Δ U) (x • part Δ V) :=
    ((commute Δ hd hv).smul_left x).smul_right x
  unfold partition evaluate
  rw [hh,smul_add,Matrix.exp_add_of_commute _ _ hc]
  exact independent z (time_support Δ U x Subset.rfl) (time_support Δ V x (distant hd hv))

theorem small (z Δ : ℝ) (x : ℂ) (hx : ‖x‖ < radius) (A : Finset (Fin R)) :
    ‖diff (partition R z Δ x) A ∅‖ ≤ (1/16:ℝ)^A.card := by
  have he : moment (evaluate R z) (unitTerm (R:=R) Δ) x 0 = partition R z Δ x := by
    funext S
    rw [moment,zero_add]
    rfl
  have hh := bound (φ:=evaluate R z) (v:=unitTerm (R:=R) Δ) (eval_diff z) (eval_bound z)
    (unitTerm_norm Δ) hx A 0
  rwa [he,norm_zero,Real.exp_zero,mul_one] at hh

theorem controls (z Δ : ℝ) (x : ℂ) (hx : x ∈ ball (0:ℂ) radius) :
    Control (touching sites) (partition R z Δ x) :=
  ⟨by simp [partition,part,eval_zero],degree,splits z Δ x,small z Δ x (mem_ball_zero_iff.mp hx)⟩

theorem analytic_log (R : ℕ) (z Δ : ℝ) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 radius) ∧
    ∀ x ∈ ball (0:ℂ) radius, Complex.exp (g x) = partition R z Δ x univ ∧ ‖g x‖ ≤ R := by
  have h₀ (B : Finset (Fin R)) : partition R z Δ 0 B = 1 := by
    simp [partition,eval_zero]
  simpa only [card_univ,Fintype.card_fin] using
    disk_log radius_pos (controls z Δ) h₀ (partition_diff z Δ) univ

#print axioms analytic_log
end XXZ.StringsIX.FiniteDifference
end
