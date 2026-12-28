import StringsIX.OppIXCutSite
import StringsIX.CoreJoin

/-! Operator norm of one differentiated site. The bound for the
uncentered derivative is independent of the length and position.
The coefficient d is arbitrary. Its contribution to the centered
term is exactly -d times the original pass, including at length one. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Product
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 620000
variable {M m n : ℕ} {η u G : ℂ} {r : Bool} {C : ℝ}

theorem norm_transport (h : m=n) (A : Physical m) : ‖transport h A‖ = ‖A‖ := by
  subst n
  rfl

theorem norm_atCut (r : Bool) (x : Fin n) (A : Physical x.val) (B : Physical 1)
    (Y : Physical (n-x.val-1)) :
    ‖atCut r x A B Y‖ ≤ ‖A‖ * ‖B‖ * ‖Y‖ := by
  rw [atCut,norm_transport]
  exact (Model.norm_join _ _ _).trans
    (mul_le_mul_of_nonneg_right (Model.norm_join _ _ _) (norm_nonneg _))

def siteBound (M : ℕ) (η u G : ℂ) (r : Bool) (C : ℝ) :=
  C * (∑ a, ∑ b, ‖Opp.error M 1 η u G 0 (Product.order r 1) b a‖) * C

theorem siteBound_nonneg (M : ℕ) (η u G : ℂ) (r : Bool) (C : ℝ) :
    0 ≤ siteBound M η u G r C := by
  rw [siteBound,mul_right_comm,← sq]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)

theorem site_raw_bound
    (h : ∀ n i j, ‖P M n η u G 0 r i j‖ ≤ C)
    (n : ℕ) (i j : DoubleIndex M M) (x : Fin n) :
    ‖site M n η u G 0 r i j x‖ ≤ siteBound M η u G r C := by
  have hC := (norm_nonneg _).trans (h n i j)
  rw [site]
  simp only [siteBound,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  exact (norm_atCut _ _ _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (h x.val a j) (norm_nonneg _))
    (h (n-x.val-1) i b) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))

theorem site_bound
    (h : ∀ n i j, ‖P M n η u G 0 r i j‖ ≤ C)
    (n : ℕ) (d : ℂ) (i j : DoubleIndex M M) (x : Fin n) :
    ‖site M n η u G d r i j x‖ ≤ siteBound M η u G r C + ‖d‖*C := by
  rw [site_center]
  refine (norm_sub_le _ _).trans (add_le_add (site_raw_bound h n i j x) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h n i j) (norm_nonneg _)

theorem uniform_site_bound (h : ∀ n i j, ‖P M n η u G 0 r i j‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n d i j x, ‖site M n η u G d r i j x‖ ≤ K + ‖d‖*C :=
  ⟨_,siteBound_nonneg M η u G r C,site_bound h⟩

#print axioms XXZ.StringsIX.Resonance.Opp.norm_transport
#print axioms XXZ.StringsIX.Resonance.Opp.norm_atCut
#print axioms XXZ.StringsIX.Resonance.Opp.site_raw_bound
#print axioms XXZ.StringsIX.Resonance.Opp.site_bound
#print axioms XXZ.StringsIX.Resonance.Opp.uniform_site_bound
end XXZ.StringsIX.Resonance.Opp
end
