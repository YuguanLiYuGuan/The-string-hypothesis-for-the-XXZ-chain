import XXZ.Paper93BHNode
import Mathlib.Analysis.Complex.Schwarz

/-! A.3. Local uniformity in the ordered sites at a removable point.
Schwarz applied to one difference gives the original K₁ in the limit. -/
noncomputable section
open Complex Filter Metric
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Site.Node
  Step61.Chart Step65.Det Step65.Station
variable {n m d : ℕ} {P : Formula n}

def oscillation (n : ℕ) : ℝ :=
  (Fintype.card (Word n):ℝ)^2 *
   (2 * Real.exp (210*n+Real.exp (100*n)*radius n^2) / radius n)

theorem across (hr : UnscaledRead P) (hel : Defined P)
    (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    {θ : FcSite n} (ht : ∀ i, ‖θ i‖ ≤ 1/8) (j : Index n)
    {z : ℂ} (hz : z ∈ ball (angle d m) (radius n)) (hne : z ≠ angle d m) :
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (scaled P m θ j z)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (extended P m θ j (angle d m))‖ +
        oscillation n * dist z (angle d m) := by
  let α := angle d m
  let B := Real.exp (210*n+Real.exp (100*n)*radius n^2)
  have hp := radius_pos (show 0 < n by omega)
  have hv (y : ℂ) (hy : ‖y-α‖ ≤ radius n) (hne : y ≠ α) : Eligible P y θ :=
    hel y (Node.pivots hm hn hd hy hne) θ
  rw [←on_regular (hv z (by rw [←dist_eq_norm];exact (mem_ball.mp hz).le) hne)]
  rw [add_comm]
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add_left ?_ _
  rw [←map_sub,oscillation,mul_assoc]
  refine op_le (by positivity) ?_
  intro i l
  let f := fun y => extended P m θ j y i l
  have hf : DiffContOnCl ℂ f (ball α (radius n)) := by
    refine DifferentiableOn.diffContOnCl_ball ?_ subset_rfl
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    by_cases he : y = α
    · subst y; exact (at_node hr hel hm hn hd h0 h1 ht j i l).1.differentiableAt.differentiableWithinAt
    exact (HS.fill_regular (scaled_regular (hv y hy he) m j i l)).differentiableAt.differentiableWithinAt
  have hb (y : ℂ) (hy : y ∈ ball α (radius n)) : ‖f y‖ ≤ B := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf ?_ (subset_closure hy)
    intro x hx
    have hs := mem_sphere.mp (frontier_ball_subset_sphere hx)
    rw [dist_eq_norm] at hs
    have he := sub_ne_zero.mp (norm_pos_iff.mp (hs.symm ▸ hp : 0 < ‖x-α‖))
    unfold f
    rw [on_regular (hv x hs.le he)]
    exact outer_sites ht hm hn hd h0 h1 hs hr (hv x hs.le he) j i l
  have hd' : Set.MapsTo f (ball α (radius n)) (closedBall (f α) (2*B)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb x hx) (hb _ (mem_ball_self hp)))
  have := dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hd' hz
  rw [dist_eq_norm] at this
  exact this

end XXZ.Paper93B.H

