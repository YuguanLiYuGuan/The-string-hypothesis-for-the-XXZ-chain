import StringsIX.OppIXOpenReorder
import AnnalsGibbs.FuseVIIAnalytic

/-! The two physical boundary weights and their first derivatives.
At every displacement the denominator is frozen at the original
observation point. The edge identity in FuseVIIMatrix factors it into
the two normalizations G^L and a length-independent coefficient. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 600000
variable (e : Ends) {M : ℕ} {u : ℂ}

theorem weight_analytic (hu : u.re ≠ 0) (i m : ℕ) (a b : Fin (m+1)) :
    AnalyticAt ℂ (fun v => e.weight v i m a b) u := by
  have ha (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.b g (e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j)
  have hb (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.b g (-e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j).neg
  have hn (g : ℝ) (j : ℕ) : e.b g (e.u u j) ≠ 0 :=
    e.b_ne _ (by rw [e.u_re]; exact hu)
  have hs : AnalyticAt ℂ (fun v => sinh (2*e.u v i + m*e.η)) u := by unfold Ends.u; fun_prop
  have hP : AnalyticAt ℂ (fun v => e.prefactor v i m) u := by
    unfold Ends.prefactor
    refine (((e.r_analytic hu i).mul hs).mul ?_).div ?_ ?_
    · exact Finset.analyticAt_fun_prod _ fun l _ => (ha e.minus (i+l)).mul (ha e.plus (i+l+1))
    · exact Finset.analyticAt_fun_prod _ fun l _ =>
        (e.B_analytic _).comp (e.u_analytic u (i+l)).neg
    exact prod_ne_zero_iff.mpr fun l _ => e.reflected_ne hu (i+l)
  have hO : AnalyticAt ℂ (fun v => e.outer v i m a.val) u := by
    unfold Ends.outer
    exact Finset.analyticAt_fun_prod _ fun l _ =>
      (hb e.plus (i+(m-l))).div (ha e.plus (i+l+1)) (hn e.plus (i+l+1))
  have hI : AnalyticAt ℂ (fun v => e.inner v i m b.val) u := by
    unfold Ends.inner
    exact Finset.analyticAt_fun_prod _ fun l _ =>
      (hb e.minus (i+l)).div (ha e.minus (i+(m-1-l))) (hn e.minus (i+(m-1-l)))
  exact (hP.mul hO).mul hI

def openData (M : ℕ) (u z : ℂ) : Data M M :=
  {e.data M M (M+1) u with a := e.weight (u+z/4) 1 M, b := e.weight (u-z/4) 0 M}

def edgeWeight (M : ℕ) (u : ℂ) (t : Terms M M) (z : ℂ) :=
  (openData e M u z).weight t

theorem edgeWeight_zero (M : ℕ) (u : ℂ) (t : Terms M M) :
    edgeWeight e M u t 0 = (e.data M M (M+1) u).weight t := by
  simp only [edgeWeight,openData,zero_div,add_zero,sub_zero]
  rfl

private theorem edge_scalar {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (v w : ℂ) : AnalyticAt ℂ (fun z => v * a z * b z * w) 0 :=
  ((analyticAt_const.mul ha).mul hb).mul analyticAt_const

theorem edgeWeight_analytic (hu : u.re ≠ 0) (t : Terms M M) :
    AnalyticAt ℂ (edgeWeight e M u t) 0 := by
  obtain ⟨i,j,k,l,q,p⟩ := t
  have h₁ := (weight_analytic e hu 1 M i j).comp_of_eq (x:=(0:ℂ))
    (f:=fun z : ℂ => u+z/4) (by fun_prop) (by simp)
  have h₂ := (weight_analytic e hu 0 M k l).comp_of_eq (x:=(0:ℂ))
    (f:=fun z : ℂ => u-z/4) (by fun_prop) (by simp)
  unfold edgeWeight
  simp only [Data.weight,openData,Ends.data]
  exact edge_scalar h₁ h₂ _ _

theorem edgeWeight_diff (hu : u.re ≠ 0) (t : Terms M M) :
    DifferentiableAt ℂ (edgeWeight e M u t) 0 :=
  (edgeWeight_analytic e hu t).differentiableAt

theorem edgeWeight_bound (M : ℕ) (u : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Terms M M,
      ‖edgeWeight e M u t 0‖ + ‖deriv (edgeWeight e M u t) 0‖ ≤ C := by
  let f (t : Terms M M) := ‖edgeWeight e M u t 0‖ + ‖deriv (edgeWeight e M u t) 0‖
  have hp (t : Terms M M) : 0 ≤ f t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact ⟨∑ t, f t, sum_nonneg (fun t _ => hp t), fun t =>
    single_le_sum (f:=f) (fun i _ => hp i) (mem_univ t)⟩

theorem openData_valid (hη : sinh e.η ≠ 0) (hu : u.re ≠ 0) (M : ℕ) (z : ℂ) :
    (openData e M u z).Valid := by
  refine ⟨hη,?_,hu⟩
  change e.η.re = 0
  simp [Ends.η]

theorem open_normalized (M L : ℕ) (u z : ℂ) :
    (e.edge L u 0 * e.edge L u (M+1))⁻¹ •
      (e.fused L (u+z/4) 1 M * e.fused L (u-z/4) 0 M) =
        shiftedProduct L (openData e M u z) z := by
  have h₁ : e.u (u+z/4) 1 = u+e.η+z/4 := by simp [Ends.u]; ring
  rw [e.product M M M L u,mul_inv,inv_inv,← inv_pow,Ends.fused,Ends.fused,h₁,e.u_zero]
  rfl

theorem open_reorder_at (hη : sinh e.η ≠ 0) (hu : u.re ≠ 0)
    (M L : ℕ) {z : ℂ} (hz : (u-z/4).re ≠ 0) :
    (e.edge L u 0 * e.edge L u (M+1))⁻¹ •
      (e.fused L (u+z/4) 1 M * e.fused L (u-z/4) 0 M) =
        series L e.η u (Spin.scalar M e.η u) (edgeWeight e M u) z := by
  rw [open_normalized]
  exact reorder L (z:=z) (openData_valid e hη hu M z) hz

theorem open_reorder (hη : sinh e.η ≠ 0) (hu : u.re ≠ 0) (M L : ℕ) :
    (fun z => (e.edge L u 0 * e.edge L u (M+1))⁻¹ •
      (e.fused L (u+z/4) 1 M * e.fused L (u-z/4) 0 M)) =ᶠ[𝓝 (0:ℂ)]
        series L e.η u (Spin.scalar M e.η u) (edgeWeight e M u) := by
  have h : ContinuousAt (fun z : ℂ => (u-z/4).re) 0 := by fun_prop
  exact (h.eventually_ne (by simpa using hu)).mono fun _ hz => open_reorder_at e hη hu M L hz

#print axioms XXZ.StringsIX.Resonance.Opp.weight_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_zero
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_bound
#print axioms XXZ.StringsIX.Resonance.Opp.open_normalized
#print axioms XXZ.StringsIX.Resonance.Opp.open_reorder_at
#print axioms XXZ.StringsIX.Resonance.Opp.open_reorder
end XXZ.StringsIX.Resonance.Opp
end
