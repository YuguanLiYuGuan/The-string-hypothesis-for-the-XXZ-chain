import StringsIX.ReturnIXWeights

/-! Keep both physical fields fixed while the ratios in their boundary
matrices vary with the angle. Evaluate the coefficients at the displaced
spectral point and continue them across the physical arc. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open Finset

def movingSite (j : ℕ) (κ : ℂ) := c.u (κ,-κ) j

def movingLeg (g : ℝ) (r : Bool) (j : ℕ) (κ : ℂ) :=
  Q.boundary sinh cosh (c.eta κ) g
    (if r then -c.movingSite j κ else c.movingSite j κ)

def movingPref (κ : ℂ) :=
  sinh (2*c.movingSite 0 κ + c.s*c.eta κ) *
    (∏ l ∈ range c.s, c.movingLeg c.d false l κ * c.movingLeg c.b false (l+1) κ) /
    ∏ l ∈ range (c.s+1), c.movingLeg c.b true l κ * c.movingLeg c.d true l κ

def movingOuter (i : c.Height) (κ : ℂ) :=
  ∏ l ∈ range i.val, c.movingLeg c.b true (c.s-l) κ / c.movingLeg c.b false (l+1) κ

def movingInner (j : c.Height) (κ : ℂ) :=
  ∏ l ∈ range j.val, c.movingLeg c.d true l κ / c.movingLeg c.d false (c.s-1-l) κ

def movingWeight (i j : c.Height) (κ : ℂ) :=
  c.movingPref κ * c.movingOuter i κ * c.movingInner j κ

theorem movingSite_arc (r : ℝ) (j : ℕ) :
    c.movingSite j (c.arc r) = (c.ends r).u (c.x (-c.arc r)) j :=
  c.u_at r (-c.arc r) j

theorem movingLeg_arc (r g : ℝ) (b : Bool) (j : ℕ) :
    c.movingLeg g b j (c.arc r) = (c.ends r).b g
      (if b then -(c.ends r).u (c.x (-c.arc r)) j else (c.ends r).u (c.x (-c.arc r)) j) := by
  rw [movingLeg,c.movingSite_arc,c.eta_arc]; rfl

theorem movingLeg_zero (g : ℝ) (b : Bool) (j : ℕ) :
    c.movingLeg g b j 0 = c.leg g b j := by
  have h := c.movingLeg_arc c.t g b j
  rw [arc_zero,neg_zero,x0] at h
  exact h

theorem movingLeg_ne (g : ℝ) (b : Bool) (j : ℕ) : c.movingLeg g b j 0 ≠ 0 :=
  (c.movingLeg_zero g b j).symm ▸ c.leg_ne g b j

theorem movingWeight_arc (r : ℝ) (i j : c.Height) :
    c.movingWeight i j (c.arc r) = (c.ends r).weight (c.x (-c.arc r)) 0 c.s i j := by
  simp only [movingWeight,movingPref,movingOuter,movingInner,c.movingSite_arc,
    c.movingLeg_arc,c.eta_arc,Ends.weight,Ends.prefactor,Ends.outer,Ends.inner,
    zero_add,show (c.ends r).r (c.x (-c.arc r)) 0 = 1 by simp [Ends.r],one_mul,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem movingWeight_zero (i j : c.Height) :
    c.movingWeight i j 0 = c.ends₀.weight c.v₀ 0 c.s i j := by
  have h := c.movingWeight_arc c.t i j
  rw [arc_zero,neg_zero,x0] at h
  exact h

theorem a_movingSite (j : ℕ) : AnalyticAt ℂ (c.movingSite j) 0 :=
  (c.a_u j).comp_of_eq (f:=fun κ : ℂ => (κ,-κ)) (by fun_prop) (by simp)

theorem a_movingLeg (g : ℝ) (b : Bool) (j : ℕ) : AnalyticAt ℂ (c.movingLeg g b j) 0 := by
  have hn : sinh (c.eta 0) ≠ 0 := by rw [eta_zero]; exact c.hn
  have hu : AnalyticAt ℂ (fun κ => if b then -c.movingSite j κ else c.movingSite j κ) 0 := by
    cases b
    · exact c.a_movingSite j
    exact (c.a_movingSite j).neg
  have hd : AnalyticAt ℂ (fun κ => sinh (c.eta κ)) 0 := by unfold eta; fun_prop
  let f := fun κ => if b then -c.movingSite j κ else c.movingSite j κ
  have hf : AnalyticAt ℂ f 0 := hu
  have h1 : AnalyticAt ℂ (fun κ => cosh (f κ)) 0 := by fun_prop
  have h2 : AnalyticAt ℂ (fun κ => 2*(g:ℂ)*sinh (f κ)) 0 := by fun_prop
  exact h1.sub (h2.div hd hn)

theorem a_movingPref : AnalyticAt ℂ c.movingPref 0 := by
  have hu := c.a_movingSite 0
  have he := c.a_eta
  have hs : AnalyticAt ℂ (fun κ => sinh (2*c.movingSite 0 κ + c.s*c.eta κ)) 0 := by fun_prop
  unfold movingPref
  apply AnalyticAt.div
  · exact hs.mul (Finset.analyticAt_fun_prod _ fun l _ =>
      (c.a_movingLeg c.d false l).mul (c.a_movingLeg c.b false (l+1)))
  · exact Finset.analyticAt_fun_prod _ fun l _ =>
      (c.a_movingLeg c.b true l).mul (c.a_movingLeg c.d true l)
  exact Finset.prod_ne_zero_iff.mpr fun l _ =>
    mul_ne_zero (c.movingLeg_ne c.b true l) (c.movingLeg_ne c.d true l)

theorem a_movingWeight (i j : c.Height) : AnalyticAt ℂ (c.movingWeight i j) 0 := by
  have ho : AnalyticAt ℂ (c.movingOuter i) 0 := by
    unfold movingOuter
    exact Finset.analyticAt_fun_prod _ fun l _ => (c.a_movingLeg c.b true (c.s-l)).div
      (c.a_movingLeg c.b false (l+1)) (c.movingLeg_ne c.b false (l+1))
  have hi : AnalyticAt ℂ (c.movingInner j) 0 := by
    unfold movingInner
    exact Finset.analyticAt_fun_prod _ fun l _ => (c.a_movingLeg c.d true l).div
      (c.a_movingLeg c.d false (c.s-1-l)) (c.movingLeg_ne c.d false (c.s-1-l))
  exact (c.a_movingPref.mul ho).mul hi

#print axioms XXZ.StringsIX.Resonance.Model.movingWeight_arc
#print axioms XXZ.StringsIX.Resonance.Model.movingWeight_zero
#print axioms XXZ.StringsIX.Resonance.Model.a_movingWeight
end XXZ.StringsIX.Resonance.Model
end
