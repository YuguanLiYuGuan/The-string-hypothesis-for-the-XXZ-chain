import StringsIX.SpanTransfer
/-! Boundary dependence of the two TQ coefficients. The lower coefficient
at length L factors through length zero with a scalar independent of both
boundaries, including before taking the first derivative. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}


theorem upper_affine (j : ℕ) (x : ℝ) (z : ℂ × ℂ) :
    (c.setB x).upper z j = (c.setB 0).upper z j +
      x*((c.setB 1).upper z j - (c.setB 0).upper z j) := by
  cases h : c.per <;>
    dsimp only [upper,setB] <;>
    simp only [h,Bool.false_eq_true,ite_false,ite_true,B,u,eta,Q.ends,Q.boundary,
      ofReal_zero,ofReal_one] <;> ring

theorem lower_affine (hp : c.per = false) (j : ℕ) (x : ℝ) (z : ℂ × ℂ) :
    (c.setB x).lower z j = (c.setB 0).lower z j +
      x*((c.setB 1).lower z j - (c.setB 0).lower z j) := by
  dsimp only [lower,setB] <;>
    simp only [hp,Bool.false_eq_true,ite_false,B,u,eta,Q.ends,Q.boundary,
    ofReal_zero,ofReal_one]
  ring

theorem lower_exp (hp : c.per) (j : ℕ) (x : ℝ) (z : ℂ × ℂ) :
    (c.setB x).lower z j = (c.setB 0).lower z j +
      ((1-exp (-I*x))/2)*((c.setB Real.pi).lower z j - (c.setB 0).lower z j) := by
  have e : Q.twist Real.pi = -1 := by
    rw [Q.twist,neg_mul,mul_comm,exp_neg,exp_pi_mul_I,inv_neg,inv_one]
  have e0 : Q.twist 0 = 1 := by simp [Q.twist]
  dsimp only [lower,setB] <;>
    simp only [hp,ite_true,e,e0,u,eta]
  rw [Q.twist]
  ring

theorem span_upper (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun L x z => (c.probe a L x).upper (γ z) j) :=
  Jet.affine (fun L x => (((c.probe a L x).a_upper j).comp_of_eq hg h0).differentiableAt)
    (fun L x z => (c.withLength a L).upper_affine j x (γ z))

theorem span_lower (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun L x z => (c.probe a L x).lower (γ z) j) := by
  have hd (L : ℕ) (x : ℝ) :
      DifferentiableAt ℂ (fun z => (c.probe a L x).lower (γ z) j) 0 :=
    (((c.probe a L x).a_lower j).comp_of_eq hg h0).differentiableAt
  cases hp : c.per
  · exact Jet.affine hd fun L x z => (c.withLength a L).lower_affine hp j x (γ z)
  exact Jet.phase hd fun L x z => (c.withLength a L).lower_exp hp j x (γ z)

def sitePow (j L : ℕ) (z : ℂ × ℂ) :=
  sinh (c.u z j) ^ (if c.per then L else 2*L)

theorem lower_scaled (j L : ℕ) (x : ℝ) (z : ℂ × ℂ) :
    (c.probe a L x).lower z j = (c.probe a 0 x).lower z j * c.sitePow j L z := by
  cases h : c.per <;>
    dsimp only [lower,probe,setB,withLength,sitePow] <;>
    simp only [h,Bool.false_eq_true,ite_false,ite_true,
      B,u,eta,mul_zero,pow_zero] <;> ring

theorem span_lower_inv (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun L x z => ((c.probe a L x).lower (γ z) j)⁻¹) := by
  refine (c.span_lower a hg h0 j).scaled_inv ?_ 0 (fun L => c.sitePow j L (γ 0))
    (fun L x => c.lower_scaled a j L x _)
  intro L x
  rw [h0]
  exact (c.probe a L x).lower_ne j

#print axioms span_upper
#print axioms span_lower
#print axioms span_lower_inv
end XXZ.StringsIX.Resonance.Model
end
