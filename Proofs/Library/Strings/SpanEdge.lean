import StringsIX.SpanWeights
/-! Finite dimensional boundary dependence of the telescoping
normalization of the fused transfers. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}

theorem span_B (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) (σ : ℂ) :
    Jet c.b (fun (_ : ℕ) x z => (c.setB x).B (γ z).1 (σ*c.u (γ z) j)) := by
  refine Jet.affine (fun _ x =>
    (((c.setB x).a_B ((analyticAt_const (v:=σ)).mul (c.a_u j))).comp_of_eq hg h0).differentiableAt) ?_
  intro _ x z
  dsimp only [B,setB,Q.ends,Q.boundary,eta]
  simp only [ofReal_zero,ofReal_one]
  ring

theorem span_reflected (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun (_ : ℕ) x z => ((c.setB x).B (γ z).1 (-c.u (γ z) j))⁻¹) := by
  apply Jet.simple (f:=fun x z => (c.setB x).B (γ z).1 (-c.u (γ z) j))
  · exact (c.span_B hg h0 j (-1)).congr fun _ x z => by rw [neg_one_mul]
  intro x
  rw [h0]
  exact (c.setB x).B_neg_ne j

theorem span_R (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun (_ : ℕ) x z => (c.setB x).R (γ z) j) := by
  induction j with
  | zero => simpa only [R,Finset.range_zero,Finset.prod_empty] using
      (Jet.const (b:=c.b) (fun _ : ℕ => (1:ℂ)))
  | succ j ih =>
    apply (ih.mul ((c.span_B hg h0 j 1).mul (c.span_reflected hg h0 j))).congr
    intro _ x z
    rw [one_mul,R,R,Finset.prod_range_succ,div_eq_mul_inv]
    rfl

theorem h_scaled (j L : ℕ) (x : ℝ) (z : ℂ × ℂ) :
    (c.probe a L x).h z j = (c.probe a 0 x).h z j * c.sitePow j L z := by
  cases he : c.per <;>
    dsimp only [h,probe,setB,withLength,sitePow] <;>
    simp only [he,Bool.false_eq_true,ite_false,ite_true,mul_zero,pow_zero,mul_one,R,B,u,eta]

theorem span_h (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun L x z => (c.probe a L x).h (γ z) j) := by
  have htop : Jet c.b (fun (_ : ℕ) x z => (c.probe a 0 x).h (γ z) j) := by
    cases hp : c.per
    · have hw := Jet.independent (b:=c.b) (fun (_ : ℕ) (z : ℂ) => sinh (2*c.u (γ z) j))
        (fun _ => by have hu := ((c.a_u j).comp_of_eq hg h0).differentiableAt
                     change DifferentiableAt ℂ (fun z => c.u (γ z) j) 0 at hu
                     fun_prop)
      apply (((c.span_R hg h0 j).mul hw).mul (c.span_reflected hg h0 j)).congr
      intro _ x z
      dsimp only [h,probe,setB,withLength]
      simp only [hp,Bool.false_eq_true,ite_false,mul_zero,pow_zero,mul_one,div_eq_mul_inv]
      rfl
    have hd : DifferentiableAt ℝ (fun x => (Q.twist x ^ j)⁻¹) c.b := by
      apply DifferentiableAt.inv
      · unfold Q.twist
        fun_prop
      exact pow_ne_zero _ (exp_ne_zero _)
    apply (Jet.boundary (I:=ℕ) hd).congr
    intro _ x z
    dsimp only [h,probe,setB,withLength]
    simp only [hp,ite_true,pow_zero,mul_one]
  have hu := ((c.a_u j).comp_of_eq hg h0).differentiableAt
  change DifferentiableAt ℂ (fun z => c.u (γ z) j) 0 at hu
  apply (htop.mul (Jet.independent (fun L z => c.sitePow j L (γ z))
    (fun _ => by unfold sitePow; fun_prop))).congr
  exact fun L x z => (c.h_scaled a j L x (γ z)).symm

theorem span_h_inv (hg : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0) (j : ℕ) :
    Jet c.b (fun L x z => ((c.probe a L x).h (γ z) j)⁻¹) := by
  refine (c.span_h a hg h0 j).scaled_inv ?_ 0 (fun L => c.sitePow j L (γ 0))
    (fun L x => c.h_scaled a j L x _)
  intro L x
  rw [h0]
  exact (c.probe a L x).h_ne j

#print axioms span_R
#print axioms span_h
#print axioms span_h_inv
end XXZ.StringsIX.Resonance.Model
end
