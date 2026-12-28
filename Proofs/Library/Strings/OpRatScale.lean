import StringsIX.OpRatEdges

/-! For real t ≠ 0 the regular open fusion theorem applies at (i t,t v).
The two passes give t^(-2L). The extra t^(-1) comes only from the
crossing factor of the fused boundary weight. Keep this factor in
the edge as well, so both initial conditions have a finite limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Matrix Complex Finset Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000
variable (e : RatEnds) {t : ℝ}

def scaled (t : ℝ) : Ends := ⟨t,e.plus,e.minus⟩

theorem eta_scale (t : ℝ) : t*I = (e.scaled t).η := mul_comm _ _

theorem u_scale (t : ℝ) (v : ℂ) (j : ℕ) :
    t*e.u v j = (e.scaled t).u (t*v) j := by
  rw [u,Ends.u,mul_add,mul_left_comm (t:ℂ) (j:ℂ) I,e.eta_scale]

theorem ratio_scale (ht : (t:ℂ) ≠ 0) (g : ℝ) :
    Limit.ratio t 1 g * (t:ℂ)⁻¹ = Open.ratio t g := by
  rw [Limit.ratio,Limit.s_ne ht,ofReal_one,mul_one,mul_comm (t:ℂ) I,Open.ratio,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_inv,mul_assoc,mul_right_comm (t:ℂ) _ _,
    mul_inv_cancel₀ ht,one_mul]

theorem bZ_scale (ht : (t:ℂ) ≠ 0) (g : ℝ) (u : ℂ) :
    e.bZ t g u = (e.scaled t).b g (t*u) := by
  rw [bZ,Q.boundary,Limit.c,Limit.s_ne ht,Limit.s_ne ht,e.eta_scale,
    mul_left_comm (2*(g:ℂ)),mul_div_mul_left _ _ (inv_ne_zero ht)]
  rfl

theorem BZ_scale (ht : (t:ℂ) ≠ 0) (u : ℂ) : e.BZ t u = (e.scaled t).B (t*u) := by
  change e.bZ t e.plus u * e.bZ t e.minus u = _
  rw [e.bZ_scale ht,e.bZ_scale ht]
  rfl

theorem rZ_scale (ht : (t:ℂ) ≠ 0) (v : ℂ) (j : ℕ) :
    e.rZ t v j = (e.scaled t).r (t*v) j := by
  simp only [rZ,Ends.r,e.BZ_scale ht,mul_neg,e.u_scale]

theorem coeffZ_scale (ht : (t:ℂ) ≠ 0) (v : ℂ) (j : ℕ) :
    e.coeffZ t v j = (t:ℂ)⁻¹ * (e.scaled t).coeff (t*v) j := by
  rw [coeffZ,Ends.coeff,e.rZ_scale ht,e.BZ_scale ht,mul_neg,Limit.s_ne ht,
    mul_left_comm (t:ℂ) 2,e.u_scale,mul_left_comm _ (t:ℂ)⁻¹,mul_div_assoc]

theorem edgeZ_scale (ht : (t:ℂ) ≠ 0) (L : ℕ) (v : ℂ) (j : ℕ) :
    e.edgeZ t L v j = ((t:ℂ)⁻¹^(2*L)*(t:ℂ)⁻¹) * (e.scaled t).edge L (t*v) j := by
  rw [edgeZ,Ends.edge,e.coeffZ_scale ht,Limit.s_ne ht,e.u_scale,mul_pow]
  ring

theorem lowerZ_scale (ht : (t:ℂ) ≠ 0) (L : ℕ) (v : ℂ) (j : ℕ) :
    e.lowerZ t L v j = (t:ℂ)⁻¹^(2*L) * (e.scaled t).lower L (t*v) j := by
  simp only [lowerZ,Ends.lower,e.BZ_scale ht,Limit.s_ne ht,mul_neg,mul_add,
    mul_left_comm (t:ℂ) 2,e.u_scale,e.eta_scale,mul_pow,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem upperZ_scale (ht : (t:ℂ) ≠ 0) (L : ℕ) (v : ℂ) (j : ℕ) :
    e.upperZ t L v j = (t:ℂ)⁻¹^(2*L) * (e.scaled t).upper L (t*v) j := by
  simp only [upperZ,Ends.upper,e.BZ_scale ht,Limit.s_ne ht,mul_add,
    mul_left_comm (t:ℂ) 2,e.u_scale,e.eta_scale,mul_pow,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem prefactorZ_scale (ht : (t:ℂ) ≠ 0) (v : ℂ) (i m : ℕ) :
    e.prefactorZ t v i m = (t:ℂ)⁻¹ * (e.scaled t).prefactor (t*v) i m := by
  simp only [prefactorZ,Ends.prefactor,e.rZ_scale ht,e.bZ_scale ht,e.BZ_scale ht,
    mul_neg,Limit.s_ne ht,mul_add,mul_left_comm (t:ℂ) 2,mul_left_comm (t:ℂ) (m:ℂ) I,
    e.u_scale,e.eta_scale]
  change _ = (t:ℂ)⁻¹ * ((e.scaled t).r (t*v) i *
    sinh (2*(e.scaled t).u (t*v) i + m*(e.scaled t).η) *
    (∏ l ∈ range m, (e.scaled t).b e.minus ((e.scaled t).u (t*v) (i+l)) *
      (e.scaled t).b e.plus ((e.scaled t).u (t*v) (i+l+1))) /
      ∏ l ∈ range (m+1), (e.scaled t).B (-(e.scaled t).u (t*v) (i+l)))
  ring

theorem weightZ_scale (ht : (t:ℂ) ≠ 0) (v : ℂ) (i m : ℕ) (a b : Fin (m+1)) :
    e.weightZ t v i m a b = (t:ℂ)⁻¹ * (e.scaled t).weight (t*v) i m a b := by
  have ho : e.outerZ t v i m a.val = (e.scaled t).outer (t*v) i m a.val := by
    simp only [outerZ,Ends.outer,e.bZ_scale ht,mul_neg,e.u_scale]
    rfl
  have hi : e.innerZ t v i m b.val = (e.scaled t).inner (t*v) i m b.val := by
    simp only [innerZ,Ends.inner,e.bZ_scale ht,mul_neg,e.u_scale]
    rfl
  simp only [weightZ,Ends.weight,e.prefactorZ_scale ht,ho,hi,mul_assoc]

theorem fusedZ_scale (ht : (t:ℂ) ≠ 0) (L : ℕ) (v : ℂ) (i m : ℕ) :
    e.fusedZ t L v i m = ((t:ℂ)⁻¹^(2*L)*(t:ℂ)⁻¹) • (e.scaled t).fused L (t*v) i m := by
  rw [fusedZ,transferZ_scale L ht,e.u_scale,e.eta_scale,Ends.fused,← smul_smul]
  simp only [Reorder.transfer,smul_sum,e.weightZ_scale ht,smul_smul]

theorem basicZ_scale (ht : (t:ℂ) ≠ 0) (L : ℕ) (v : ℂ) :
    e.basicZ t L v = (t:ℂ)⁻¹^(2*L) • (e.scaled t).basic L (t*v) := by
  rw [basicZ,op_full_scale ht,List.length_finRange,ratio_scale ht,ratio_scale ht,e.eta_scale,spin_smul]
  rfl

#print axioms weightZ_scale
#print axioms edgeZ_scale
#print axioms lowerZ_scale
#print axioms upperZ_scale
#print axioms fusedZ_scale
#print axioms basicZ_scale
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
