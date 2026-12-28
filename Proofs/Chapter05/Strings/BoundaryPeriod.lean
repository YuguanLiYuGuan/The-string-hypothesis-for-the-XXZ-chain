import StringsIX.BoundaryProduct

/-! Exact difference of the two open transfer coefficients (periodprod). -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Complex Finset Terminal AnnalsGibbs
open scoped Real
set_option maxHeartbeats 900000
variable {s p : ℕ}

def field (η : ℂ) (g : ℝ) : ℂ := -2*g/sinh η

theorem ends_product (s : ℕ) (η w : ℂ) (g h : ℝ) :
    (∏ i ∈ range s, Q.ends sinh cosh η g h (w/2+i*η)) =
      prodB s η w (field η g)*prodB s η w (field η h) ∧
    (∏ i ∈ range s, Q.ends sinh cosh η g h (-(w/2+i*η))) =
      prodB s η w (-field η g)*prodB s η w (-field η h) := by
  constructor <;> unfold prodB <;> rw [← prod_mul_distrib] <;>
    apply prod_congr rfl <;> intro i hi <;>
    simp only [Q.ends,Q.boundary,b,field,cosh_neg,sinh_neg] <;> ring

theorem phase (hs : 0 < s) (p : ℕ) (w : ℂ) :
    exp (-(s:ℂ)*w - s*(s-1:ℂ)*angle p s) * (exp (s*w)^2-1) =
    (-1:ℂ)^(p*(s-1)) * (exp (s*w) - exp (-(s:ℂ)*w)) := by
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have he : -((s:ℂ)*(s-1:ℂ)*angle p s) = ((↑(p*(s-1)):ℂ)*(-(π*I))) := by
    rw [angle,Nat.cast_mul,Nat.cast_sub hs,Nat.cast_one]
    field_simp
  rw [sub_eq_add_neg,exp_add,he,exp_nat_mul,exp_neg,exp_pi_mul_I,inv_neg,inv_one,
      neg_mul,exp_neg]
  have h0 := exp_ne_zero (s*w)
  field_simp
  <;> ring

theorem periodprod (hs : 0 < s) (hp : p.Coprime s) (w : ℂ) (g h : ℝ) :
    let η := angle p s
    let t := field η g
    let v := field η h
    (∏ i ∈ range s, Q.ends sinh cosh η g h (w/2+i*η)) -
      (∏ i ∈ range s, Q.ends sinh cosh η g h (-(w/2+i*η))) =
    (-1:ℂ)^(p*(s-1)) * (coeff t v ^ s - coeff (-t) (-v) ^ s)
      * (exp (s*w) - exp (-(s:ℂ)*w)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := ends_product s (angle p s) w g h
  rw [h₁,h₂,diff hs (primitive hs hp),mul_right_comm,phase hs p w,mul_right_comm]

#print axioms phase
#print axioms ends_product
#print axioms periodprod
end XXZ.StringsIX.Boundary
end
