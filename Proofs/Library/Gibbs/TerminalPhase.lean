import AnnalsGibbs.TerminalPass

/-! At (M+2)α = qπ the two diagonal weights are signs times sinh v.
Their products depend only on the number of sites with the chosen spin.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset Complex
open scoped Real
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 800000

variable {M n q : ℕ} {α : ℝ}

theorem S_root (ha : (M+2:ℝ)*α = q*π) (v : ℂ) :
    S (anisotropy α) v (M+2) = (-1:ℂ)^q * sinh v := by
  have h : ((M+2:ℕ):ℂ)*anisotropy α = ((q*π:ℝ):ℂ)*I := by
    rw [← ha]
    unfold anisotropy
    push_cast
    ring
  rw [S,h,sinh_add,cosh_mul_I,sinh_mul_I,←ofReal_cos,←ofReal_sin,
    Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
  push_cast
  ring

theorem p_root (ha : (M+2:ℝ)*α = q*π) : p (anisotropy α) (M+2) = 0 := by
  have h : ((M+2:ℕ):ℝ)*α = q*π := by push_cast; exact ha
  rw [p_value,h,Real.sin_nat_mul_pi]
  simp

theorem scalar_root (ha : (M+2:ℝ)*α = q*π) (v : ℂ) :
    scalar (M+1) (anisotropy α) v = (-1:ℂ)^q * sinh v ^ 2 := by
  rw [Step61.Site.Fusion.Spin.scalar,S_root ha]
  ring

theorem norm_scalar_root (ha : (M+2:ℝ)*α = q*π) (v : ℂ) :
    ‖scalar (M+1) (anisotropy α) v‖ = ‖sinh v‖^2 := by
  simp [scalar_root ha,norm_pow]

def sign (q : ℕ) (e : Bool) (y : Bits n) : ℂ :=
  ((-1:ℂ)^q)^((univ.filter fun i => e = y i).card)

theorem sign_norm (q : ℕ) (e : Bool) (y : Bits n) : ‖sign q e y‖ = 1 := by
  simp [sign,norm_pow]

theorem weight_root (ha : (M+2:ℝ)*α = q*π) (v : ℂ) (e : Bool) (y : Bits n) :
    weight M (anisotropy α) v e y = sign q e y * sinh v ^ n := by
  have he (i : Fin n) : factor M (anisotropy α) v e (y i) =
      (if e=y i then (-1:ℂ)^q else 1) * sinh v := by
    rw [factor,S_root ha]
    split <;> simp
  simp only [weight,he,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin]
  rw [← Finset.prod_filter,Finset.prod_const]
  rfl

#print axioms S_root
#print axioms p_root
#print axioms scalar_root
#print axioms norm_scalar_root
#print axioms sign_norm
#print axioms weight_root
end XXZ.AnnalsGibbs.Terminal
end
