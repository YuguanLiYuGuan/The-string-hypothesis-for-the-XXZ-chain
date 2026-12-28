import XXZ.PhaseFourSiteStripCross
import XXZ.PhaseFourSiteLightAngles

/-! Each evaluation of the Baxter expression is periodic under
u ↦ u+πi. This also applies at zeros of the translated Q-values. -/
noncomputable section
open Complex
open scoped Real
namespace XXZ.Step61.Site.Fusion
open Step37 Step37.FcWronskian
variable {n : ℕ}

theorem shift_add_pi (η u : ℂ) (k : ℕ) :
    shift η (u+π*I) k = shift η u k + π*I := by
  rw [shift,shift,add_right_comm]

theorem s_periodic : Function.Periodic s (π*I) := by
  intro u
  rw [s,s,sinh_add_pi_mul_I,neg_sq]

theorem source_periodic (n : ℕ) :
    Function.Periodic (fun u => tanh u * s u^(2*n)) (π*I) := by
  intro u
  simp only [s_periodic u,tanh_eq_sinh_div_cosh,sinh_add_pi_mul_I,cosh_add_pi_mul_I,
    neg_div_neg_eq]

theorem rhs_periodic (η : ℂ) (x : Index n → ℂ) (M : ℕ) :
    Function.Periodic (fun u => rhs η u x M) (π*I) := by
  intro u
  have ht (k : ℕ) : xi η (u+π*I) k = xi η u k := by
    rw [xi,xi,shift_add_pi,add_sub_right_comm,s_periodic _]
  have hw (k : ℕ) : weight η (shift η (u+π*I) k) = weight η (shift η u k) := by
    rw [shift_add_pi,weight,weight,sinh_add_pi_mul_I,cosh_add_pi_mul_I,
      mul_neg,neg_div_neg_eq]
  simp only [rhs,total,q,t,ht,hw]

end XXZ.Step61.Site.Fusion
end

noncomputable section
open Complex
open scoped Real
namespace XXZ.Step70.Fusion
open Step33 Step65.Ray Step61.Site
variable {n : ℕ} {a : ℝ}

theorem probe_period (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) {u : ℂ} (hu : u.re ≠ 0) (j : ℤ) :
    probe d r M (u+j*(π*I)) = probe d r M u := by
  have hv : (u+j*(π*I)).re ≠ 0 := by simp [hu]
  rw [probe_eval d ha hi r M hv,probe_eval d ha hi r M hu]
  exact congrArg (· / (2*sinh (atAngle a)))
    ((Step61.Site.Fusion.rhs_periodic (atAngle a) (d.w r) (M+1)).int_mul j u)

end XXZ.Step70.Fusion
end
/-! The smaller and larger auxiliary dimensions are M+1
and M+3. Both terms are evaluated on the same physical column. -/
noncomputable section
open Complex
namespace XXZ.Step70.Fusion.Band
open Step33
variable {n : ℕ} {a : ℝ}

def error (d : Step65.Physical.Data n a) (M : ℕ) (i : ℤ) (z : ℂ) (r : Word n) :=
  probe d r (M+2) (initial z.re a z.im i) * probe d r M (initial z.re a z.im (i+1)) /
    (scale z.re a z.im i n * scale z.re a z.im (i+M+2) n)

theorem error_line {u : ℕ → ℝ} (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n)
    (x θ : ℝ) (i : ℤ) (M n : ℕ) :
    error (d n) M i ((x:ℂ)+θ*I) (r n) =
      line d r x θ i (M+2) n * line d r x θ (i+1) M n /
        (scale x (u n) θ i n * scale x (u n) θ (i+M+2) n) := by
  simp [error,line]

end XXZ.Step70.Fusion.Band
end

/-! Step 70 fusion §§1.1–2, the trigonometric inequalities
needed in the physical estimate. Compare the paired interior
edges k and d-k to the endpoints before choosing the representative
of the middle angle modulo π. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band
open Angles
attribute [local instance] period
variable {a θ t m : ℝ} {i : ℤ} {d : ℕ} {b : Bool}

theorem cos_azimuth (a θ : ℝ) (j : ℤ) :
    cos (score a θ j) = -cos (azimuth a θ j) := by
  rw [score,turn,←AddCircle.coe_zsmul,←AddCircle.coe_sub,←AddCircle.coe_add,zsmul_eq_mul,
    show θ-π+j*(2*π*a) = azimuth a θ j-π by unfold azimuth;ring,
    AddCircle.norm_eq,cos_abs,cos_sub_int_mul_two_pi,cos_sub_pi]

theorem increasing {j : ℤ} (h : score a θ i < score a θ j) :
    cos (azimuth a θ i) < cos (azimuth a θ j) := by
  have hj : score a θ j ≤ π := by
    have he := AddCircle.norm_le_half_period (x := (((θ:CircleAngle)-(π:CircleAngle))+j • turn a))
      (2*π) Real.two_pi_pos.ne'
    rw [abs_of_pos Real.two_pi_pos] at he
    unfold score
    linarith
  have hu : cos (score a θ j) < cos (score a θ i) := cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) hj h
  rwa [cos_azimuth,cos_azimuth,neg_lt_neg_iff] at hu

theorem interior_of_allowed {j : ℤ} (h : Allowed (score a θ) i j) : Interior a θ i j :=
  fun k h₁ h₂ => ⟨increasing (h.2 k h₁ h₂).1,increasing (h.2 k h₁ h₂).2⟩

end XXZ.Step70.Fusion.Band
end

