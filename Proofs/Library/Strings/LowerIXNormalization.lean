import StringsIX.LowerIXTrace

/-! The site normalization has a fixed nonzero value at the
origin, while its derivative enters once per site. The open
boundary normalization has no length factor in its derivative.
All formulas use the same square roots as the upper fused term. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

theorem lower_eta_deriv : HasDerivAt c.eta (1/(2*c.s)) 0 :=
  ((hasDerivAt_id' (0:ℂ)).div_const (2*c.s)).const_add (I*c.t)

theorem lower_arg_deriv : HasDerivAt c.lowerArg (-1/2+1/(2*c.s)) 0 :=
  (((hasDerivAt_id' (0:ℂ)).const_sub c.w).div_const 2).add c.lower_eta_deriv

theorem lower_scale_deriv : HasDerivAt c.scale (-cosh (c.w/2)/4) 0 := by
  have h := c.a_scale.differentiableAt.hasDerivAt
  have ha := (h.mul h).deriv
  have hb := (((Complex.hasDerivAt_sinh _).comp (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).const_sub c.w).div_const 2)).mul_const (sinh (c.w/2))).deriv
  have he : (c.scale*c.scale) =ᶠ[𝓝 (0:ℂ)]
      (fun κ => sinh ((c.w-κ)/2)*sinh (c.w/2)) := c.scale_sq
  have ht := ha.symm.trans (he.deriv_eq.trans hb)
  simp only [c.scale_zero,sub_zero] at ht
  have hd : deriv c.scale 0 = -cosh (c.w/2)/4 := by
    apply mul_right_cancel₀ c.bulk_ne
    linear_combination ht / 2
  exact hd ▸ h

theorem lower_scale_power (n : ℕ) :
    HasDerivAt (fun κ => (c.scale κ ^ n)⁻¹)
      ((n:ℂ)*cosh (c.w/2)/(4*sinh (c.w/2)^(n+1))) 0 := by
  have hs : c.scale 0 ≠ 0 := by rw [scale_zero]; exact c.bulk_ne
  have h := (c.lower_scale_deriv.fun_pow n).fun_inv (pow_ne_zero n hs)
  convert h using 1
  rw [c.scale_zero]
  cases n with
  | zero => simp
  | succ n =>
    have hn := c.bulk_ne
    rw [Nat.succ_sub_one,pow_succ (sinh (c.w/2)) (n+1),pow_succ (sinh (c.w/2)) n]
    field_simp

def lowerRaw (π : Equiv.Perm (Fin n)) (i j : c.Core) (κ : ℂ) : Product.Physical n :=
  Pass.row (c.s-2) (c.eta κ) (c.lowerArg κ) π i j

theorem lowerRaw_eq (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    ∀ᶠ κ in 𝓝 (0:ℂ), c.lowerRaw π i j κ = c.scale κ ^ n • c.lowerPass π i j κ := by
  have hs : c.scale 0 ≠ 0 := by rw [scale_zero]; exact c.bulk_ne
  filter_upwards [c.a_scale.continuousAt.eventually_ne hs] with κ hk
  rw [lowerPass,smul_smul,mul_inv_cancel₀ (pow_ne_zero n hk),one_smul]
  rfl

theorem diff_lowerRaw (π : Equiv.Perm (Fin n)) (i j : c.Core) (x y : Bits n) :
    DifferentiableAt ℂ (fun κ => c.lowerRaw π i j κ x y) 0 := by
  have he : (fun κ => c.lowerRaw π i j κ x y) =ᶠ[𝓝 (0:ℂ)]
      (fun κ => c.scale κ ^ n * c.lowerPass π i j κ x y) :=
    (c.lowerRaw_eq π i j).mono fun _ h => congrArg (fun A => A x y) h
  exact ((c.a_scale.differentiableAt.pow n).mul (c.diff_lower π i j x y)).congr_of_eventuallyEq he

theorem lower_raw_deriv (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    derivM (c.lowerPass π i j) =
      ((n:ℂ)*cosh (c.w/2)/(4*sinh (c.w/2)^(n+1))) • c.lowerRaw π i j 0 +
      (sinh (c.w/2)^n)⁻¹ • derivM (c.lowerRaw π i j) := by
  ext x y
  have h := ((c.lower_scale_power n).mul (c.diff_lowerRaw π i j x y).hasDerivAt).deriv
  rw [c.scale_zero] at h
  exact h

def capShift (κ : ℂ) := c.cap (κ,-κ)
def capFixed (κ : ℂ) := c.cap (κ,0)

theorem lower_cap_deriv :
    HasDerivAt c.capRoot ((deriv c.capShift 0 + deriv c.capFixed 0)/2) 0 := by
  have h := c.a_capRoot.differentiableAt.hasDerivAt
  have ha := (h.mul h).deriv
  have hu : AnalyticAt ℂ c.capShift 0 :=
    c.a_cap.comp_of_eq (f:=fun κ : ℂ => (κ,-κ)) (by fun_prop) (by simp)
  have hv : AnalyticAt ℂ c.capFixed 0 := c.a_cap_h
  have hb := (hu.differentiableAt.hasDerivAt.mul hv.differentiableAt.hasDerivAt).deriv
  have he : (c.capRoot*c.capRoot) =ᶠ[𝓝 (0:ℂ)] c.capShift*c.capFixed := by
    filter_upwards [c.capRoot_sq] with κ hκ
    rw [pow_two,mul_comm (c.cap (κ,0))] at hκ
    exact hκ
  have ht := ha.symm.trans (he.deriv_eq.trans hb)
  have hs : c.capShift 0 = c.cap 0 := by rw [capShift,neg_zero]; rfl
  have hf : c.capFixed 0 = c.cap 0 := rfl
  rw [c.capRoot_zero,hs,hf] at ht
  have hd : deriv c.capRoot 0 = (deriv c.capShift 0 + deriv c.capFixed 0)/2 := by
    apply mul_right_cancel₀ c.cap_ne
    linear_combination ht / 2
  exact hd ▸ h

theorem lower_mobile_deriv (i j : c.Core) :
    deriv (c.lowerMobile i j) 0 =
      (deriv (c.lowerWeight i j) 0 * c.cap 0 -
        c.lowerWeight i j 0 * ((deriv c.capShift 0 + deriv c.capFixed 0)/2)) / c.cap 0 ^ 2 := by
  have hn : c.capRoot 0 ≠ 0 := by rw [c.capRoot_zero]; exact c.cap_ne
  have h := ((c.a_lowerWeight i j).differentiableAt.hasDerivAt.fun_div c.lower_cap_deriv hn).deriv
  rw [c.capRoot_zero] at h
  exact h

#print axioms XXZ.StringsIX.Resonance.Model.lower_eta_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lower_arg_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lower_scale_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lower_scale_power
#print axioms XXZ.StringsIX.Resonance.Model.lower_raw_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lower_cap_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lower_mobile_deriv
end XXZ.StringsIX.Resonance.Model
end
