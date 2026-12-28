import XXZ.Paper93BHRGroup

/-! At arbitrary k, the derivative of (R,h) in a site direction is
the derivative of the selection map on the lifted chart direction.
This avoids estimating division of the site variation by P_R. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.HR
open Step61.Chart Step61.Limit Step61.Auxiliary Step65.Orbits.Rational Step65.Orbits.Nodes
variable (f : Frame) {x : Point f.n}

theorem group_bijective (hx : f.shape.Φ x = 0) (he : f.shape.pr x = f.chosen) :
    Function.Bijective (f.shape.dΦ x) := by
  have hd : f.dResidual.toLinearMap.det ≠ 0 := by
    rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,LinearMap.ker_eq_bot.mpr
      (show Function.Injective f.dResidual.toLinearMap from f.residual_bijective.1)]
    simp
  have hj : (f.shape.dΦ x).toLinearMap.det ≠ 0 := by
    rw [←norm_ne_zero_iff,f.actual_determinant hx he]
    exact mul_ne_zero (pow_ne_zero _ f.shape.factor_pos.ne') (norm_ne_zero_iff.mpr hd)
  have hker : LinearMap.ker (f.shape.dΦ x).toLinearMap = ⊥ :=
    not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hj)
  have hi := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi,(LinearMap.injective_iff_surjective (f:=(f.shape.dΦ x).toLinearMap)).mp hi⟩

set_option maxHeartbeats 800000 in
theorem lift_direction (hx : f.shape.Φ x = 0) (he : f.shape.pr x = f.chosen)
    (v : Point f.n) :
    ∃ u : Param f.n f.m f.k 0,
      basePoly f.n (f.CMap u) = lower (f.shape.dΦ x v) ∧
      f.dSelect u = f.shape.dp x v ∧
      ‖u‖ ≤ f.solvePrice * ‖f.shape.dΦ x v‖ := by
  let y := f.shape.dΦ x v
  let z := trim f.n (lower y)
  obtain ⟨u,_,hu,_,_⟩ := variations f.base f.lift f.hm f.hd f.variation z
  change f.CMap u = z at hu
  have ha : basePoly f.n (f.CMap u) = lower y := by
    rw [hu]
    exact base_trim (lower_degree y)
  refine ⟨u,ha,?_,?_⟩
  · have hz : lower (f.shape.Φ x) + X^(2*f.shape.n) = X^(2*f.shape.n) := by
      rw [hx]
      ext j
      simp [lower_coeff]
    have hr : Step61.Chart.monic f.u.1 = f.shape.R x := by
      have hh : Step61.Chart.monic (f.shape.pr x ∘ Sum.inl) = f.shape.R x :=
        monic_take (f.shape.R_monic x) (f.shape.R_degree x)
      rw [he] at hh
      exact hh
    have hD : f.shape.dE x = f.dResidual := congrArg (fderiv ℂ f.residual) he
    apply f.residual_bijective.1
    rw [f.residual_derivative,ha,hr,←hD]
    funext i
    exact f.shape.low_rows x hz v i
  refine (f.lower_bound u).trans ?_
  rw [hu]
  apply mul_le_mul_of_nonneg_left _ (Frame.solve_control.nonneg f)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖(lower y).coeff (baseIndex f.n i).val‖ ≤ ‖y‖
  exact (congrArg norm (lower_low (k:=2*f.n) y (baseIndex f.n i))).trans_le
    (norm_le_pi_norm y (baseIndex f.n i))

theorem projected_inverse (hb : f.bounded) (hx : f.shape.Φ x = 0)
    (he : f.shape.pr x = f.chosen) (v : Point f.n) :
    length₂ (f.shape.dp x v) ≤ 2*f.n*f.inverseCost*length₂ (f.shape.dΦ x v) := by
  obtain ⟨u,_,hu,hle⟩ := lift_direction f hx he v
  have hd : ‖f.shape.dp x v‖ ≤ f.inverseCost * ‖f.shape.dΦ x v‖ := by
    rw [← hu,Frame.inverseCost,mul_assoc]
    exact (f.dSelect.le_opNorm u).trans (mul_le_mul (f.select_derivative hb) hle
      (norm_nonneg _) (Frame.select_control.nonneg f))
  have hc : Fintype.card (Var f.shape.M 0) ≤ 2*f.n := by
    simp [Var,Idx,Shape.M,Frame.shape]
    omega
  have h₁ := length₂_upper (norm_nonneg _) hc (norm_le_pi_norm (f.shape.dp x v))
  refine h₁.trans ?_
  rw [mul_assoc (2*(f.n:ℝ))]
  exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (length₂_lower _)
    (Frame.inverse_control.nonneg f))) (by positivity)


open Step33 Step34 Step37 Step61.Site Step65.Orbits Real

/-- The inverse derivative, followed by projection to (R,h), with the
constant fixed before the length, number of strings and physical line. -/
theorem actual_projected {s p : ℕ} (hs : 2 ≤ s) (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → Polynomial ℂ} {τ : Word n → ℂ → ℂ → ℂ},
      s ≤ n → Homogeneous n s p O H A B τ → ∀ i : Word n,
      ∃ f : Frame, f.n=n ∧ f.m=s ∧ f.d=p ∧ f.A=A i ∧ f.B=B i ∧
        ∃ x : Point f.n, f.shape.Φ x = 0 ∧ f.shape.pr x = f.chosen ∧
          Function.Bijective (f.shape.dΦ x) ∧
          ∀ v, length₂ (f.shape.dp x v) ≤ exp (C*n*log (2*n))*length₂ (f.shape.dΦ x v) := by
  obtain ⟨a,ha,hh⟩ := GB.actual_variations hs hp h₀ h₁
  obtain ⟨b,hb,hc⟩ := Frame.inverse_control
  have ha₀ : 0 ≤ a := by linarith
  refine ⟨12+6*(b*a)+4*0,by positivity,?_⟩
  intro n O H A B τ hn h i
  have ht : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hv,hu⟩ := hh hn h i
  obtain ⟨f,hf,hm,hd,hs',hA,hB,hh'⟩ := actual_frame hs hn hp h₀ h₁
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ a by linarith)) h i hv hu
  obtain ⟨x,hx,_,_,he⟩ := f.site_exists
  refine ⟨f,hf,hm,hd,hA,hB,x,hx,he,group_bijective f hx he,?_⟩
  intro v
  have hl := (hc f).2
  rw [Frame.growth,Frame.logScale,hf,hs',
    show b*(a*n*(1+log n))=b*a*n*(1+log n) by ring] at hl
  refine (projected_inverse f hh' hx he v).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  rw [hf]
  refine le_trans ?_ (log_budget ht (mul_nonneg hb ha₀) (le_refl 0)).1
  exact mul_le_mul (by linarith) hl (Frame.inverse_control.nonneg f) (by positivity)

end XXZ.Paper93B.HR
