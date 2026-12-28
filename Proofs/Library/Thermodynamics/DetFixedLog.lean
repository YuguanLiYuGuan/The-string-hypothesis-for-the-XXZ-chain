import XXZ.PhaseFourDetFixedDet

/-! The determinant estimate of PhaseFourJLog extended to any finite
index set of cardinality at most 2n, with an explicit operator bound.
It applies as well to the zero-dimensional residual map. -/
noncomputable section
open Real
namespace XXZ.Step65.Orbits.Rational
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {T : ℝ}

theorem determinant_upper (hi : Fintype.card ι ≤ 2*n) (ht : 0 ≤ T)
    {L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hl : ∀ v, ‖L v‖ ≤ exp T * ‖v‖) :
    ‖L.det‖ ≤ exp ((2*(n:ℝ)+T)*(2*n)) := by
  have ha (i j : ι) : ‖LinearMap.toMatrix' L i j‖ ≤ exp T := by
    rw [LinearMap.toMatrix'_apply]
    refine (norm_le_pi_norm _ _).trans ((hl _).trans ?_)
    apply mul_le_of_le_one_right (exp_pos _).le
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k=j <;> simp [h]
  have hh := Matrix.det_le (A:=LinearMap.toMatrix' L) (abv:=NormedField.toAbsoluteValue ℂ)
    (x:=exp T) ha
  rw [nsmul_eq_mul,LinearMap.det_toMatrix'] at hh
  refine le_trans hh ?_
  have hc : (Fintype.card ι:ℝ) ≤ 2*n := by exact_mod_cast hi
  have he : ((Fintype.card ι).factorial:ℝ) ≤ exp (2*(n:ℝ)) ^ Fintype.card ι := by
    apply le_trans (b:=((Fintype.card ι:ℝ))^Fintype.card ι)
      (by exact_mod_cast Nat.factorial_le_pow (Fintype.card ι))
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (2*(n:ℝ))]) _
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←mul_add,mul_comm]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (by positivity))

theorem determinant_log (hi : Fintype.card ι ≤ 2*n) (ht : 0 ≤ T)
    {L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hb : Function.Bijective L)
    (hl : ∀ v, ‖L v‖ ≤ exp T * ‖v‖) (hr : ∀ v, ‖v‖ ≤ exp T * ‖L v‖) :
    L.det ≠ 0 ∧ |log ‖L.det‖| ≤ (2*(n:ℝ)+T)*(2*n) := by
  let e := LinearEquiv.ofBijective L hb
  let D := e.symm.toLinearMap
  have hD (v) : L (D v)=v := e.apply_symm_apply _
  have hu : L.comp D=LinearMap.id := LinearMap.ext hD
  have h : L.det * D.det=1 := by rw [←LinearMap.det_comp,hu,LinearMap.det_id]
  have hp : L.det * D.det ≠ 0 := by rw [h]; exact one_ne_zero
  have h1 := norm_pos_iff.mpr (left_ne_zero_of_mul hp)
  have h2 := norm_pos_iff.mpr (right_ne_zero_of_mul hp)
  have he := congrArg (fun z : ℂ => log ‖z‖) h
  rw [norm_mul,log_mul h1.ne' h2.ne',norm_one,log_one] at he
  have hd (v) : ‖D v‖ ≤ exp T * ‖v‖ := by
    simpa only [hD] using hr (D v)
  exact ⟨left_ne_zero_of_mul hp,abs_le.mpr ⟨by
    linarith [(log_le_iff_le_exp h2).mpr (determinant_upper hi ht hd)],
    (log_le_iff_le_exp h1).mpr (determinant_upper hi ht hl)⟩⟩

end XXZ.Step65.Orbits.Rational

namespace XXZ.Step65.Orbits.Nodes.Frame
open Step61.Auxiliary Step61.Limit Step65.Orbits.Rational
variable (f : Frame)

theorem det_log {T : ℝ} (ht : 0 ≤ T) (hl : ‖f.dResidual‖ ≤ exp T)
    (hr : ∀ v, ‖v‖ ≤ exp T * ‖f.dResidual v‖) :
    f.dResidual.toLinearMap.det ≠ 0 ∧
    |log ‖f.dResidual.toLinearMap.det‖| ≤ (2*(f.n:ℝ)+T)*(2*f.n) := by
  have hi : Fintype.card (Var f.M₀ 0) ≤ 2*f.n := by
    simp [Var,Idx,M₀]
    omega
  refine determinant_log hi ht f.residual_bijective ?_ hr
  exact fun v => (f.dResidual.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem full_log {T : ℝ} (ht : 0 ≤ T) (hl : ‖f.dResidual‖ ≤ exp T)
    (hr : ∀ v, ‖v‖ ≤ exp T * ‖f.dResidual v‖)
    (x : Point f.n) (hx : f.shape.Φ x=0) (he : f.shape.pr x=f.chosen) :
    (f.shape.dΦ x).toLinearMap.det ≠ 0 ∧
    |log ‖(f.shape.dΦ x).toLinearMap.det‖| ≤
      2*(f.n:ℝ)*|log f.shape.factor| + (2*f.n+T)*(2*f.n) := by
  obtain ⟨hn,hb⟩ := f.det_log ht hl hr
  have hp := f.shape.factor_pos
  have h : ‖f.dResidual.toLinearMap.det‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [←norm_ne_zero_iff,f.actual_determinant hx he,
    log_mul (pow_ne_zero _ hp.ne') h,log_pow]
  refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne') h,(abs_add_le _ _).trans (add_le_add ?_ hb)⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hk : f.k ≤ f.n :=
    (Nat.le_mul_of_pos_right _ f.positive).trans f.base.bound
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hk) (abs_nonneg _)

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Comparison with the coefficient Euclidean norms in (5). -/
noncomputable section
open Real Finset
namespace XXZ.Step65.Orbits.Rational
variable {ι : Type} [Fintype ι]

def length₂ (v : ι → ℂ) := Real.sqrt (∑ i, ‖v i‖^2)

theorem length₂_lower (v : ι → ℂ) : ‖v‖ ≤ length₂ v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt_of_sq_le ?_)
  exact single_le_sum (f:=fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem length₂_upper {v : ι → ℂ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hi : Fintype.card ι ≤ 2*n) (h : ∀ i, ‖v i‖ ≤ t) :
    length₂ v ≤ 2*(n:ℝ)*t := by
  refine le_trans (b:=∑ i, ‖v i‖) ?_ ?_
  · exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => norm_nonneg _,
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht

theorem length₂_estimate {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hi : Fintype.card ι ≤ 2*n) {v w : ι → ℂ} (h : ‖v‖ ≤ t * ‖w‖) :
    length₂ v ≤ 2*(n:ℝ)*t*length₂ w :=
  (length₂_upper (norm_nonneg _) hi (norm_le_pi_norm v)).trans
    ((mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (length₂_lower _) ht)) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm)

end XXZ.Step65.Orbits.Rational

namespace XXZ.Step65.Orbits.Nodes.Frame
open Step61.Auxiliary Step65.Orbits.Rational
variable (f : Frame)

def residueVector (i : Fin f.M₀) := f.residue.coeff i.val

def euclideanEstimates (K : ℝ) : Prop :=
  ∃ U : ℝ, 0 ≤ U ∧ length₂ f.residueVector+U+U ≤ K ∧ Function.Bijective f.dResidual ∧
    (∀ v, length₂ (f.dResidual v) ≤ U*length₂ v) ∧
    (∀ v, length₂ v ≤ U*length₂ (f.dResidual v))

theorem euclidean_estimates {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ j, ‖f.residue.coeff j‖ ≤ t) (hl : ‖f.dResidual‖ ≤ t)
    (hr : ∀ v, ‖v‖ ≤ t*‖f.dResidual v‖) : f.euclideanEstimates (6*f.n*t) := by
  have hi : Fintype.card (Var f.M₀ 0) ≤ 2*f.n := by
    simp [Var,Idx,M₀]
    omega
  refine ⟨2*f.n*t,by positivity,?_,f.residual_bijective,fun v =>
    length₂_estimate ht hi ((f.dResidual.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))),
    fun v => length₂_estimate ht hi (hr v)⟩
  have hi' : Fintype.card (Fin f.M₀) ≤ 2*f.n := by rw [Fintype.card_fin,M₀];omega
  have he := length₂_upper (v:=f.residueVector) ht hi' (fun i => hh i.val)
  linarith

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! The homogeneous conclusion (5), with one constant independent
of the branch and the sector at a fixed reduced rational angle. -/
noncomputable section
open Real Filter
namespace XXZ.Step65.Orbits
open Step60.Fusion Step61.Limit Step61.Orbit Step61.Site Step65.Det

def angleFactor (m d : ℕ) : ℝ := (m:ℝ)/(2*‖Complex.sinh (angle d m)‖)^(m-1)

theorem log_budget {x C b : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) (hb : 0 ≤ b) :
    let T := C*x*(1+log x)
    let A := 12+6*C+4*b
    6*x*exp T ≤ exp (A*x*log (2*x)) ∧
    2*x*b+(2*x+T)*(2*x) ≤ A*x^2*log (2*x) := by
  have hx₀ := zero_lt_one.trans_le hx
  have h₁ : 1/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have h₂ : x ≤ 2*(x*log (2*x)) := by
    rw [log_mul (by norm_num) hx₀.ne']
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2+log x by
      linarith [log_nonneg hx]) hx₀.le]
  have h₃ : 1+log x ≤ 3*log (2*x) := by
    rw [log_mul (by norm_num) hx₀.ne']
    linarith [log_nonneg hx]
  have h₄ : C*x*(1+log x) ≤ 3*C*(x*log (2*x)) :=
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C*x)).trans_eq (by ring)
  have h₅ : 0 ≤ x*log (2*x) := by linarith
  have h₆ : x ≤ 2*(x*(x*log (2*x))) :=
    h₂.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₅ hx) (by norm_num))
  dsimp only
  constructor
  · apply (mul_le_mul_of_nonneg_right (show 6*x ≤ exp (6*x) by
      linarith [add_one_le_exp (6*x)]) (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith [mul_nonneg hc h₅,mul_nonneg hb h₅]
  linarith [mul_le_mul_of_nonneg_left h₆ hb,mul_le_mul_of_nonneg_left h₄ hx₀.le,
    mul_le_mul_of_nonneg_left h₂ hx₀.le,mul_nonneg hx₀.le h₅]

def ActualJacobian (n m d : ℕ) (C : ℝ) : Prop :=
  ∃ O H A B τ, Homogeneous n m d O H A B τ ∧
    ∀ i, ∃ f : Nodes.Frame, f.n=n ∧ f.m=m ∧ f.d=d ∧ f.A=A i ∧ f.B=B i ∧
      f.bounded ∧ f.euclideanEstimates (exp (C*n*log (2*n))) ∧
      ∃ x : Point f.n, f.shape.Φ x=0 ∧ f.shape.pr x=f.chosen ∧
        (f.shape.dΦ x).toLinearMap.det ≠ 0 ∧
        |log ‖(f.shape.dΦ x).toLinearMap.det‖| ≤ C*n^2*log (2*n)

theorem fixed_jacobian {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ActualJacobian n m d C := by
  obtain ⟨C,hC,h⟩ := fixed_actual hm hd h₀ h₁
  refine ⟨12+6*C+4*|log (angleFactor m d)|,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hpos
  obtain ⟨O,H,A,B,τ,hh,ha⟩ := hn
  refine ⟨O,H,A,B,τ,hh,fun i => ?_⟩
  obtain ⟨f,hf,hm',hd',hA,hB,hb,hq,hl,hr⟩ := ha i
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hpos
  have ht : 0 ≤ C*n*(1+log n) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one (log_nonneg hx))
  obtain ⟨hE,hL⟩ := log_budget hx hC (abs_nonneg (log (angleFactor m d)))
  obtain ⟨x,hx,_,_,he⟩ := f.site_exists
  obtain ⟨h₁,h₂⟩ := f.full_log ht hl hr x hx he
  have h₃ : f.shape.factor=angleFactor m d := by
    rw [f.shape.factor_closed]
    change angleFactor f.m f.d=_
    rw [hm',hd']
  rw [hf,h₃] at h₂
  refine ⟨f,hf,hm',hd',hA,hB,hb,?_,x,hx,he,h₁,h₂.trans hL⟩
  obtain ⟨U,hU,hu,hv⟩ := f.euclidean_estimates (exp_pos _).le hq hl hr
  rw [hf] at hu
  exact ⟨U,hU,hu.trans hE,hv⟩

end XXZ.Step65.Orbits
