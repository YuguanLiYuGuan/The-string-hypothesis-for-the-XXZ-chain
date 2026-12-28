import XXZ.PhaseFourDetFixedProjection
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! Columns of the site differential coming from f or H, at fixed R.
The high columns have a common monic factor P_R. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Step61.Limit Nodes
variable (s : Shape) (x : Point s.n)

theorem f_line (B U : ℂ[X]) (t : ℂ) (hb : B.degree < ((2*s.k:ℕ):WithBot ℕ)) :
    s.F (x+t • s.input 0 B U)=s.F x+C t*B := by
  ext i
  by_cases hi : i<2*s.k
  · rw [show i=(⟨i,hi⟩:Fin (2*s.k)).val by rfl,coeff_add,s.f_entry,s.f_entry,
      Pi.add_apply,Pi.smul_apply,s.f_read,coeff_C_mul,smul_eq_mul]
  rw [F,F,coeff_add,coeff_C_mul,(degree_lt_iff_coeff_zero _ _).mp hb _ (not_lt.mp hi),
    mul_zero,add_zero,Step61.Limit.monic_coeff,Step61.Limit.monic_coeff,monicVar,ite_eq_right hi]
  split <;> simp

theorem linear_high (B U : ℂ[X]) (hb : B.degree < ((2*s.k:ℕ):WithBot ℕ))
    (hu : s.H (s.input 0 B U)=U) :
    lower (s.dΦ x (s.input 0 B U))=s.P x*B.comp s.L + W s.η U (s.R x) := by
  let v := s.input 0 B U
  let t := fun z : ℂ => x+z • v
  have ht : AnalyticAt ℂ t 0 := by unfold t;fun_prop
  have hy : AnalyticAt ℂ (s.Φ ∘ t) 0 :=
    (show AnalyticAt ℂ s.Φ (t 0) from s.analytic_Φ _).comp ht
  have hd := (s.analytic_Φ x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have he : (fun z => lower (s.Φ (t z)))=fun z =>
      lower (s.Φ x)+C z*(s.P x*B.comp s.L+W s.η U (s.R x)) := by
    funext z
    have ha := s.full_site (t z)
    have hh := s.full_site x
    have hp : s.P (t z)=s.P x := by unfold t v P;rw [r_fixed]
    rw [hp] at ha
    unfold t v at ha
    rw [s.f_line _ _ _ _ hb,s.h_line _ _ _ _ hu,s.r_fixed,
      add_comp,mul_comp,C_comp,w_add s.angle_ne,w_scale s.angle_ne] at ha
    unfold t v
    linear_combination ha-hh
  apply (lower_slope hy hd).unique
  change Slope (fun z => lower (s.Φ (t z))) _
  rw [he]
  constructor
  intro z
  simp only [eval_add,eval_mul,eval_C]
  simpa using ((hasDerivAt_id' (0:ℂ)).mul_const
    ((s.P x*B.comp s.L+W s.η U (s.R x)).eval z)).const_add ((lower (s.Φ x)).eval z)

theorem lift_direction (j : Fin s.b) :
    s.H (s.input 0 0 (s.liftH x j))=s.liftH x j := by
  have he := encode_reduced s.pos s.hk (s.R_monic x) (s.R_degree x)
    (H:=s.R x*X^j.val) (by
      rw [degree_mul,degree_eq_natDegree (s.R_monic x).ne_zero,s.R_degree,degree_X_pow,
        ←Nat.cast_add]
      apply WithBot.coe_lt_coe.mpr
      change s.M+j.val < 2*s.n-s.M
      have := s.len
      omega) s.d 0
  apply encode_h s.pos s.hk
  intro i hi
  change hValue _ _ _=s.liftH x j at he
  rw [←he,h_coeff,hVar,dite_eq_right hi,map_zero]

def highPoly (j : Fin s.b) :=
  if s.m ∣ j.val then s.L^(j.val/s.m) else W s.η (X^j.val) 1

theorem high_formula (j : Fin s.b) :
    lower (s.dΦ x (s.direction x (.inr j)))=s.P x*s.highPoly j := by
  rw [direction,highPoly]
  split
  · have hz : s.H (s.input 0 (X^(j.val/s.m)) 0)=0 :=
      encode_h s.pos s.hk (fun _ _ => coeff_zero _) _ _
    have hb : (X^(j.val/s.m):ℂ[X]).degree < ((2*s.k:ℕ):WithBot ℕ) := by
      rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (s.gap_lt j)
    have hw : W s.η 0 (s.R x) = 0 := by simpa using w_scale s.angle_ne 0 0 (s.R x)
    rw [s.linear_high x _ _ hb hz,pow_comp,X_comp,hw,add_zero]
  rw [s.linear_high x _ _ (by rw [degree_zero]; exact WithBot.bot_lt_coe _) (s.lift_direction x j),zero_comp,mul_zero,zero_add,
    liftH,η,reduce_W s.hm s.hd,w_factor (show sinh (angle s.d s.m) ≠ 0 from s.angle_ne)]
  rfl

end XXZ.Step65.Orbits.Rational.Shape

end

/-! High diagonal coefficients and their product. Use c_s in its
finite product form from step68_jacobian (1). -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Step61.Limit Nodes
variable (s : Shape)

def pivot (i : ℕ) : ℝ := if s.m ∣ i then 1 else ‖δ i s.η‖
def factor := ∏ i ∈ range s.m, s.pivot i

theorem pivot_period (j : ℕ) : s.pivot (s.m+j)=s.pivot j := by
  have hz : sinh (s.m*s.η)=0 := by
    have h := delta_zero s.pos s.d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right s.angle_ne
  have hc : ‖cosh (s.m*s.η)‖=1 := by
    have h := cosh_sq_sub_sinh_sq (s.m*s.η)
    rw [hz,zero_pow (by norm_num : 2 ≠ 0),sub_zero] at h
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp
    rw [←norm_pow,h,norm_one]
  simp only [pivot,Nat.dvd_add_self_left,δ,Nat.cast_add,add_mul,sinh_add,hz,
    zero_mul,zero_add,norm_div,norm_mul,hc,one_mul]

theorem pivot_prod : (∏ i : Fin s.b, s.pivot i.val)=s.factor^(2*s.k) := by
  have he (N : ℕ) : (∏ i ∈ range (N*s.m), s.pivot i)=s.factor^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul,add_comm (N*s.m),prod_range_add,pow_succ']
      simp only [pivot_period,ih]
      rfl
  rw [Fin.prod_univ_eq_prod_range]
  exact he _

theorem factor_formula : s.factor=∏ j ∈ Ico 1 s.m, ‖δ j s.η‖ := by
  unfold factor
  rw [←prod_range_mul_prod_Ico s.pivot (show 1 ≤ s.m from s.pos),
    prod_range_one,show s.pivot 0=1 from by simp [pivot],one_mul]
  refine prod_congr rfl fun j hj => ?_
  have hh := mem_Ico.mp hj
  exact ite_eq_right (fun hd => hh.2.not_ge (Nat.le_of_dvd hh.1 hd))

theorem factor_pos : 0 < s.factor := by
  rw [s.factor_formula]
  refine prod_pos fun j hj => norm_pos_iff.mpr (div_ne_zero ?_ s.angle_ne)
  exact angle_regular s.pos s.hd j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2

theorem w_top (j : ℕ) (hj : 0 < j) :
    (W s.η (X^j) 1).natDegree ≤ j ∧ (W s.η (X^j) 1).coeff j = δ j s.η := by
  have ha : exp s.η ≠ exp (-s.η) := by
    intro h
    apply s.angle_ne
    rw [sinh,h,sub_self,zero_div]
  have hb : exp s.η*exp (-s.η)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have he : W s.η (X^j) 1=diffK (cosh s.η) j 0 := by
    simp [W,coeff_X_pow,ite_mul,apply_ite C]
  have hh := diffK_head (two_cosh s.η) hb ha j 0
  rw [he]
  simp only [Step61.Auxiliary.diag,add_zero,ite_eq_right (not_le.mpr hj),Nat.sub_zero] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [Step61.Auxiliary.delta,δ,sinh,sinh,←exp_nat_mul,←exp_nat_mul,mul_neg]
  exact (div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0) _ _).symm

theorem high_top (j : Fin s.b) :
    (s.highPoly j).natDegree ≤ j.val ∧ ‖(s.highPoly j).coeff j.val‖=s.pivot j.val := by
  rw [highPoly,pivot]
  split
  · next h =>
      have hh := Step61.Limit.ell_degree s.pos s.d
      have hd : (s.L^(j.val/s.m)).natDegree=j.val := by
        rw [natDegree_pow,L,hh.1,Nat.div_mul_cancel h]
      have hl : ‖s.L.leadingCoeff‖=1 := by
        apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp
        rw [←norm_pow,L,hh.2,norm_one]
      have he := coeff_natDegree (p:=s.L^(j.val/s.m))
      rw [hd,leadingCoeff_pow] at he
      exact ⟨hd.le,by rw [he,norm_pow,hl,one_pow]⟩
  next h =>
    have hh := s.w_top j.val (Nat.pos_of_ne_zero (fun hz => h (hz ▸ dvd_zero _)))
    exact ⟨hh.1,congrArg (‖·‖) hh.2⟩

end XXZ.Step65.Orbits.Rational.Shape

end

/-! Step68_jacobian (1) with the finite-product expression for c_s.
All determinant factors use the original low coefficients. -/
noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step61.Chart Step61.Auxiliary Step61.Limit Nodes
variable (s : Shape) (x : Point s.n)

def comparison : Matrix (Split s.M s.b) (Split s.M s.b) ℂ :=
  cols (fun j => s.read x (s.dΦ x (s.direction x j)))

theorem norm_comparison :
    ‖(s.comparison x).det‖=‖(s.dΦ x).toLinearMap.det‖ := by
  have h := transformed (e:=outIndex s.len) (f:=s.inIndex) (length s.len)
    (s.read x) (s.dΦ x).toLinearMap (s.direction x)
    (output_det s.len (s.P_degree x)) (s.det_direction x)
  rwa [LinearMap.det_toMatrix'] at h

theorem comparison_low {Γ : ℂ[X]} (hz : lower (s.Φ x)+X^(2*s.n)=Γ) (i j : Var s.M 0) :
    s.comparison x (.inl i) (.inl j) =
      (LinearMap.toMatrix' (s.dAt x Γ).toLinearMap*s.lowerBlock x) i j := by
  rw [lowerBlock,mul_cols]
  simp only [cols,Matrix.of_apply,LinearMap.toMatrix'_mulVec]
  exact s.low_rows x hz _ _

theorem comparison_zero (i : Var s.M 0) (j : Fin s.b) :
    s.comparison x (.inl i) (.inr j)=0 := by
  change trim s.M (lower (s.dΦ x (s.direction x (.inr j))) %ₘ s.P x) i=0
  rw [s.high_formula,(modByMonic_eq_zero_iff_dvd (s.P_degree x).2).mpr (dvd_mul_right _ _)]
  exact coeff_zero _

theorem comparison_high (i j : Fin s.b) :
    s.comparison x (.inr i) (.inr j) = (s.P x*s.highPoly j).coeff (2*s.M+i.val) := by
  change (lower (s.dΦ x (s.direction x (.inr j)))).coeff _=_
  rw [s.high_formula]

theorem comparison_upper (i j : Fin s.b) (hj : j < i) :
    s.comparison x (.inr i) (.inr j)=0 := by
  rw [s.comparison_high]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le
    (s.P_degree x).1.le (s.high_top j).1).trans_lt (Nat.add_lt_add_left hj _))

theorem comparison_diag (j : Fin s.b) :
    ‖s.comparison x (.inr j) (.inr j)‖=s.pivot j.val := by
  have hh := (s.P_degree x).2.coeff_natDegree
  rw [(s.P_degree x).1] at hh
  rw [s.comparison_high,coeff_mul_add_eq_of_natDegree_le
    (s.P_degree x).1.le (s.high_top j).1,hh,one_mul]
  exact (s.high_top j).2

theorem determinant_at {Γ : ℂ[X]} (hz : lower (s.Φ x)+X^(2*s.n)=Γ) :
    ‖(s.dΦ x).toLinearMap.det‖ =
    s.factor^(2*s.k)*‖(s.dAt x Γ).toLinearMap.det‖ := by
  rw [←s.norm_comparison,triangle _ _ (s.comparison_low x hz) (s.comparison_zero x)
    (s.comparison_upper x),Matrix.det_mul,s.lower_det,mul_one,LinearMap.det_toMatrix',
    norm_mul,norm_prod,mul_comm]
  simp only [comparison_diag,pivot_prod]

theorem determinant (hz : s.Φ x=0) :
    ‖(s.dΦ x).toLinearMap.det‖ =
    s.factor^(2*s.k)*‖(s.dE x).toLinearMap.det‖ := by
  have he : lower (s.Φ x)+X^(2*s.n)=X^(2*s.n) := by
    rw [hz]
    ext j
    simp [lower_coeff]
  exact s.determinant_at x he

end XXZ.Step65.Orbits.Rational.Shape

end

/-! Closed form of c_s from the nontrivial roots of unity. -/
noncomputable section
open Polynomial Finset Complex
open scoped Real
namespace XXZ.Step65.Orbits.Rational.Shape
open Step60.Fusion Step61.Orbit Step61.Chart
variable (s : Shape)

theorem primitive : IsPrimitiveRoot (exp (2*s.η)) s.m := by
  rw [η,angle,show 2*(π*I*((s.d:ℂ)/s.m))=2*π*I*(s.d/s.m) by ring]
  exact isPrimitiveRoot_exp_of_coprime s.d s.m s.pos.ne' s.hd

theorem delta_distance (j : ℕ) :
    ‖δ j s.η‖=‖1-exp (2*s.η)^j‖/(2*‖sinh s.η‖) := by
  have hp : ‖exp (j*s.η)‖=1 := by
    rw [norm_exp,show ((j:ℂ)*s.η).re=0 by simp [η,angle_re],Real.exp_zero]
  have he : exp (2*s.η)^j-1=2*sinh (j*s.η)*exp (j*s.η) := by
    rw [←exp_nat_mul,show (j:ℂ)*(2*s.η)=j*s.η+j*s.η by ring,
      exp_add,two_sinh,sub_mul,←exp_add (-(j*s.η)),neg_add_cancel,exp_zero]
  rw [norm_sub_rev,he,norm_mul,norm_mul,norm_ofNat,hp,mul_one,δ,norm_div]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm

theorem factor_closed : s.factor=(s.m:ℝ)/(2*‖sinh s.η‖)^(s.m-1) := by
  have hm := s.pos
  have he : s.factor=∏ j ∈ range (s.m-1), ‖δ (j+1) s.η‖ := by
    unfold factor
    have hh := prod_range_succ' s.pivot (s.m-1)
    rw [Nat.sub_add_cancel hm,show s.pivot 0=1 by simp [pivot],mul_one] at hh
    rw [hh]
    refine prod_congr rfl fun i hi => ?_
    have hl := mem_range.mp hi
    exact ite_eq_right (fun hd => (show i+1 < s.m by omega).not_ge (Nat.le_of_dvd (by omega) hd))
  have hu : IsPrimitiveRoot (exp (2*s.η)) (s.m-1+1) :=
    by rw [Nat.sub_add_cancel hm];exact s.primitive
  have h := hu.prod_one_sub_pow_eq_order
  rw [←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h
  rw [he]
  simp only [delta_distance,prod_div_distrib,prod_const,card_range,←norm_prod,h,norm_natCast]

theorem determinant_general (x : Step61.Limit.Point s.n) (Γ : ℂ[X])
    (hΓ : Nodes.lower (s.Φ x)+X^(2*s.n)=Γ) :
    ‖(s.dΦ x).toLinearMap.det‖ =
    ((s.m:ℝ)/(2*‖sinh s.η‖)^(s.m-1))^(2*s.k)*‖(s.dAt x Γ).toLinearMap.det‖ := by
  rw [s.determinant_at _ hΓ,s.factor_closed]

theorem determinant_closed (x : Step61.Limit.Point s.n) (hz : s.Φ x=0) :
    ‖(s.dΦ x).toLinearMap.det‖ =
    ((s.m:ℝ)/(2*‖sinh s.η‖)^(s.m-1))^(2*s.k)*‖(s.dE x).toLinearMap.det‖ := by
  rw [s.determinant x hz,s.factor_closed]

end XXZ.Step65.Orbits.Rational.Shape

end

/-! Match the actual limit site point and its reduced coordinates. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Step65.Orbits.Rational
variable (f : Frame)

def shape : Shape := ⟨f.n,f.m,f.k,f.d,f.hm,f.hd,f.base.bound⟩

theorem reduction_mod {R : ℂ[X]} (hr : R.Monic) (a m d k : ℕ) (H : ℂ[X]) :
    reduce a m d k R H %ₘ R = H %ₘ R := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [Step61.Chart.reduce,ih]
    apply modByMonic_eq_of_dvd_sub hr
    refine ⟨-C (H.coeff (a+k*m)) * orbitLambda m d ^ k,?_⟩
    unfold dropAt
    ring

theorem site_exists : ∃ x : Step61.Limit.Point f.n,
    f.shape.Φ x=0 ∧ f.shape.R x=f.R ∧ f.shape.F x=centerPolynomial f.x.2.1 ∧
    f.shape.pr x=f.chosen := by
  obtain ⟨U,hu,he⟩ := correction f.hm f.hd
  let x := encodeInput f.w f.d U f.u
  have hr := congrArg Prod.fst f.lift.initial
  change f.u.1=f.x.1 at hr
  have hv := congrArg (fun p => p.2.1) f.lift.initial
  change f.u.2.1=f.x.2.1 at hv
  obtain ⟨h₁,h₂,h₃⟩ := encoded f.positive f.base.bound (Nat.zero_le f.k) hu f.w f.d f.u
  have hR : f.shape.R x=f.R := h₁.trans (congrArg Step61.Chart.monic hr)
  refine ⟨x,?_,hR,h₂.trans (congrArg centerPolynomial hv),?_⟩
  · apply target_inj f.n
    have h₄ := output_site f.hm f.hd f.base.bound (Nat.zero_le f.k) hu he f.w f.u
    have h₅ := f.lift.solved.self_of_nhds
    have hz : target (n:=f.n) 0=baseOffset f.n := by
      have hh := basePoly_eval (n:=f.n) 0
      rw [map_zero,map_zero,zero_add] at hh
      exact hh.symm
    exact h₄.symm.trans (h₅.trans hz.symm)
  change Nodes.low f.M₀ (f.shape.R x) (f.shape.H x %ₘ f.shape.R x)=f.chosen
  rw [hR,chosen_eq]
  have hh : f.shape.H x=harm f.w f.d U f.u := h₃
  rw [hh,harm,hr,residue_eq]
  apply congrArg (Nodes.low f.M₀ f.R)
  unfold R
  rw [reduction_mod (monic_degree _).1]
  apply modByMonic_eq_of_dvd_sub (monic_degree f.x.1).1
  refine ⟨-((wronskian (first f.u.2.1) (companion f.d f.u)).comp (orbitLambda f.m f.d)*U),?_⟩
  unfold vector preH corr
  rw [hr]
  ring

theorem actual_determinant {x : Step61.Limit.Point f.n} (hx : f.shape.Φ x=0)
    (he : f.shape.pr x=f.chosen) :
    ‖(f.shape.dΦ x).toLinearMap.det‖ =
      f.shape.factor^(2*f.k)*‖f.dResidual.toLinearMap.det‖ := by
  rw [f.shape.determinant _ hx]
  have hh : f.shape.dE x=f.dResidual :=
    congrArg (fderiv ℂ f.residual) he
  rw [hh]
  rfl

end XXZ.Step65.Orbits.Nodes.Frame
