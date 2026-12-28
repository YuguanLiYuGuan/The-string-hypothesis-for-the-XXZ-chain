import XXZ.PhaseFourDetFixedDet

/-! For a fixed monic R, both the high rows of Φ and all rows of
(R,H mod R) are affine. Hence their finite differences agree exactly
with their differential. This is the uniqueness step following (1). -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary Step61.Limit Nodes
variable (s : Shape) (x v : Point s.n)

theorem pr_r_move (i : Fin s.M) :
    s.dp x v (.inl i) = v (s.rSlot i) := by
  have h := (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have hh : HasDerivAt (fun z : ℂ => (s.R (x+z • v)).coeff i.val)
      (s.dp x v (.inl i)) 0 := hasDerivAt_pi.mp h (.inl i)
  apply hh.unique
  simp only [r_entry,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (v (s.rSlot i))).const_add (x (s.rSlot i))

def fixedDir (v : Point s.n) := ∀ i, v (s.rSlot i)=0

theorem fixed_R (hv : s.fixedDir v) (z : ℂ) : s.R (x+z • v)=s.R x := by
  have hh (t : Point s.n) := monic_take (s.R_monic t) (s.R_degree t)
  rw [←hh (x+z • v),←hh x]
  apply congrArg Step61.Chart.monic
  funext i
  simp [Step61.Chart.take,r_entry,hv i]

theorem H_affine (z : ℂ) : s.H (x+z • v)=s.H x+C z*s.H v := by
  ext i
  simp only [H,h_coeff,coeff_add,coeff_C_mul]
  unfold hVar
  split
  · dsimp only
    unfold variableAt
    split <;> simp
  simp

theorem F_affine (z : ℂ) :
    s.F (x+z • v)=s.F x + C z*(s.F v-X^(2*s.k)) := by
  ext i
  by_cases hi : i<2*s.k
  · simp only [coeff_add,coeff_C_mul,coeff_sub,coeff_X_pow,ite_eq_right hi.ne,sub_zero]
    have he (u) : (s.F u).coeff i=u (s.fSlot ⟨i,hi⟩) := s.f_entry u ⟨i,hi⟩
    rw [he,he,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [F,coeff_add,coeff_C_mul,coeff_sub,coeff_X_pow,Step61.Limit.monic_coeff,
    monicVar,ite_eq_right hi]
  split <;> simp

theorem pr_affine (hv : s.fixedDir v) :
    s.pr (x+v)=s.pr x+s.dp x v := by
  let w := Nodes.low s.M 0 (s.H v %ₘ s.R x)
  have he : (s.pr ∘ fun z : ℂ => x+z • v) = fun z => s.pr x+z • w := by
    funext z
    simp only [Function.comp_apply,pr,s.fixed_R x v hv,s.H_affine x v,
      add_modByMonic,←smul_eq_C_mul,smul_modByMonic]
    funext i
    rcases i with i|i <;> simp [w,Nodes.low]
  have h : HasDerivAt (s.pr ∘ fun z : ℂ => x+z • v) (s.dp x v) 0 :=
    (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_has_deriv x v) (by simp)
  have hd : s.dp x v=w := h.unique (by rw [he];exact line_has_deriv _ _)
  simpa only [Function.comp_apply,one_smul,hd] using congrFun he (1:ℂ)

theorem site_affine (hv : s.fixedDir v) :
    lower (s.Φ (x+v))=lower (s.Φ x)+lower (s.dΦ x v) := by
  let t := fun z : ℂ => x+z • v
  let B := s.F v-X^(2*s.k)
  let A := s.P x*B.comp s.L + W s.η (s.H v) (s.R x)
  have he : (fun z => lower (s.Φ (t z)))=fun z => lower (s.Φ x)+C z*A := by
    funext z
    have ha := s.full_site (t z)
    have hp : s.P (t z)=s.P x := by unfold t P;rw [s.fixed_R x v hv]
    rw [hp] at ha
    unfold t at ha
    rw [s.F_affine,s.H_affine,s.fixed_R x v hv,
      add_comp,mul_comp,C_comp,w_add s.angle_ne,w_scale s.angle_ne] at ha
    unfold t A B
    linear_combination ha - s.full_site x
  have ht : AnalyticAt ℂ t 0 := by unfold t;fun_prop
  have hy : AnalyticAt ℂ (s.Φ ∘ t) 0 :=
    (show AnalyticAt ℂ s.Φ (t 0) from s.analytic_Φ _).comp ht
  have hd := (s.analytic_Φ x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have h : lower (s.dΦ x v)=A := by
    apply (lower_slope hy hd).unique
    change Slope (fun z => lower (s.Φ (t z))) A
    rw [he]
    constructor
    intro z
    simp only [eval_add,eval_mul,eval_C]
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (A.eval z)).const_add
      ((lower (s.Φ x)).eval z)
  rw [h]
  simpa only [t,one_smul,map_one,one_mul] using congrFun he (1:ℂ)

end XXZ.Step65.Orbits.Rational.Shape

end

/-! In the full derivative replace the low equations by d(R,H mod R).
The same column elimination gives an invertible matrix everywhere,
even at a zero of the residual determinant. -/
noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary Step61.Limit Nodes
variable (s : Shape) (x : Point s.n)

theorem high_fixed (j : Fin s.b) : s.fixedDir (s.direction x (.inr j)) := by
  intro i
  rw [direction]
  split <;> simp [s.r_read]

theorem high_zero (j : Fin s.b) :
    s.H (s.direction x (.inr j)) %ₘ s.R x=0 := by
  rw [direction]
  split
  · have he : s.H (s.input 0 (X^(j.val/s.m)) 0)=0 :=
      encode_h s.pos s.hk (fun _ _ => coeff_zero _) _ _
    rw [he,zero_modByMonic]
  rw [s.lift_direction,liftH,Frame.reduction_mod (s.R_monic x),
    (modByMonic_eq_zero_iff_dvd (s.R_monic x)).mpr (dvd_mul_right _ _)]

theorem dp_zero (j : Fin s.b) :
    s.dp x (s.direction x (.inr j))=0 := by
  let v := s.direction x (.inr j)
  have hv := s.high_fixed x j
  apply add_left_cancel (a:=s.pr x)
  rw [←s.pr_affine x _ hv,add_zero]
  have hR := s.fixed_R x _ hv 1
  have hH := s.H_affine x v 1
  simp only [one_smul,map_one,one_mul] at hR hH
  unfold pr
  unfold v at hH
  rw [hR,hH,add_modByMonic,s.high_zero,add_zero]

def exchange : Point s.n →ₗ[ℂ] (Split s.M s.b → ℂ) where
  toFun v := Sum.elim (s.dp x v) (fun i => s.read x (s.dΦ x v) (.inr i))
  map_add' := by
    intro a b
    funext i
    rcases i with i|i <;> simp
  map_smul' := by
    intro z a
    funext i
    rcases i with i|i <;> simp

def exchangeMatrix : Matrix (Split s.M s.b) (Split s.M s.b) ℂ :=
  cols (fun j => s.exchange x (s.direction x j))

theorem exchange_det :
    ‖(s.exchangeMatrix x).det‖ = s.factor^(2*s.k) := by
  have hh (i j : Var s.M 0) :
      s.exchangeMatrix x (.inl i) (.inl j) = s.lowerBlock x i j := rfl
  have hz (i : Var s.M 0) (j : Fin s.b) :
      s.exchangeMatrix x (.inl i) (.inr j)=0 := congrFun (s.dp_zero x j) i
  have ht (i j : Fin s.b) (hl : j < i) :
      s.exchangeMatrix x (.inr i) (.inr j)=0 := s.comparison_upper x i j hl
  rw [triangle _ _ hh hz ht,s.lower_det,one_mul,norm_prod,←s.pivot_prod]
  exact Finset.prod_congr rfl fun j _ => s.comparison_diag x j

theorem exchange_bijective : Function.Bijective (s.exchange x) := by
  have hd : (s.exchangeMatrix x).det ≠ 0 := by
    rw [←norm_ne_zero_iff,s.exchange_det]
    exact pow_ne_zero _ s.factor_pos.ne'
  have ht : Function.Surjective (s.exchange x) := by
    have he : s.exchangeMatrix x =
        LinearMap.toMatrix' (s.exchange x)*cols (s.direction x) := by
      rw [mul_cols]
      simp only [LinearMap.toMatrix'_mulVec]
      rfl
    intro u
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) u
    refine ⟨cols (s.direction x) *ᵥ v,?_⟩
    rwa [he,←Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec] at hv
  have hc : Module.finrank ℂ (Point s.n)=Module.finrank ℂ (Split s.M s.b → ℂ) := by
    rw [Module.finrank_pi,Module.finrank_pi]
    exact (length s.len).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hc).mpr ht,ht⟩

theorem exchange_iff (Γ : ℂ[X]) (v : Point s.n) :
    s.exchange x v = Sum.elim (0 : Values s.M 0) (fun i : Fin s.b =>
      (Γ-(lower (s.Φ x)+X^(2*s.n))).coeff (2*s.M+i.val)) ↔
    s.pr (x+v)=s.pr x ∧ ∀ i : Fin s.b,
      (lower (s.Φ (x+v))+X^(2*s.n)-Γ).coeff (2*s.M+i.val)=0 := by
  have hlow (hv : s.fixedDir v) :
      s.pr (x+v)=s.pr x ↔ s.dp x v=0 := by rw [s.pr_affine x v hv,add_eq_left]
  have high (hv : s.fixedDir v) (i : Fin s.b) :
      s.exchange x v (.inr i)=(Γ-(lower (s.Φ x)+X^(2*s.n))).coeff (2*s.M+i.val) ↔
      (lower (s.Φ (x+v))+X^(2*s.n)-Γ).coeff (2*s.M+i.val)=0 := by
    change (lower (s.dΦ x v)).coeff _=_ ↔ _
    rw [s.site_affine x v hv]
    simp only [coeff_sub,coeff_add,sub_eq_zero,eq_sub_iff_add_eq]
    rw [add_left_comm,←add_assoc]
  constructor
  · intro h
    have hd : s.dp x v=0 := funext fun i => congrFun h (.inl i)
    have hv : s.fixedDir v := fun i => (s.pr_r_move x v i).symm.trans
      (congrFun hd (.inl i))
    exact ⟨(hlow hv).mpr hd,fun i => (high hv i).mp (congrFun h (.inr i))⟩
  rintro ⟨h₁,h₂⟩
  have hv : s.fixedDir v := by
    intro i
    have he : (s.R (x+v)).coeff i.val=(s.R x).coeff i.val := congrFun h₁ (.inl i)
    rwa [s.r_entry,s.r_entry,Pi.add_apply,add_eq_left] at he
  funext i
  rcases i with i|i
  · exact congrFun ((hlow hv).mp h₁) i
  exact (high hv i).mpr (h₂ i)

end XXZ.Step65.Orbits.Rational.Shape

end

/-! Given a solution of the remainder equation, recover one and
only one solution of the full equation, without a hypothesis on dE. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Rational.Shape
open Step61.Chart Step61.Auxiliary Step61.Limit Nodes
variable (s : Shape) (x : Point s.n)

theorem pr_surjective : Function.Surjective s.pr := by
  intro u
  let R := Step61.Chart.monic (u ∘ Sum.inl)
  let h := lower (u ∘ Sum.inr)
  have hr : R.IsMonicOfDegree s.M := ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hh : h.degree < s.M := lower_degree _
  have ha : h.degree < R.degree := by rw [degree_eq_natDegree hr.2.ne_zero,hr.1];exact hh
  have he : s.R (s.input R 0 h)=R := encode_R s.pos s.hk hr.2 hr.1 _ _
  have hu : s.H (s.input R 0 h)=h := by
    apply encode_h s.pos s.hk
    intro i hi
    exact (degree_lt_iff_coeff_zero _ _).mp hh i
      (le_of_not_gt (fun ht => hi (s.low_slot ⟨i,ht⟩)))
  refine ⟨s.input R 0 h,?_⟩
  rw [pr,he,hu,(modByMonic_eq_self_iff hr.2).mpr ha]
  funext i
  rcases i with i|i
  · exact congrFun (take_monic (u ∘ Sum.inl)) i
  exact lower_low (u ∘ Sum.inr) i

theorem solution {Γ : ℂ[X]} (hΓ : Γ.IsMonicOfDegree (2*s.n))
    (hr : s.EAt Γ (s.pr x)=0) (hh : ∀ i : Fin s.b,
      (lower (s.Φ x)+X^(2*s.n)-Γ).coeff (2*s.M+i.val)=0) :
    lower (s.Φ x)+X^(2*s.n)=Γ := by
  let Q := lower (s.Φ x)+X^(2*s.n)-Γ
  have h₂ : Q.degree < ((2*s.M:ℕ):WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    by_cases ht : i<2*s.n
    · have hl := s.len
      obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, j<s.b ∧ i=2*s.M+j :=
        ⟨i-2*s.M,by omega,by omega⟩
      exact hh ⟨j,hj⟩
    have hc : Γ.coeff i=if i=2*s.n then 1 else 0 := by
      split
      · rename_i h
        rw [h,←hΓ.1,hΓ.2.coeff_natDegree]
      rename_i h
      exact coeff_eq_zero_of_natDegree_lt (hΓ.1.trans_lt (by omega))
    simp [Q,coeff_X_pow,lower_coeff,ht,hc]
  have hm : Q.degree < (s.P x).degree := by
    rw [degree_eq_natDegree (s.P_degree x).2.ne_zero,(s.P_degree x).1]
    exact h₂
  rw [s.project_site,←add_sub_assoc] at hr
  change trim s.M (Q %ₘ s.P x) = 0 at hr
  rw [(modByMonic_eq_self_iff (s.P_degree x).2).mpr hm] at hr
  have ht := base_trim h₂
  rw [hr,map_zero] at ht
  exact sub_eq_zero.mp ht.symm

theorem unique_lift {Γ : ℂ[X]} (hΓ : Γ.IsMonicOfDegree (2*s.n))
    {u : Values s.M 0} (hu : s.EAt Γ u=0) :
    ∃! y, s.pr y=u ∧ lower (s.Φ y)+X^(2*s.n)=Γ := by
  obtain ⟨x,rfl⟩ := s.pr_surjective u
  let w : Split s.M s.b → ℂ := Sum.elim (0 : Values s.M 0) (fun i : Fin s.b =>
    (Γ-(lower (s.Φ x)+X^(2*s.n))).coeff (2*s.M+i.val))
  obtain ⟨v,hv⟩ := (s.exchange_bijective x).2 w
  obtain ⟨h₁,h₂⟩ := (s.exchange_iff x Γ v).mp hv
  refine ⟨x+v,⟨h₁,s.solution _ hΓ (by rw [h₁];exact hu) h₂⟩,?_⟩
  rintro y ⟨hy,he⟩
  have ht : s.exchange x (y-x)=w := by
    apply (s.exchange_iff x Γ _).mpr
    rw [show x+(y-x)=y by abel,he,sub_self]
    exact ⟨hy,fun i => coeff_zero _⟩
  have eq := (s.exchange_bijective x).1 (ht.trans hv.symm)
  rw [←eq,show x+(y-x)=y by abel]

end XXZ.Step65.Orbits.Rational.Shape
