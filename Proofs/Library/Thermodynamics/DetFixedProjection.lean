import XXZ.PhaseFourDetFixedBlock

/-! Low rows of dΦ. At a solution with prescribed Γ the remainder after division by the moving
P_R has exactly the same derivative as the fixed remainder map. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Step61.Limit Nodes Det.Isotropic.Shift
variable (s : Shape) (x : Point s.n)

def P := normPoly s.η (s.R x)
def pr := low s.M (s.R x) (s.H x %ₘ s.R x)
def dΦ := fderiv ℂ s.Φ x
def dp := fderiv ℂ s.pr x
def dE := fderiv ℂ (E s.n s.M s.η) (s.pr x)
def read := outputRead (s.P x) s.n s.M s.b

theorem P_degree : (s.P x).IsMonicOfDegree (2*s.M) :=
  norm_monic _ (s.R_exact x)

theorem residual_degree : (s.H x %ₘ s.R x).degree < s.M := by
  have h := degree_modByMonic_lt (s.H x) (s.R_monic x)
  rwa [degree_eq_natDegree (s.R_monic x).ne_zero,s.R_degree] at h

theorem full_site :
    lower (s.Φ x)+X^(2*s.n)=s.P x * (s.F x).comp s.L + W s.η (s.H x) (s.R x) := by
  have he : lower (s.Φ x)+X^(2*s.n) = monicValue 0 (2*s.n) (s.Φ x) := by
    ext i
    by_cases hi : i<2*s.n
    · simp [coeff_X_pow,lower_coeff,Step61.Limit.monic_coeff,monicVar,variableAt,hi,hi.ne]
    simp [coeff_X_pow,lower_coeff,Step61.Limit.monic_coeff,monicVar,hi]
  rw [he,Φ,←eqn_site s.hm s.hd s.hk,site_eq_W s.hm s.hd,P,normPoly,s.R_degree]
  rfl

def EAt (Γ : ℂ[X]) (v : Values s.M 0) : Values s.M 0 :=
  let R := Step61.Chart.monic (v ∘ Sum.inl)
  let h := lower (v ∘ Sum.inr)
  trim s.M ((W s.η h R-Γ) %ₘ normPoly s.η R)

def dAt (Γ : ℂ[X]) := fderiv ℂ (s.EAt Γ) (s.pr x)

theorem analytic_EAt (Γ : ℂ[X]) (u : Values s.M 0) : AnalyticAt ℂ (s.EAt Γ) u := by
  have hi : AnalyticAt ℂ (@id (Values s.M 0)) u := analyticAt_id
  let R := fun y : Values s.M 0 => Step61.Chart.monic (y ∘ Sum.inl)
  let h := fun y : Values s.M 0 => lower (y ∘ Sum.inr)
  have hr : Family R u :=
    Family.monic_at (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hi (Sum.inl i))
  have hh : Family h u :=
    lower_family (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hi (Sum.inr i))
  have hm (y) : (R y).IsMonicOfDegree s.M := ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hF := family_mod (norm_family s.η hr hm)
    ((w_family hh hr s.angle_ne).sub (Family.const Γ)) (fun y => norm_monic s.η (hm y))
  exact analyticAt_pi_iff.mpr fun i => hF.coeff _

theorem project_site (Γ : ℂ[X]) :
    s.EAt Γ (s.pr x) = trim s.M ((lower (s.Φ x)+(X^(2*s.n)-Γ)) %ₘ s.P x) := by
  have he : Step61.Chart.monic (s.pr x ∘ Sum.inl)=s.R x :=
    monic_take (s.R_monic x) (s.R_degree x)
  have hf : lower (s.pr x ∘ Sum.inr)=s.H x %ₘ s.R x := lower_take (s.residual_degree x)
  unfold EAt
  simp only [he,hf]
  apply congrArg (trim s.M)
  apply modByMonic_eq_of_dvd_sub (s.P_degree x).2
  refine ⟨-((s.F x).comp s.L+W s.η (s.H x /ₘ s.R x) 1),?_⟩
  have hh := s.full_site x
  rw [w_mod s.angle_ne] at hh
  unfold P at *
  linear_combination -hh

theorem analytic_Φ : AnalyticAt ℂ s.Φ x := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact AnalyticAt.aeval_mvPolynomial (f:=id) (analyticAt_pi_iff.mp analyticAt_id) _

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] {y : D → Point s.n} {a : D}

theorem family_R (hy : AnalyticAt ℂ y a) : Family (s.R ∘ y) a := by
  refine ⟨⟨s.M,fun _ => (s.R_degree _).le⟩,fun i => ?_⟩
  simp only [Function.comp_def,R,Step61.Limit.monic_coeff]
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hy) _

theorem family_H (hy : AnalyticAt ℂ y a) : Family (s.H ∘ y) a := by
  have hn (t : Point s.n) : (s.H t).natDegree ≤ 2*s.n-s.M :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ hi => h_high s.m s.k _ _ hi.le
  refine ⟨⟨_,fun t => hn (y t)⟩,fun i => ?_⟩
  simp only [Function.comp_def,H,h_coeff]
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hy) _
end

theorem analytic_pr : AnalyticAt ℂ s.pr x := by
  have hr := s.family_R (analyticAt_id (z:=x))
  have hh := family_mod hr (s.family_H analyticAt_id) (s.R_exact)
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact hr.coeff i.val
  exact hh.coeff i.val

theorem lower_slope {N : ℕ} {Y : ℂ → Fin N → ℂ} {v : Fin N → ℂ}
    (hy : AnalyticAt ℂ Y 0) (hd : HasDerivAt Y v 0) :
    Slope (fun t => lower (Y t)) (lower v) := by
  obtain ⟨U,hu,he⟩ := (lower_family hy).slope
  have hh : U=lower v := by
    ext i
    apply (he _).unique
    by_cases hi : i<N
    · simp only [lower_coeff,dite_eq_left hi]
      exact (hasDerivAt_pi.mp hd) _
    simp only [lower_coeff,dite_eq_right hi]
    exact hasDerivAt_const _ _
  rwa [hh] at hu

theorem low_rows {Γ : ℂ[X]} (hz : lower (s.Φ x)+X^(2*s.n)=Γ) (v : Point s.n) (i : Var s.M 0) :
    s.read x (s.dΦ x v) (.inl i)=s.dAt x Γ (s.dp x v) i := by
  let t := fun z : ℂ => x+z • v
  let r := X^(2*s.n)-Γ
  let p := fun z => lower (s.Φ (t z))+r
  let q := fun z => s.P (t z)
  have ht : AnalyticAt ℂ t 0 := by unfold t;fun_prop
  have ht₀ : t 0=x := by simp [t]
  have hy : AnalyticAt ℂ (s.Φ ∘ t) 0 :=
    (show AnalyticAt ℂ s.Φ (t 0) from s.analytic_Φ _).comp ht
  have hd : HasDerivAt (s.Φ ∘ t) (s.dΦ x v) 0 :=
    (s.analytic_Φ x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_has_deriv x v) ht₀.symm
  have hp : p 0=0 := by
    unfold p r
    rw [ht₀,←add_sub_assoc,hz,sub_self]
  have hP : Family p 0 := (lower_family hy).add (Family.const r)
  have hp' : Slope p (lower (s.dΦ x v)) := by
    constructor
    intro z
    simp only [p,eval_add]
    exact ((lower_slope hy hd).values z).add_const _
  have hQ : Family q 0 := norm_family _ (s.family_R ht) (fun z => s.R_exact (t z))
  have hm (z) := s.P_degree (t z)
  have h := mod_vanishing hP hQ hm hp' hp
  have hc := h.coeff (family_mod hQ hP hm) (baseIndex s.M i).val
  have h₁ := (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) ht₀.symm
  have h₂ := (s.analytic_EAt Γ (s.pr x)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 h₁ (by simp)
  have h₃ : HasDerivAt (fun z => s.EAt Γ (s.pr (t z)) i) (s.dAt x Γ (s.dp x v) i) 0 :=
    hasDerivAt_pi.mp h₂ i
  simp only [project_site] at h₃
  rw [show q 0=s.P x by unfold q;rw [ht₀]] at hc
  exact hc.unique h₃

end XXZ.Step65.Orbits.Rational.Shape

end

/-! The lower H columns already parameterize h. The R columns also
move h, producing a strictly lower block with no determinant factor. -/
noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step65.Orbits.Rational.Shape
open Step61.Chart Step61.Auxiliary Step61.Limit Nodes
variable (s : Shape) (x : Point s.n)

theorem r_entry (i : Fin s.M) : (s.R x).coeff i.val=x (s.rSlot i) := by
  have h := (s.rSlot i).isLt
  change 2*s.k+i.val < 2*s.n at h
  rw [R,Step61.Limit.monic_coeff,monicVar,ite_eq_left i.isLt,variableAt,dite_eq_left h,
    MvPolynomial.eval_X]
  rfl

theorem f_entry (i : Fin (2*s.k)) : (s.F x).coeff i.val=x (s.fSlot i) := by
  have h : i.val<2*s.n := (s.fSlot i).isLt
  rw [F,Step61.Limit.monic_coeff,monicVar,ite_eq_left i.isLt,variableAt,zero_add,
    dite_eq_left h,MvPolynomial.eval_X]
  rfl

theorem r_fixed (B U : ℂ[X]) (t : ℂ) :
    s.R (x+t • s.input 0 B U)=s.R x := by
  rw [←monic_take (s.R_monic _) (s.R_degree _),←monic_take (s.R_monic x) (s.R_degree x)]
  apply congrArg Step61.Chart.monic
  funext i
  simp only [Step61.Chart.take,s.r_entry,Pi.add_apply,Pi.smul_apply,s.r_read,coeff_zero,
    smul_zero,add_zero]

theorem h_line (B U : ℂ[X]) (t : ℂ) (hu : s.H (s.input 0 B U)=U) :
    s.H (x+t • s.input 0 B U)=s.H x+C t*U := by
  conv_rhs => rw [←hu]
  ext i
  simp only [H,h_coeff,coeff_add,coeff_C_mul]
  unfold hVar
  split
  · dsimp only
    unfold variableAt
    split <;> simp
  simp

theorem h_low (j : Fin s.M) : s.H (s.input 0 0 (X^j.val))=X^j.val := by
  apply encode_h s.pos s.hk
  intro i hi
  rw [coeff_X_pow,ite_eq_right]
  intro h
  exact hi (h ▸ s.low_slot j)

theorem dp_R (i j : Fin s.M) :
    s.dp x (s.direction x (.inl (.inl j))) (.inl i)=if i=j then 1 else 0 := by
  let v := s.direction x (.inl (.inl j))
  have h := (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have hh : HasDerivAt (fun z : ℂ => (s.R (x+z • v)).coeff i.val)
      (s.dp x v (.inl i)) 0 := hasDerivAt_pi.mp h (.inl i)
  apply hh.unique
  have he : v (s.rSlot i)=if i=j then 1 else 0 := by
    simp [v,direction,r_read,coeff_X_pow,Fin.val_inj]
  simp only [r_entry,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (if i=j then (1:ℂ) else 0)).const_add
    (x (s.rSlot i))

theorem dp_H (j : Fin s.M) :
    s.dp x (s.direction x (.inl (.inr j)))=Pi.single (.inr j) 1 := by
  let v := s.direction x (.inl (.inr j))
  have h := (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have he : (fun z : ℂ => s.pr (x+z • v))=fun z => s.pr x+z • Pi.single (.inr j) 1 := by
    funext z
    have hf : (C z*X^j.val) %ₘ s.R x = C z*X^j.val := by
      apply (modByMonic_eq_self_iff (s.R_monic x)).mpr
      rw [degree_eq_natDegree (s.R_monic x).ne_zero,s.R_degree]
      exact (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
        (natDegree_X_pow_le _))).trans_lt (WithBot.coe_lt_coe.mpr j.isLt)
    unfold v pr
    rw [direction,r_fixed,h_line _ _ _ _ _ (s.h_low j),add_modByMonic,hf]
    funext i
    rcases i with i|i
    · simp [Nodes.low]
    change Fin s.M at i
    simp [Nodes.low,Pi.single_apply,coeff_C_mul,coeff_X_pow,Fin.val_inj,eq_comm]
  apply h.unique
  rw [show s.pr ∘ (fun z : ℂ => x+z • v)=_ from he]
  exact line_has_deriv _ _

def lowerBlock : Matrix (Var s.M 0) (Var s.M 0) ℂ :=
  cols (fun i => s.dp x (s.direction x (.inl i)))

theorem lower_det : (s.lowerBlock x).det=1 := by
  let B : Matrix (Fin s.M) (Fin s.M) ℂ := (s.lowerBlock x).submatrix Sum.inr Sum.inl
  have h : s.lowerBlock x=Matrix.fromBlocks 1 0 B 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rw [fromBlocks_apply₁₁,Matrix.one_apply]
      exact s.dp_R x i j
    · simpa only [lowerBlock,cols,Matrix.of_apply,fromBlocks_apply₁₂,Matrix.zero_apply,
        Pi.single_apply,reduceCtorEq,ite_false] using congrFun (s.dp_H x j) (.inl i)
    · rfl
    rw [fromBlocks_apply₂₂,Matrix.one_apply]
    simpa [lowerBlock,cols,Pi.single_apply,eq_comm] using congrFun (s.dp_H x j) (.inr i)
  rw [h,det_fromBlocks_zero₁₂,det_one,one_mul]

end XXZ.Step65.Orbits.Rational.Shape
