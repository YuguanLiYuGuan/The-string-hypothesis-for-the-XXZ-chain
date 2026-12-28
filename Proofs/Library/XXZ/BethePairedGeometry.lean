import XXZ.BethePairedPolynomial

/-! The peripheral and central nodes at paired site shifts.
Adapted from ../lean/XXZ/BethePairedGeometry.lean. -/

noncomputable section
open Complex Polynomial Finset XXZ.BetheFusion.FusedVector Function
namespace XXZ.Bethe

def pairedEdge {m : ℕ} (δ : Fin (2*m) → ℂ) (j : Fin (2*m)) : ℂ :=
  if ((siteOrder m).symm j).2 then δ j else -δ j

def pairedNodes {m : ℕ} (η : ℂ) (δ : Fin (2*m) → ℂ) : Fin (2*m+1) → ℂ :=
  Fin.cases (crossingVariable η 0) (fun j => crossingVariable η (pairedEdge δ j))

private theorem reflected (η u : ℂ) : crossingVariable η (-u)=crossingVariable η (u-η) := by
  rw [crossingVariable,crossingVariable,show 2*(-u)+η= -(2*(u-η)+η) by ring,cosh_neg]

private theorem fused_edge (η : ℂ) {m : ℕ} (A : Fin m → ℂ) (i : Fin m) (b : Bool) :
    crossingVariable η (pairedEdge (pairShifts (siteOrder m) η A) (siteOrder m (i,b))) =
      if b then crossingVariable η (A i+η) else crossingVariable η (A i-η) := by
  cases b <;> simp [pairedEdge,pairShifts,reflected]

theorem pairedEdge_fused_zero {m : ℕ} (η : ℂ) (A : Fin m → ℂ) (j : Fin (2*m)) :
    (singletPolynomial η A).eval
      (crossingVariable η (pairedEdge (pairShifts (siteOrder m) η A) j))=0 := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
  rw [fused_edge]
  simp only [singletPolynomial,eval_mul,eval_prod,eval_sub,eval_X,eval_C]
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ i)
  cases b <;> simp

theorem pairedEdge_fused_center {m : ℕ} (η : ℂ) (A : Fin m → ℂ) (j : Fin (2*m)) :
    crossingVariable η (-(pairedEdge (pairShifts (siteOrder m) η A) j)) =
      crossingVariable η (A ((siteOrder m).symm j).1) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
  cases b <;> simp [pairedEdge,pairShifts]
  rw [show -η + -A i= -(A i+η) by ring,reflected,add_sub_cancel_right]

private theorem s_exp (w : ℂ) : siteAbscissa (exp w)=cosh w := by simp [siteAbscissa,cosh,exp_neg]

private theorem powers (η A : ℂ) (k : ℤ) :
    siteAbscissa (exp η^k*exp (2*A))=cosh (2*A+(k:ℂ)*η) := by
  rw [←exp_int_mul,←exp_add,s_exp,add_comm]

private def pairedLabel (m : ℕ) : Fin (2*m+1) → Option (Fin m × Bool) :=
  Fin.cases none (fun j => some ((siteOrder m).symm j))

private theorem label_inj (m : ℕ) : Injective (pairedLabel m) := by
  intro i; induction i using Fin.cases with
  | zero => intro j; induction j using Fin.cases <;> simp [pairedLabel]
  | succ i =>
    intro j; induction j using Fin.cases with
    | zero => simp [pairedLabel]
    | succ j => simp [pairedLabel]

private theorem pairedNodes_formula (η : ℂ) {m : ℕ} (A : Fin m → ℂ) :
    pairedNodes η (pairShifts (siteOrder m) η A) =
      pairedAbscissae (exp η) (fun i => exp (2*A i)) ∘ pairedLabel m := by
  funext j
  induction j using Fin.cases with
  | zero => simp [pairedNodes,pairedLabel,pairedAbscissae,crossingVariable,s_exp]
  | succ j =>
    obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
    simp only [pairedNodes,Fin.cases_succ,comp_apply,pairedLabel,Equiv.symm_apply_apply,
      pairedAbscissae,fused_edge,powers]
    cases b <;> simp [crossingVariable] <;> congr 1 <;> ring

private theorem hyperbolic_regular (z : ℂ) (p : exp (2*z)≠1) (m : exp (2*z)≠-1) :
    sinh z≠0 ∧ cosh z≠0 := by
  rw [two_mul,exp_add] at p m
  constructor
  · intro zero
    have eq : exp z=(exp z)⁻¹ := by rw [sinh,exp_neg] at zero; linear_combination 2*zero
    apply p
    calc _ = (exp z)⁻¹*exp z := congrArg (· * exp z) eq
         _ = _ := inv_mul_cancel₀ (exp_ne_zero z)
  · intro zero
    have eq : exp z= -(exp z)⁻¹ := by rw [cosh,exp_neg] at zero; linear_combination 2*zero
    apply m
    calc _ = (-(exp z)⁻¹)*exp z := congrArg (· * exp z) eq
         _ = _ := by rw [neg_mul,inv_mul_cancel₀ (exp_ne_zero z)]

set_option maxHeartbeats 600000 in
/-- The explicit forbidden powers separate all the interpolation nodes,
protect the central evaluations, and ensure that the fused site shifts
and the spectral origin are regular. -/
theorem paired_geometry_of_separated {m : ℕ} (η : ℂ) (A : Fin m → ℂ)
    (hd : 1<‖cosh η‖)
    (h : SeparatedRapidities (shiftedForbiddenPowers (exp η) 8) (fun i => exp (2*A i))) :
    let δ₀ := pairShifts (siteOrder m) η A
    Injective (pairedNodes η δ₀) ∧
      (∀ i j, crossingVariable η (A i)≠crossingVariable η (A j-η) ∧
        crossingVariable η (A i)≠crossingVariable η (A j+η)) ∧
      (∀ j, sinh (2*δ₀ j)≠0) ∧ TransferSpectralParameterRegular η A 0 := by
  let q := exp η
  let a := fun i => exp (2*A i)
  have nq : q≠0 := exp_ne_zero η
  have n1 : ‖q‖≠1 := norm_exp_ne_one_of_one_lt_cosh hd
  have na (i) : a i≠0 := exp_ne_zero _
  have nz (i : Fin m) : (sinh (A i)≠0 ∧ cosh (A i)≠0) ∧ (sinh (A i+η)≠0 ∧ cosh (A i+η)≠0) := by
    have z := (separated_shifted_not_sign nq h i 0 (by norm_num)).1
    have s := (separated_shifted_not_sign nq h i 2 (by norm_num)).1
    have ex : exp (2*(A i+η)) = q^(2:ℤ)*a i := by
      dsimp [q,a]
      rw [mul_add,exp_add,←exp_int_mul]; norm_num; ring
    exact ⟨hyperbolic_regular _ (by simpa using z.1) (by simpa using z.2),
      hyperbolic_regular _ (ex ▸ s.1) (ex ▸ s.2)⟩
  have η₀ : sinh η≠0 := by
    intro eq
    have sq := cosh_sq_sub_sinh_sq η
    simp only [eq,zero_pow two_ne_zero,sub_zero] at sq
    rcases sq_eq_one_iff.mp sq with he|he <;> simp [he] at hd
  have cη : cosh η≠0 := by intro eq; rw [eq,norm_zero] at hd; norm_num at hd
  refine ⟨?_,?_,?_,?_⟩
  · rw [pairedNodes_formula]
    exact (pairedAbscissae_injective nq n1 na h).comp (label_inj m)
  · intro i j
    have lm := center_ne_pairedAbscissa nq n1 na h i (some (j,false))
    have lp := center_ne_pairedAbscissa nq n1 na h i (some (j,true))
    have ce : siteAbscissa (q*a i)=crossingVariable η (A i) := by
      simpa [q,a,crossingVariable] using powers η (A i) 1
    have low : pairedAbscissae q a (some (j,false))=crossingVariable η (A j-η) := by
      calc _ = cosh (2*A j+((-1:ℤ):ℂ)*η) := powers η (A j) (-1)
           _ = _ := by unfold crossingVariable; norm_num; congr 1; ring
    have high : pairedAbscissae q a (some (j,true))=crossingVariable η (A j+η) := by
      calc _ = cosh (2*A j+((3:ℤ):ℂ)*η) := powers η (A j) 3
           _ = _ := by unfold crossingVariable; norm_num; congr 1; ring
    rw [← ce,← low,← high]
    exact ⟨lm,lp⟩
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (siteOrder m).surjective j
    cases b
    · simpa [pairShifts,sinh_two_mul] using mul_ne_zero (mul_ne_zero two_ne_zero (nz i).1.1) (nz i).1.2
    · simpa [pairShifts,sinh_two_mul] using mul_ne_zero (mul_ne_zero two_ne_zero (nz i).2.1) (nz i).2.2
  · refine ⟨by simpa using η₀,by simp,by simpa using cη,fun i => ?_⟩
    simpa using And.intro (nz i).1.1 (And.intro (nz i).2.1 (And.intro (nz i).2.1 (nz i).1.1))

end XXZ.Bethe
