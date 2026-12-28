import XXZ.Paper93BGBGroup
import XXZ.Paper93BGDRemainder

/-! Proposition 3.7 for k = 0. Both changes of coordinates in the
remainder calculation then merely permute the monomial coefficients. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.HR
open Step61.Limit Step61.Auxiliary Step61.Chart Step65.Orbits.Rational Step65.Orbits.Nodes
variable (s : Shape) (hk : s.k = 0) (x v : Point s.n)

private def slot : Var s.M 0 → Step61.Limit.Id s.n :=
  Sum.elim s.rSlot (fun j => s.hSlot (s.low_slot j))

include hk

theorem zero_remainder : s.H x %ₘ s.R x = s.H x := by
  apply (modByMonic_eq_self_iff (s.R_monic x)).mpr
  rw [degree_eq_natDegree (s.R_monic x).ne_zero,s.R_degree,degree_lt_iff_coeff_zero]
  intro j hj
  apply h_high
  unfold Shape.M at hj
  simp only [hk,zero_mul,Nat.sub_zero] at hj ⊢
  omega

private theorem projection (i : Var s.M 0) : s.pr x i = x (slot s i) := by
  rw [Shape.pr,zero_remainder s hk x]
  rcases i with i|i
  · exact s.r_entry x i
  change (s.H x).coeff i.val = x (s.hSlot (s.low_slot i))
  rw [Shape.H,h_coeff,hVar,dite_eq_left (s.low_slot i)]
  let j := ((slots s.n s.m s.k).orderIsoOfFin rfl).symm ⟨i.val,s.low_slot i⟩
  have hl : 2*s.k+(s.n-s.k*s.m)+j.val < 2*s.n := (s.hSlot (s.low_slot i)).isLt
  rw [variableAt,dite_eq_left hl,MvPolynomial.eval_X]
  rfl

private theorem dprojection (i : Var s.M 0) : s.dp x v i = v (slot s i) := by
  have h := (s.analytic_pr x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x v) (by simp)
  have hh : HasDerivAt (fun z : ℂ => s.pr (x+z • v) i) (s.dp x v i) 0 :=
    hasDerivAt_pi.mp h i
  simp only [projection s hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  exact hh.unique (by simpa using
    ((hasDerivAt_id' (0:ℂ)).mul_const (v (slot s i))).const_add (x (slot s i)))

private theorem slot_bijective : Function.Bijective (slot s) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro i j hij
    let u : Values s.M 0 := Pi.single i 1
    obtain ⟨t,ht⟩ := (s.exchange_bijective 0).2 (Sum.elim u (fun _ => 0))
    have hv (k : Var s.M 0) : t (slot s k) = u k :=
      (dprojection s hk 0 t k).symm.trans (congrFun ht (.inl k))
    by_contra hne
    have he := (hv i).symm.trans ((congrArg t hij).trans (hv j))
    simp [u,Ne.symm hne] at he
  simp [Var,Idx,Shape.M,hk,Step61.Limit.Id,two_mul]

theorem projection_length : length₂ (s.dp x v) = length₂ v := by
  let e := Equiv.ofBijective _ (slot_bijective s hk)
  unfold length₂
  apply congrArg Real.sqrt
  simp only [dprojection s hk]
  exact Equiv.sum_comp e (fun j => ‖v j‖^2)

theorem output_length (hx : s.Φ x = 0) :
    length₂ (s.dE x (s.dp x v)) = length₂ (s.dΦ x v) := by
  have hM : s.M = s.n := by simp [Shape.M,hk]
  have hz : lower (s.Φ x)+X^(2*s.n)=X^(2*s.n) := by
    rw [hx]
    ext j
    simp [lower_coeff]
  let e := (baseIndex s.M).trans (finCongr (congrArg (2*·) hM))
  have hr : lower (s.dΦ x v) %ₘ s.P x = lower (s.dΦ x v) := by
    apply (modByMonic_eq_self_iff (s.P_degree x).2).mpr
    rw [degree_eq_natDegree (s.P_degree x).2.ne_zero,(s.P_degree x).1,hM]
    exact lower_degree _
  have he (i : Var s.M 0) : s.dE x (s.dp x v) i = s.dΦ x v (e i) := by
    refine (s.low_rows x hz v i).symm.trans ?_
    change (lower (s.dΦ x v) %ₘ s.P x).coeff (e i).val = _
    rw [hr,lower_low]
  unfold length₂
  apply congrArg Real.sqrt
  simp only [he]
  exact Equiv.sum_comp e (fun j => ‖s.dΦ x v j‖^2)


omit hk in
private theorem bijective_of_lower {ι : Type} [Fintype ι]
    {L : (ι → ℂ) →L[ℂ] (ι → ℂ)} {U : ℝ}
    (h : ∀ a, length₂ a ≤ U * length₂ (L a)) : Function.Bijective L := by
  have hi : Function.Injective L := by
    intro a b hab
    have h0 := (length₂_lower _).trans (h (a-b))
    rw [map_sub,hab,sub_self] at h0
    have he : length₂ (0 : ι → ℂ) = 0 := by simp [length₂]
    rw [he,mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  exact ⟨hi,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hi⟩

/-- A single bound U controls the two operators and both inverses. -/
theorem zero_derivatives (hx : s.Φ x = 0) {U : ℝ}
    (hf : ∀ t, length₂ (s.dE x t) ≤ U*length₂ t)
    (hi : ∀ t, length₂ t ≤ U*length₂ (s.dE x t)) :
    Function.Bijective (s.dE x) ∧ Function.Bijective (s.dΦ x) ∧
    (∀ t, length₂ (s.dΦ x t) ≤ U*length₂ t) ∧
    (∀ t, length₂ t ≤ U*length₂ (s.dΦ x t)) := by
  have h (t) := hi (s.dp x t)
  simp only [projection_length s hk,fun t => output_length s hk x t hx] at h
  refine ⟨bijective_of_lower hi,bijective_of_lower h,?_,h⟩
  intro t
  rw [←output_length s hk x t hx,←projection_length s hk x t]
  exact hf _

end XXZ.Paper93B.HR
