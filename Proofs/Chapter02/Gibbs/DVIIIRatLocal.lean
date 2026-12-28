import AnnalsGibbs.DVIIIRecovery

/-! The rational L matrix and its four relevant diagonals. Use the same sites as PhaseFourSiteStripCross/Projection/Trace and prove the polynomial determinant directly. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

def S (η v : ℂ) (k : ℕ) := v + k*η
def p (η : ℂ) (k : ℕ) := k*η

theorem p_zero (η : ℂ) : p η 0 = 0 := by simp [p]

def L (M : ℕ) (η v : ℂ) : Matrix (Step61.Site.Fusion.Spin.State M) (Step61.Site.Fusion.Spin.State M) ℂ :=
  Matrix.of fun q r =>
    S η v (M-depth q) * (if q=r then 1 else 0) +
    p η (depth q) * (if opposite q=r then 1 else 0)

theorem L_apply (η v : ℂ) (f : Step61.Site.Fusion.Spin.State M → ℂ) (q : Step61.Site.Fusion.Spin.State M) :
    (L M η v *ᵥ f) q = S η v (M-depth q) * f q + p η (depth q) * f (opposite q) := by
  simp [Matrix.mulVec,dotProduct,L,add_mul,Finset.sum_add_distrib]

theorem S_reflected (η v : ℂ) (hk : k ≤ M) :
    S η (reflected M η v) (M-k) = -(v-η+k*η) := by
  rw [S,reflected,Nat.cast_sub hk]
  ring

theorem determinant (η v : ℂ) (hk : k ≤ M) :
    (v-η+k*η) * S η v (M-k) - p η k * p η (M+1-k) =
      S η v M * (v-η) := by
  unfold S p
  rw [Nat.cast_sub hk,Nat.cast_sub (by omega : k ≤ M+1),Nat.cast_add,Nat.cast_one]
  ring

theorem L_inverse (M : ℕ) (η v : ℂ) :
    L M η (reflected M η v) * L M η v = (-(S η v M*(v-η))) • 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  rw [←mulVec_mulVec,smul_mulVec,one_mulVec]
  funext q
  rw [L_apply,L_apply,S_reflected η v (depth_le q),Pi.smul_apply,smul_eq_mul]
  by_cases h : depth q = 0
  · simp only [h,p_zero,zero_mul,add_zero,Nat.cast_zero,Nat.sub_zero]
    ring
  have hq := depth_le q
  obtain ⟨hp,he⟩ := opposite_spec q h
  rw [L_apply,hp,he,show M-(M+1-depth q)=depth q-1 by omega,
    show S η v (depth q-1)=(v-η+depth q*η) by
      rw [S,Nat.cast_sub (by omega : 1 ≤ depth q),Nat.cast_one];ring]
  linear_combination -(f q) * determinant η v (depth_le q)

theorem L_unit (h₁ : S η v M ≠ 0) (h₂ : (v-η) ≠ 0) : IsUnit (L M η v) := by
  apply isUnit_of_mul_isUnit_right (x:=L M η (reflected M η v))
  rw [L_inverse]
  let z := -(S η v M*(v-η))
  have h : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h₁ h₂)
  exact ⟨⟨z • 1,z⁻¹ • 1,by rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ h,one_smul],
    by rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ h,one_smul]⟩,rfl⟩

def localAction (η v : ℂ) (G : EndSpace M) (a b : Bool) : EndSpace M :=
  Matrix.of fun k l =>
    (L M η (v+η) * spinLift G * (-L M η (-v-M*η))) (k,a) (l,b)

theorem localAction_apply (η v : ℂ) (G : EndSpace M) (a b : Bool) (i j : Fin (M+1)) :
    localAction η v G a b i j =
      ∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (i,a) (k,c) *
        ∑ l : Fin (M+1), G k l * -L M η (-v-M*η) (l,c) (j,b) := by
  rw [localAction,Matrix.of_apply,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_comm]
  simp [Matrix.mul_apply,spinLift,Fintype.sum_prod_type]

def scalar (M : ℕ) (η v : ℂ) := S η v (M+1)*v

theorem scalar_eq (M : ℕ) (η v : ℂ) :
    -L M η (-v-M*η) * L M η (v+η) =
      scalar M η v • (1 : Matrix (Step61.Site.Fusion.Spin.State M) (Step61.Site.Fusion.Spin.State M) ℂ) := by
  rw [Matrix.neg_mul,show -v-M*η=reflected M η (v+η) by unfold reflected;ring,
    L_inverse,neg_smul,neg_neg,add_sub_cancel_right,scalar,
    show S η (v+η) M=S η v (M+1) by unfold S;push_cast;ring]

def incoming (η : ℂ) (q : Step61.Site.Fusion.Spin.State M) :=
  if depth q = 0 then 0 else p η (M+1-depth q)

theorem incoming_eq (η : ℂ) (q r : Step61.Site.Fusion.Spin.State M) :
    p η (depth r) * (if opposite r=q then 1 else 0) =
      incoming η q * (if opposite q=r then 1 else 0) := by
  by_cases h : depth q=0
  · rw [incoming,ite_eq_left h,zero_mul]
    by_cases g : depth r=0
    · rw [g,p_zero,zero_mul]
    have he := (opposite_spec r g).1
    have hr := depth_le r
    rw [ite_eq_right (show opposite r≠q by intro e;rw [e,h] at he;omega),mul_zero]
  rw [incoming,ite_eq_right h]
  by_cases g : opposite q=r
  · subst r
    rw [(opposite_spec q h).1,(opposite_spec q h).2]
    simp
  rw [ite_eq_right g,mul_zero]
  by_cases hr : depth r=0
  · rw [hr,p_zero,zero_mul]
  have e : opposite r≠q := by rintro rfl;exact g (opposite_spec r hr).2
  rw [ite_eq_right e,mul_zero]

theorem L_transpose_apply (η v : ℂ) (f : Step61.Site.Fusion.Spin.State M → ℂ) (q : Step61.Site.Fusion.Spin.State M) :
    ((L M η v)ᵀ *ᵥ f) q =
      S η v (M-depth q) * f q + incoming η q * f (opposite q) := by
  simp only [Matrix.mulVec,dotProduct,L,Matrix.transpose_apply,Matrix.of_apply,incoming_eq η q]
  simp [add_mul,Finset.sum_add_distrib]

theorem inverse_block (η v : ℂ) (G : EndSpace M) (i j : Step61.Site.Fusion.Spin.State M) :
    (spinLift G * (-L M η (-v-M*η))) i j =
      S η v (depth j) * spinLift G i j - incoming η j * spinLift G i (opposite j) := by
  have hh : S η (-v-M*η) (M-depth j) = -S η v (depth j) := by
    rw [S,S,Nat.cast_sub (depth_le j)];ring
  rw [Matrix.mul_neg,Matrix.neg_apply]
  change -((spinLift G * L M η (-v-M*η))ᵀ j i) = _
  rw [Matrix.transpose_mul]
  change -(((L M η (-v-M*η))ᵀ *ᵥ fun q => spinLift G i q) j)=_
  rw [L_transpose_apply,hh]
  ring

theorem localAction_entry (η v : ℂ) (G : EndSpace M) (i j : Step61.Site.Fusion.Spin.State M) :
    localAction η v G i.2 j.2 i.1 j.1 =
      S η (v+η) (M-depth i) * (S η v (depth j) * spinLift G i j -
        incoming η j * spinLift G i (opposite j)) +
      p η (depth i) * (S η v (depth j) * spinLift G (opposite i) j -
        incoming η j * spinLift G (opposite i) (opposite j)) := by
  let A := spinLift G * (-L M η (-v-M*η))
  rw [localAction,Matrix.of_apply,Prod.mk.eta,Prod.mk.eta,Matrix.mul_assoc]
  change (L M η (v+η) *ᵥ (fun r => A r j)) i = _
  rw [L_apply]
  simp only [A,inverse_block]

def gap (M : ℕ) (η : ℂ) (k : ℕ) := p η k * p η (M+1-k)

theorem S_product (η v : ℂ) (hk : k≤M) :
    S η (v+η) (M-k) * S η v k = scalar M η v + gap M η k := by
  have h := determinant η (v+η) hk
  rw [add_sub_cancel_right,show S η (v+η) M=S η v (M+1) by unfold S;push_cast;ring] at h
  unfold scalar gap
  rw [mul_comm _ (S η v k)]
  exact sub_eq_iff_eq_add.mp h

theorem action_up (η v : ℂ) (G : EndSpace M) (i : Fin (M+1)) :
    localAction η v G false false i i =
      (scalar M η v + gap M η i.val)*G i i - gap M η i.val*G (lowerIndex i) (lowerIndex i) := by
  have h := localAction_entry η v G (i,false) (i,false)
  simp [depth,incoming,opposite,spinLift,←mul_assoc] at h
  rw [S_product η v (show i.val≤M by omega)] at h
  rw [h,sub_eq_add_neg]
  by_cases e : i=0 <;> simp [e,p_zero,gap,lowerIndex]

theorem action_down (η v : ℂ) (G : EndSpace M) (i : Fin (M+1)) :
    localAction η v G true true i i =
      (scalar M η v + gap M η (M-i.val))*G i i - gap M η (M-i.val)*G (higherIndex i) (higherIndex i) := by
  have h := localAction_entry η v G (i,true) (i,true)
  simp [depth,incoming,opposite,spinLift,←mul_assoc] at h
  rw [S_product η v (show M-i.val≤M by omega)] at h
  rw [h,sub_eq_add_neg]
  by_cases e : M-i.val=0 <;> simp [e,p_zero,gap,higherIndex]

theorem localAction_linear (η v : ℂ) (a b : Bool) (c d : ℂ) (G H : EndSpace M) :
    localAction η v (c • G+d • H) a b =
      c • localAction η v G a b + d • localAction η v H a b := by
  have he : spinLift (c • G+d • H) = c • spinLift G+d • spinLift H := by
    ext i j;simp [spinLift];split <;> simp
  ext i j
  simp only [localAction,he,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,Matrix.of_apply,
    Matrix.add_apply,Matrix.smul_apply]

theorem action_lower (η v : ℂ) (G : EndSpace M) (i j : Fin (M+1)) :
    localAction η v G true false i j =
      -(S η (v+η) (M-(M-i.val)) * incoming η (j,false) * G i (lowerIndex j)) +
      p η (M-i.val) * S η v j.val * G (higherIndex i) j := by
  have h := localAction_entry η v G (i,true) (j,false)
  simp [depth,opposite,spinLift] at h
  rw [h]
  unfold higherIndex lowerIndex
  ring

theorem action_upper (η v : ℂ) (G : EndSpace M) (i j : Fin (M+1)) :
    localAction η v G false true i j =
      -(S η (v+η) (M-i.val) * incoming η (j,true) * G i (higherIndex j)) +
      p η i.val * S η v (M-j.val) * G (lowerIndex i) j := by
  have h := localAction_entry η v G (i,false) (j,true)
  simp [depth,opposite,spinLift] at h
  rw [h]
  unfold higherIndex lowerIndex
  ring

#print axioms p_zero
#print axioms L_apply
#print axioms S_reflected
#print axioms determinant
#print axioms L_inverse
#print axioms L_unit
#print axioms localAction_apply
#print axioms scalar_eq
#print axioms incoming_eq
#print axioms L_transpose_apply
#print axioms inverse_block
#print axioms localAction_entry
#print axioms S_product
#print axioms action_up
#print axioms action_down
#print axioms localAction_linear
#print axioms action_lower
#print axioms action_upper
end XXZ.AnnalsGibbs.Product.Rational
end