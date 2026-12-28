import XXZ.PhaseFourGAngleWBoundary

/-! Step 69, step69_sum_alt.md (4)–(5). The symmetric exponential
sum is written as a sum of cosh. Differentiation is only applied to
the finite sum, and the endpoint calculations include equality in
the angle bound. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

def allowed (α : ℝ) (r : DetRow) (m : ℝ) :=
  |principal (argument α r m)| ≤ π - |residue α r|

def Covered (α : ℝ) (r : DetRow) :=
  ∀ i ∈ Finset.range r.len, allowed α r (index r.len i + 1) ∧
    allowed α r (index r.len i - 1)

def mode (α : ℝ) (r : DetRow) (a h m : ℝ) :=
  cosh (principal (argument α r m) * a + m*h)

def modeDeriv (α : ℝ) (r : DetRow) (a m : ℝ) :=
  m * sinh (principal (argument α r m) * a)

def D (α : ℝ) (r : DetRow) (a h : ℝ) :=
  members r.len (ends (mode α r a h))

def D₁ (α : ℝ) (r : DetRow) (a : ℝ) :=
  members r.len (ends (modeDeriv α r a))

def endpointSinh (α : ℝ) (t : DetRow) (a h : ℝ) :=
  sinh (residue α t * a - t.len*h)

variable {α a : ℝ} {r t : DetRow}

theorem D_deriv (α : ℝ) (r : DetRow) (a : ℝ) : HasDerivAt (D α r a) (D₁ α r a) 0 := by
  have h (m : ℝ) : HasDerivAt (fun x => mode α r a x m) (modeDeriv α r a m) 0 := by
    have hv := (((hasDerivAt_id' (0:ℝ)).const_mul m).const_add
      (principal (argument α r m)*a)).cosh
    rw [modeDeriv,mul_comm m]
    simpa only [mode,mul_zero,add_zero,mul_one] using hv
  unfold D D₁ members ends
  exact HasDerivAt.fun_sum fun i _ => (h _).add (h _)

theorem endpointSinh_deriv (α : ℝ) (t : DetRow) (a : ℝ) :
    HasDerivAt (endpointSinh α t a) (-(t.len:ℝ)*cosh (residue α t * a)) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (t.len:ℝ)).const_sub (residue α t*a)).sinh
  unfold endpointSinh
  rw [mul_comm (-(t.len:ℝ))]
  simpa only [mul_zero,sub_zero,mul_one] using h

theorem rowFactor_positive (ha : 0 < a) (hB : |residue α t| ≤ |residue α r|)
    {m : ℝ} (hm : allowed α r m) :
    sinh (π*a) * rowFactor α r t a (m+t.len) =
      cosh ((residue α t - principal (argument α r m))*a) := by
  let u := principal (argument α r m)
  have hb : |u| ≤ π - |residue α r| := hm
  have hh : |residue α t-u| ≤ π := (abs_sub _ _).trans (by linarith)
  have hθ : π-(residue α t-u) ∈ Icc (0:ℝ) (2*π) := by
    rcases abs_le.mp hh with ⟨h,h'⟩
    constructor <;> linarith
  have he : r.phase+t.phase+(m+t.len)*(π*α) =
      π-(residue α t-u) + ⌊(argument α r m+π)/(2*π)⌋*(2*π) := by
    have h := principal_add (argument α r m)
    unfold u residue
    unfold argument at h ⊢
    linarith
  rw [rowFactor,he,angleFactor_periodic ha,angleFactor_eq ha hθ,sub_sub_cancel]

theorem rowFactor_negative (hr : r.Symmetric) (ha : 0 < a)
    (hB : |residue α t| ≤ |residue α r|) {m : ℝ} (hm : allowed α r m) :
    sinh (π*a) * rowFactor α r t a (-m+t.len) =
      cosh ((residue α t + principal (argument α r m))*a) := by
  obtain ⟨n,hn⟩ := hr.2
  let u := principal (argument α r m)
  have hb : |u| ≤ π - |residue α r| := hm
  have hh : |residue α t+u| ≤ π := (abs_add_le _ _).trans (by linarith)
  have hθ : π-(residue α t+u) ∈ Icc (0:ℝ) (2*π) := by
    rcases abs_le.mp hh with ⟨h,h'⟩
    constructor <;> linarith
  have he : r.phase+t.phase+(-m+t.len)*(π*α) =
      π-(residue α t+u) + ((n-⌊(argument α r m+π)/(2*π)⌋:ℤ):ℝ)*(2*π) := by
    have h := principal_add (argument α r m)
    rw [Int.cast_sub]
    unfold u residue
    unfold argument at h ⊢
    rw [hn] at h ⊢
    linarith
  rw [rowFactor,he,angleFactor_periodic ha,angleFactor_eq ha hθ,sub_sub_cancel]

theorem weighted_reflection (hr : r.Symmetric) (ha : 0 < a)
    (hB : |residue α t| ≤ |residue α r|) {m : ℝ} (hm : allowed α r m) :
    let F := rowFactor α r t a
    sinh (π*a) * (moment F (m+t.len) + moment F (-m+t.len)) =
      2 * (t.len*cosh (residue α t*a) * mode α r a 0 m -
        sinh (residue α t*a) * modeDeriv α r a m) := by
  dsimp only
  rw [moment,moment,mul_add,mul_left_comm (sinh _) (m+_),
    mul_left_comm (sinh _) (-m+_),rowFactor_positive ha hB hm,rowFactor_negative hr ha hB hm,
    sub_mul,add_mul (residue α t) _ a,cosh_sub,cosh_add,mode,modeDeriv,mul_zero,add_zero]
  ring

theorem weighted_ends (hr : r.Symmetric) (ha : 0 < a)
    (hB : |residue α t| ≤ |residue α r|) {x : ℝ}
    (h1 : allowed α r (x+1)) (h2 : allowed α r (x-1)) :
    let F := rowFactor α r t a
    sinh (π*a) * (ends (moment F) (x+t.len) + ends (moment F) (-x+t.len)) =
      2 * (t.len*cosh (residue α t*a) * ends (mode α r a 0) x -
        sinh (residue α t*a) * ends (modeDeriv α r a) x) := by
  have hp := weighted_reflection hr ha hB h1
  have hn := weighted_reflection hr ha hB h2
  dsimp only at hp hn ⊢
  unfold ends
  rw [show x+t.len+1 = x+1+t.len by ring,show x+t.len-1 = x-1+t.len by ring,
    show -x+t.len+1 = -(x-1)+t.len by ring,show -x+t.len-1 = -(x+1)+t.len by ring]
  linear_combination hp + hn

theorem weighted_sum (hr : r.Symmetric) (ha : 0 < a)
    (hB : |residue α t| ≤ |residue α r|) (hc : Covered α r) :
    let F := rowFactor α r t a
    sinh (π*a) * members r.len (fun x => ends (moment F) (x+t.len)) =
      t.len*cosh (residue α t*a) * D α r a 0 - sinh (residue α t*a) * D₁ α r a := by
  let F := rowFactor α r t a
  let f := fun x => ends (moment F) (x+t.len)
  have hu : members r.len (fun x => sinh (π*a) * (f x + f (-x))) =
      members r.len (fun x => 2 * (t.len*cosh (residue α t*a) * ends (mode α r a 0) x -
        sinh (residue α t*a) * ends (modeDeriv α r a) x)) :=
    Finset.sum_congr rfl (fun i hi => weighted_ends hr ha hB (hc i hi).1 (hc i hi).2)
  rw [members_mul,members_add,members_reflect,members_mul,members_sub,
    members_mul,members_mul] at hu
  change sinh (π*a) * members r.len f = _
  rw [D,D₁]
  linarith

theorem W_derivative (hr : r.Symmetric) (ht : t.Symmetric) (ha : 0 < a)
    (hA : |residue α r| ≤ π) (hB : |residue α t| ≤ |residue α r|) (hc : Covered α r) :
    sinh (π*a) * W r.len t.len (rowFactor α r t a) =
      -deriv (fun h => D α r a h * endpointSinh α t a h) 0 / 2 +
        2 * orientation (residue α r) * sinh ((π-|residue α r|)*a) * sinh (residue α t*a) := by
  have h := (D_deriv α r a).fun_mul (endpointSinh_deriv α t a)
  have he : endpointSinh α t a 0 = sinh (residue α t*a) := by simp [endpointSinh]
  rw [W_eq_endpoints (rowFactor_even hr ht ha α),mul_sub,← mul_div_assoc,weighted_sum hr ha hB hc,
    rowFactor_endpoint_diff ht ha hA hB,h.deriv,he]
  ring

end StringAngles
end XXZ.Step70.Angles
