import StringsIX.FlipIXTQ

/-! In the periodic basis the reflection exchanges the two exponents.
In the open basis it translates and negates the polynomial variable.
Both changes of basis preserve the prescribed number of coefficients. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

theorem Period.half (h : Period z Ω) (w : ℂ) :
    s z ((Ω-w)/2) = (z⁻¹*I) * c z (w/2) ∧
    c z ((Ω-w)/2) = (-(I*z)) * s z (w/2) := by
  have e : z*((Ω-w)/2) = (Real.pi/2:ℂ)*I - z*(w/2) := by
    rw [←mul_div_assoc,mul_sub,h.eq]
    ring
  have ha : sinh ((Real.pi/2:ℂ)*I) = I := by simp [sinh_mul_I]
  have hb : cosh ((Real.pi/2:ℂ)*I) = 0 := by simp [cosh_mul_I]
  constructor
  · rw [s_ne h.ne,c,e,sinh_sub,ha,hb]
    ring
  rw [c,s_ne h.ne,e,cosh_sub,ha,hb]
  have hn := h.ne
  field_simp
  ring

theorem Period.square (h : Period z Ω) (w : ℂ) :
    s z ((Ω-w)/2)^2 = -s z (w/2)^2 + -(z⁻¹^2) := by
  rw [(h.half w).1,c,s_ne h.ne,mul_pow,mul_pow,I_sq,mul_pow]
  linear_combination -(z⁻¹^2) * cosh_sq_sub_sinh_sq (z*(w/2))

def reflectPer (z κ : ℂ) (q : Fin (M+1) → ℂ) (i : Fin (M+1)) :=
  κ * (z⁻¹*I)^(M-i.val) * (-(I*z))^i.val * q i.rev

theorem Period.eval_per (h : Period z Ω) (L : ℕ) (κ : ℂ) (q : Fin (M+1) → ℂ)
    (τ τ' : ℂ → ℂ) (η η' v v' : ℂ) :
    (Q.periodic L M (s z) (c z) τ' η' v').eval (reflectPer z κ q) =
      pull Ω κ ((Q.periodic L M (s z) (c z) τ η v).eval q) := by
  funext w
  simp only [Equation.eval,Q.periodic,pull,dotProduct,mul_sum]
  refine Fintype.sum_equiv (Fin.revPerm (n:=M+1)) _ _ fun i => ?_
  have he : (Fin.revPerm i).val = M-i.val := by
    change i.rev.val = M-i.val
    rw [Fin.val_rev]
    omega
  rw [(h.half w).1,(h.half w).2,he,show M-(M-i.val)=i.val by omega,mul_pow,mul_pow]
  rw [reflectPer,show Fin.revPerm i = i.rev by rfl]
  ring

def openTerm (z : ℂ) (i j : ℕ) :=
  (-1:ℂ)^i * (-(z⁻¹^2))^(j-i) * j.choose i

theorem open_sum (z x : ℂ) (j : Fin (M+1)) :
    (∑ i : Fin (M+1), x^i.val * openTerm z i.val j.val) =
      (-x + -(z⁻¹^2))^j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x^i * openTerm z i j.val),add_pow]
  calc
    _ = ∑ i ∈ range (j.val+1), x^i * openTerm z i j.val := by
      symm
      refine sum_subset (range_mono (by omega : j.val+1 ≤ M+1)) ?_
      intro i _ hi
      simp only [mem_range] at hi
      simp [openTerm,Nat.choose_eq_zero_of_lt (by omega : j.val < i)]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [openTerm,neg_eq_neg_one_mul x,mul_pow]
      ring

def reflectOpen (z : ℂ) (q : Fin (M+1) → ℂ) (i : Fin (M+1)) :=
  ∑ j : Fin (M+1), openTerm z i.val j.val * q j

theorem Period.eval_open (h : Period z Ω) (L : ℕ) (q : Fin (M+1) → ℂ)
    (τ τ' : ℂ → ℂ) (η η' : ℂ) (g k g' k' : ℝ) :
    (Q.openEnds L M (s z) (c z) τ' η' g' k').eval (reflectOpen z q) =
      pull Ω 1 ((Q.openEnds L M (s z) (c z) τ η g k).eval q) := by
  funext w
  simp only [Equation.eval,Q.openEnds,pull,one_mul,dotProduct,reflectOpen,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [←mul_assoc,←sum_mul,open_sum,h.square]

def physicalScale (Ω : ℂ) : Prop := conj Ω = Ω ∨ conj Ω = -Ω

def phaseQ (Ω : ℂ) (M : ℕ) : ℂ :=
  if conj Ω = Ω ∨ Even M then 1 else I

theorem phaseQ_ne (Ω : ℂ) (M : ℕ) : phaseQ Ω M ≠ 0 := by
  unfold phaseQ
  split
  · exact one_ne_zero
  exact I_ne_zero

theorem phaseQ_real (hΩ : physicalScale Ω) (M : ℕ) :
    (conj Ω = Ω ∧ conj (phaseQ Ω M) = phaseQ Ω M) ∨
      (conj Ω = -Ω ∧ conj (phaseQ Ω M) = phaseQ Ω M * (-1:ℂ)^M) := by
  by_cases h : conj Ω = Ω
  · exact Or.inl ⟨h,by simp [phaseQ,h]⟩
  refine Or.inr ⟨Or.resolve_left hΩ h,?_⟩
  rcases Nat.even_or_odd M with he|ho
  · simp [phaseQ,he,he.neg_one_pow]
  simp [phaseQ,h,Nat.not_even_iff_odd.mpr ho,ho.neg_one_pow]

theorem hyperbolicScale : physicalScale (Real.pi*I) := Or.inr (by simp)

theorem trigonometricScale : physicalScale Real.pi := Or.inl (by simp)

theorem phaseQ_sin (M : ℕ) : phaseQ Real.pi M = 1 := by simp [phaseQ]

theorem phaseQ_even (Ω : ℂ) (hM : Even M) : phaseQ Ω M = 1 := by simp [phaseQ,hM]

theorem phaseQ_odd (hM : Odd M) : phaseQ (Real.pi*I) M = I := by
  have he : conj ((Real.pi:ℂ)*I) ≠ (Real.pi:ℂ)*I := by
    intro e
    have hi := congrArg Complex.im e
    simp at hi
    linarith [Real.pi_pos]
  unfold phaseQ
  rw [ite_eq_right (not_or.mpr ⟨he,Nat.not_even_iff_odd.mpr hM⟩)]

theorem Period.per_solution (h : Period z Ω) (hΩ : physicalScale Ω)
    {η : ℂ} {φ : ℝ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ}
    (hq : (Q.periodic L M (s z) (c z) τ η (twist (φ+Real.pi*L))).RealSolution q) :
    (Q.periodic L M (s z) (c z) (perEigen M τ) (Ω-η) (twist φ)).RealSolution
      (reflectPer z (phaseQ Ω M) q) := by
  unfold Equation.RealSolution
  rw [h.eval_per L _ q τ _ η _ (twist (φ+Real.pi*L))]
  exact ⟨pull_ne (phaseQ_ne _ _) hq.1,h.periodic_TQ _ _ _ hq _,
    pull_real (h.periodic_Q η (φ+Real.pi*L) τ L q) hq.2.2 (phaseQ_real hΩ M)⟩

theorem Period.open_solution (h : Period z Ω) (hΩ : physicalScale Ω)
    {η : ℂ} {g k : ℝ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ}
    (hq : (Q.openEnds L M (s z) (c z) τ η g k).RealSolution q) :
    (Q.openEnds L M (s z) (c z) (openEigen τ) (Ω-η) (-g) (-k)).RealSolution
      (reflectOpen z q) := by
  unfold Equation.RealSolution
  rw [h.eval_open L q τ _ η _ g k]
  refine ⟨pull_ne one_ne_zero hq.1,h.open_TQ _ _ _ _ hq _,
    pull_real (h.open_Q η g k τ L q) hq.2.2 ?_⟩
  rcases hΩ with e|e
  · exact Or.inl ⟨e,map_one _⟩
  exact Or.inr ⟨e,by simp⟩

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.hyperbolicScale
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.trigonometricScale
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.phaseQ_sin
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.phaseQ_even
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.phaseQ_odd
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.half
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.square
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.eval_per
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.open_sum
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.eval_open
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.phaseQ_ne
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.phaseQ_real
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.per_solution
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_solution
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
