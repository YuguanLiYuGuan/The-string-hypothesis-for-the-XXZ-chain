import XXZ.PhaseThreeDimensionFinal

/-! Auxiliary equation (5) out of the exceptional set. These lemmas
identify actual polynomial solutions and coefficient arrays, including
the one omitted coefficient in the unequal-degree case. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step61.Nearby
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d n r a p b : ℕ} {η : ℂ}

theorem outside (hη : 0 < η.re) : Off (cosh η) := by
  have h (i : ℕ) (hi : 0 < i) : exp η ^ i ≠ exp (-η) ^ i := by
    intro e
    rw [←exp_nat_mul,←exp_nat_mul,mul_neg] at e
    exact sinh_right (v:=i*η) (by simp;positivity) (by rw [sinh,e,sub_self,zero_div])
  exact ⟨exp η,exp (-η),two_cosh η,by rw [←exp_add,add_neg_cancel,exp_zero],
    by simpa using h 1 (by omega),h⟩

theorem diag_D (hη : 0 < η.re) (hp : p < b) :
    diag (diffK (cosh η)) b p = δ (b-p) η := by
  have e : exp η ≠ exp (-η) := by intro h;exact sinh_right hη (by rw [sinh,h];ring)
  rw [(diffK_head (two_cosh η) (by rw [←exp_add,add_neg_cancel,exp_zero]) e b p).2,
    ite_eq_right hp.not_ge,delta,δ,sinh,sinh,←exp_nat_mul,←exp_nat_mul,mul_neg]
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem first_monic (x : Idx p b → ℂ) :
    (first x).Monic ∧ (first x).natDegree = p := by
  have h : (first x).coeff p = 1 := by rw [first_coeff];simp [P]
  have hd : (first x).natDegree = p :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (first_high x))
      (le_natDegree_of_ne_zero (h.trans_ne one_ne_zero))
  exact ⟨by rw [Monic,leadingCoeff,hd,h],hd⟩

theorem coord_inv (x : Idx p b → ℂ) (c : ℕ → ℕ → ℂ) :
    coord p b (scalar x) (first x) (second c x) = x := by
  funext i
  cases i with
  | inl j =>
    simp [coord,first_coeff,P]
  | inr j =>
    by_cases he : j.val = p
    · have hp : p < b := he ▸ j.isLt
      simp [coord,scalar,A,he,hp]
      congr 2
      exact Fin.ext he.symm
    · simp [coord,second_coeff,S,he]

theorem full_eq (hpb : p ≤ b) (hη : sinh η ≠ 0) (x : Idx p b → ℂ) :
    full (prodK (cosh η)) (diffK (cosh η)) x =
    C (scalar x)*Limit.prodForm (cosh η) p (first x) +
      W η (second (diag (diffK (cosh η))) x) (first x) := by
  apply positive_ext
  intro u hu
  have hs : s (u+η/2)-s (u-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  rw [q_eval (argSum_eval u η) (argProd_eval u η) hpb x,eval_add,mul_add,W_eval,
    eval_mul,eval_C,Limit.prod_eval (argSum_eval u η) (argProd_eval u η) _ (first_monic x).2]
  ring

theorem full_iff {z : ℂ} (hz : Off z) (ha : a ≤ n)
    (x : Values n a) (y : Limit.Point n) :
    (∀ i, MvPolynomial.eval x (atSite z n a i) = Limit.segment n n a y i) ↔
    full (prodK z) (diffK z) x = Limit.monicValue 0 (2*n) y := by
  obtain ⟨j,l,h,h',hne,hpow⟩ := hz
  have hf := fun i j' => (prodK_head h h' i j').1
  have hg := fun i j' => (diffK_head h h' hne i j').1
  have hc := diffK_skew h h' hne hpow
  have hu (i : ℕ) : diag (prodK z) i i = 1 := by
    rw [(prodK_head h h' i i).2];simp [average]
  have ht : n-a+(n+a) = 2*n := by omega
  have hl (i : Var n a) : (Limit.monicValue 0 (2*n) y).coeff (eqIndex i) =
      Limit.segment n n a y i := by
    have hi : eqIndex i < 2*n := (finSumFinEquiv i).isLt.trans_le ht.le
    simp [Limit.segment,hi,Limit.monic_coeff,Limit.monicVar,Limit.variableAt]
  have hv (i : Var n a) :
      (full (prodK z) (diffK z) x).coeff (eqIndex i) =
      MvPolynomial.eval x (atSite z n a i) := full_coeff _ _ hf hg _ _
  constructor
  · intro he
    ext i
    rcases lt_trichotomy i (2*n) with hi|hi|hi
    · let v : Var n a := finSumFinEquiv.symm ⟨i,by omega⟩
      have hh : eqIndex v = i := by simp [eqIndex,v]
      rw [←hh,hv,hl,he]
    · rw [hi,←ht,full_top _ _ (by omega) hf hg hu hc,ht]
      simp [Limit.monic_coeff,Limit.monicVar]
    · rw [full_high _ _ hf hg _ _ (by omega)]
      simp [Limit.monic_coeff,Limit.monicVar,show ¬i<2*n by omega,hi.ne']
  · intro he i
    rw [←hv,he,hl]

end XXZ.Step61.Nearby

