import XXZ.PhaseThreeChartRank

/-! The regular correction in Step 60 §6.1 and Step 61 (15).
On polynomials of degree < m the shifted difference has kernel
the constants. Its image consists of the polynomials vanishing at −1. -/
noncomputable section
open Polynomial Complex Finset Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d : ℕ} {η : ℂ} {T : ℂ[X]}

theorem w_end (η : ℂ) (P Q : ℂ[X]) : (W η P Q).eval (-1) = 0 := by
  unfold W
  simp only [eval_finsetSum,eval_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hh (d : ℕ) : (Auxiliary.neg (cosh η) d).eval (-1) = 0 := by
    unfold Auxiliary.neg
    induction d using Nat.twoStepInduction with
    | zero => simp [lucas]
    | one => simp [lucas]
    | more d h₀ h₁ => simp [lucas,h₀,h₁]
  unfold diffK
  split <;> simp [hh]

theorem w_add (hn : sinh η ≠ 0) (A B Q : ℂ[X]) :
    W η (A+B) Q = W η A Q + W η B Q := by
  apply positive_ext
  intro v hv
  have hs : s (v+η/2)-s (v-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hn
  apply mul_left_cancel₀ hs
  rw [eval_add,mul_add,W_eval,W_eval,W_eval,eval_add,eval_add]
  ring

theorem w_scale (hn : sinh η ≠ 0) (c : ℂ) (A Q : ℂ[X]) :
    W η (C c*A) Q = C c*W η A Q := by
  apply positive_ext
  intro v hv
  have hs : s (v+η/2)-s (v-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hn
  apply mul_left_cancel₀ hs
  rw [eval_mul,eval_C,mul_left_comm,W_eval,W_eval,eval_mul,eval_mul,eval_C,eval_C]
  ring

theorem w_small (hn : sinh η ≠ 0) (hm : 0 < m) (A : Space m) :
    (W η A.val 1).degree < m := by
  apply lt_of_le_of_lt degree_le_natDegree
  apply WithBot.coe_lt_coe.mpr
  have hh : A.val.natDegree < m := by
    by_cases hv : A.val = 0
    · rw [hv,natDegree_zero];exact hm
    exact (natDegree_lt_iff_degree_lt hv).mpr (mem_degreeLT.mp A.property)
  exact (W_le hn _ _).trans_lt (by simpa)

def diffOne (hn : sinh η ≠ 0) (hm : 0 < m) : Space m →ₗ[ℂ] Space m where
  toFun A := ⟨W η A.val 1 + C (A.val.eval (-1)),mem_degreeLT.mpr
    ((degree_add_le _ _).trans_lt (max_lt (w_small hn hm A)
      (degree_C_le.trans_lt (by exact_mod_cast hm))))⟩
  map_add' := by
    intro A B
    apply Subtype.ext
    simp only [Submodule.coe_add,w_add hn,eval_add,map_add]
    ring
  map_smul' := by
    intro c A
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply,smul_eq_C_mul,
      w_scale hn,eval_mul,eval_C,map_mul,mul_add]

theorem w_shift {P Q : ℂ[X]} (h : W η P Q = 0) :
    EqualShifts P Q η := by
  have he : ∀ u : ℂ, cosh u ≠ 0 → detShift η P Q u = 0 := by
    intro u hu
    have hd := W_det η P Q u
    rw [h,eval_zero,mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left hu
  intro u
  by_cases hu : cosh u = 0
  · have hh := sub_eq_zero.mp (show s (u+η/2)-s (u-η/2)=0 by rw [two_shifts,hu];ring)
    rw [hh]
  exact sub_eq_zero.mp (he u hu)

theorem diff_injective (hm : 0 < m) (hd : d.Coprime m) (hη : sinh (angle d m) ≠ 0) :
    Function.Injective (diffOne hη hm) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T ht
  have h : W (angle d m) T.val 1 + C (T.val.eval (-1)) = 0 := congrArg Subtype.val ht
  have he := congrArg (eval (-1)) h
  rw [eval_add,w_end,eval_C,zero_add,eval_zero] at he
  rw [he,map_zero,add_zero] at h
  have ho : NoOrbit (orbitLambda m d) 1 := by
    intro c hc
    have hh := natDegree_le_of_dvd hc one_ne_zero
    rw [natDegree_sub_C,lambda_deg,natDegree_one] at hh
    omega
  have hi : T.val ∈ degreeLT ℂ ((1:ℂ[X]).natDegree+1*(orbitLambda m d).natDegree) := by
    rw [natDegree_one,lambda_deg,one_mul,zero_add];exact T.property
  have hk : (⟨T.val,hi⟩ : Space _) ∈ LinearMap.ker (bracket (angle d m) 1 _) :=
    LinearMap.mem_ker.mpr (by funext u;exact sub_eq_zero.mpr (w_shift h u))
  rw [br_ker hm hd one_ne_zero ho] at hk
  obtain ⟨t,ht⟩ := hk
  have hlt := mem_degreeLT.mp t.property
  have ht' : 1*t.val.comp (orbitLambda m d) = T.val := congrArg Subtype.val ht
  have h0 : t.val.natDegree = 0 := by
    by_cases hz : t.val = 0
    · rw [hz,natDegree_zero]
    have := (natDegree_lt_iff_degree_lt hz).mpr hlt
    omega
  have ht0 := eq_C_of_natDegree_eq_zero h0
  rw [one_mul,ht0,C_comp] at ht'
  apply Subtype.ext
  change T.val = 0
  rw [←ht',eval_C] at he
  rw [←ht',he,map_zero]

theorem difference_image (hm : 0 < m) (hd : d.Coprime m) (hη : sinh (angle d m) ≠ 0)
    (ht : T.degree < m) (he : T.eval (-1) = 0) :
    ∃ U : ℂ[X], U.degree < m ∧ W (angle d m) U 1 = T := by
  have : FiniteDimensional ℂ (Space m) := (degreeLTEquiv ℂ _).symm.finiteDimensional
  obtain ⟨U,hU⟩ := LinearMap.surjective_of_injective
    (diff_injective hm hd hη) (⟨T,mem_degreeLT.mpr ht⟩ : Space m)
  have h : W (angle d m) U.val 1 + C (U.val.eval (-1)) = T := congrArg Subtype.val hU
  have e := congrArg (eval (-1)) h
  rw [eval_add,w_end,eval_C,zero_add,he] at e
  rw [e,map_zero,add_zero] at h
  exact ⟨_,mem_degreeLT.mp U.property,h⟩

end XXZ.Step61.Chart

