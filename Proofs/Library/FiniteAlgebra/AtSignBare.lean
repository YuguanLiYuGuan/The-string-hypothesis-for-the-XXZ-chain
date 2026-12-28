import XXZ.PhaseThreeRamifiedAnnulus

/-! The bare terms of the telescoping sum, as in the 4.19 files
FusionPhysicalAnnulus and FusionPhysicalRamifiedEndpoints. We absorb
the middle denominator into the even prefactor before specializing. -/
noncomputable section
open Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused.AtSign
open FusionPhysicalAnnulus
variable {q z : ℂ} {e : ℤ} {j i : ℕ}

def Sign (j : ℕ) (z : ℂ) : Prop := z = 1 ∨ (Odd j ∧ z = -1)

def U (j : ℕ) : ℂ[X] := if Even j then 1+X else 1

def den (q : ℂ) (e : ℤ) : ℂ[X] :=
  if e < 0 then X+C (q^(-e)) else if 0 < e then C (q^e)*X+1 else 1

def num (q : ℂ) (j : ℕ) (e : ℤ) : ℂ[X] :=
  if e < 0 then U j * (2*(X-C (q^(-e)))) else
    if 0 < e then U j * (2*(C (q^e)*X-1)) else 2*(X-1)

def D (q : ℂ) (j : ℕ) : ℂ[X] :=
  ∏ i ∈ range (j+1), den q (idx j i)

def N (q : ℂ) (j : ℕ) : ℂ[X] :=
  ∑ i ∈ range (j+1), num q j (idx j i) *
    ∏ k ∈ (range (j+1)).erase i, den q (idx j k)

def offsetD (j : ℕ) := ∑ i ∈ range (j+1), if idx j i < 0 then 1 else (0:ℕ)

theorem degree_U (j : ℕ) : (U j).natDegree ≤ 1 := by
  unfold U
  split
  · exact (natDegree_add_le ..).trans (max_le (by simp) (by simp))
  · simp

theorem degree_den (q : ℂ) (e : ℤ) : (den q e).natDegree ≤ 1 := by
  unfold den
  split
  · exact (natDegree_add_le ..).trans (max_le (by simp) (by simp))
  split
  · exact (natDegree_add_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans_eq natDegree_X) (by simp))
  · simp

theorem degree_num (q : ℂ) (j : ℕ) (e : ℤ) : (num q j e).natDegree ≤ 2 := by
  have h (P : ℂ[X]) (hp : P.natDegree ≤ 1) : (2*P).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le_of_le (show (2:ℂ[X]).natDegree ≤ 0 by simp) hp)
  unfold num
  split
  · exact natDegree_mul_le_of_le (degree_U j)
      (h _ ((natDegree_sub_le ..).trans (max_le (by simp) (by simp))))
  split
  · exact natDegree_mul_le_of_le (degree_U j)
      (h _ ((natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans_eq natDegree_X) (by simp))))
  · exact (h _ ((natDegree_sub_le ..).trans (max_le (by simp) (by simp)))).trans (by decide)

theorem degree_prod (q : ℂ) (j : ℕ) (S : Finset ℕ) :
    (∏ k ∈ S, den q (idx j k)).natDegree ≤ S.card := by
  apply (natDegree_prod_le _ _).trans
  simpa using sum_le_sum (s := S) (fun k _ => degree_den q (idx j k))

theorem degree_D (q : ℂ) (j : ℕ) : (D q j).natDegree ≤ j+1 := by
  simpa [D] using degree_prod q j (range (j+1))

theorem degree_N (q : ℂ) (j : ℕ) : (N q j).natDegree ≤ 2+(j+1) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le_of_le (degree_num q j _)
  exact (degree_prod ..).trans ((card_le_card (erase_subset ..)).trans_eq (card_range _))

theorem den_limit {q : ℕ → ℂ} (lim : Tendsto q atTop (𝓝 0)) (e : ℤ) (z : ℂ) :
    Tendsto (fun t => (den (q t) e).eval z) atTop (𝓝 (z^(if e<0 then 1 else (0:ℕ)))) := by
  rcases lt_trichotomy e 0 with he|rfl|he
  · simpa [den,he] using (tendsto_const_nhds (x:=z)).add
      (FusionPhysicalFrozenRows.positive_pow lim (by omega : 0 < -e))
  · simp [den]
  · simpa [den,he,he.not_gt] using
      ((FusionPhysicalFrozenRows.positive_pow lim he).mul_const z).add_const 1

theorem D_limit {q : ℕ → ℂ} (lim : Tendsto q atTop (𝓝 0)) (j : ℕ) (z : ℂ) :
    Tendsto (fun t => (D (q t) j).eval z) atTop (𝓝 (z^offsetD j)) := by
  simp only [D,eval_prod,offsetD,← Finset.prod_pow_eq_pow_sum]
  exact tendsto_finsetProd _ fun i _ => den_limit lim (idx j i) z

theorem den_ne (nq : q ≠ 0) (h : q^e*z+1 ≠ 0) : (den q e).eval z ≠ 0 := by
  unfold den
  split
  · rw [eval_add,eval_X,eval_C,zpow_neg]
    intro hz
    apply h
    have he := zpow_ne_zero e nq
    rw [← mul_inv_cancel₀ he,← mul_add,hz,mul_zero]
  split
  · simpa using h
  · simp

theorem identity (nq : q ≠ 0) (h : q^(idx j i)*z+1 ≠ 0) :
    (num q j (idx j i)).eval z =
      (den q (idx j i)).eval z * ((U j).eval z * bare q (idx j i) z) := by
  let e := idx j i
  change (num q j e).eval z = (den q e).eval z * ((U j).eval z * bare q e z)
  change q^e*z+1 ≠ 0 at h
  have nz := zpow_ne_zero e nq
  rcases lt_trichotomy e 0 with he|he|he
  · simp only [num,den,he,↓reduceIte,eval_mul,eval_ofNat,eval_sub,
      eval_add,eval_X,eval_C,zpow_neg,bare]
    rw [← mul_div_assoc,← mul_div_assoc,eq_div_iff h]
    field_simp
  · have even : Even j := ⟨i, by unfold e idx at he; omega⟩
    simp only [he,zpow_zero,one_mul] at h
    simp [num,den,bare,he,U,even]
    field_simp
    ring
  · simp only [num,den,he,he.not_gt,↓reduceIte,eval_mul,eval_ofNat,eval_sub,
      eval_add,eval_X,eval_C,eval_one,bare]
    field_simp

theorem N_eval (nq : q ≠ 0) (h : ∀ i ∈ range (j+1), q^(idx j i)*z+1 ≠ 0) :
    (N q j).eval z = (D q j).eval z * ((U j).eval z * ∑ i ∈ range (j+1), bare q (idx j i) z) := by
  rw [N,eval_finsetSum,D,eval_prod,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul,eval_prod,identity nq (h i hi),← mul_prod_erase _ _ hi]
  ring

theorem Sign.inv (hs : Sign j z) : z⁻¹ = z := by
  rcases hs with rfl|⟨_,rfl⟩ <;> simp

theorem Sign.ne (hs : Sign j z) : z ≠ 0 := by
  rcases hs with rfl|⟨_,rfl⟩ <;> norm_num

theorem Sign.safe (hs : Sign j z) (hq : ‖q‖ < 1) (i : ℕ) :
    q^(idx j i)*z+1 ≠ 0 := by
  have h : ‖z‖ = 1 := by rcases hs with rfl|⟨_,rfl⟩ <;> simp
  intro bad
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left bad)
  rw [norm_mul,norm_zpow,h,mul_one,norm_neg,norm_one] at hh
  have he := (zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp hh
  rw [he,zpow_zero,one_mul] at bad
  rcases hs with rfl|⟨⟨k,hk⟩,_⟩
  · norm_num at bad
  · unfold idx at he
    omega

theorem Sign.sum_zero (hs : Sign j z) (nq : q ≠ 0) (hq : ‖q‖ < 1) :
    ∑ i ∈ range (j+1), bare q (idx j i) z = 0 := by
  have he : ∑ i ∈ range (j+1), bare q (idx j i) z =
      -(∑ i ∈ range (j+1), bare q (idx j i) z) := by
    conv_lhs => rw [← sum_range_reflect (fun i => bare q (idx j i) z) (j+1)]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hl : idx j (j+1-1-i) = -idx j i := by unfold idx; have := mem_range.mp hi; omega
    have hz := hs.safe hq i
    have hr := mul_ne_zero (zpow_ne_zero (idx j i) nq) hs.ne
    rw [hl,bare,bare,zpow_neg,show (q^(idx j i))⁻¹*z = (q^(idx j i)*z)⁻¹ by
      rw [mul_inv,hs.inv]]
    generalize q^(idx j i)*z = x at hz hr ⊢
    have h : x⁻¹+1 = (x+1)/x := by field_simp; ring
    rw [h]
    field_simp
    ring
  linear_combination he / 2

theorem Sign.N_zero (hs : Sign j z) (nq : q ≠ 0) (hq : ‖q‖ < 1) :
    (N q j).eval z = 0 := by
  rw [N_eval nq (fun i _ => hs.safe hq i), hs.sum_zero nq hq,mul_zero,mul_zero]

end XXZ.Step61.Fixed.Comparison.Fused.AtSign
