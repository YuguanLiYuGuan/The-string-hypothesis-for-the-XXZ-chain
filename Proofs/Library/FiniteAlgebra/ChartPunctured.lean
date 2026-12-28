import XXZ.PhaseThreeChartBase

/-! Step 61 count §6. On the punctured neighbourhood, η can
be purely imaginary. Use just sinh η ≠ 0 and δ m η ≠ 0.
For equal degrees the diagonal i=j=n receives no contribution
from the second polynomial. Thus no other powers of exp η are
required to avoid unity. The argument specializes full_top,
Nearby.full_iff and output_full to this case. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m k : ℕ} {η : ℂ}

theorem base_top (F G : Kernel)
    (hf : ∀ i j, (F i j).natDegree ≤ i+j)
    (hg : ∀ i j, (G i j).natDegree ≤ i+j)
    (ha : ∀ i, diag F i i = 1) (x : Idx n n → ℂ) :
    (full F G x).coeff (n+n) = 1 := by
  rw [full_coeff F G hf hg,Auxiliary.output,Icc_self,sum_singleton,subTop_diag,top,map_sum,
    sum_eq_single_of_mem n (mem_range.mpr (by omega)),Nat.add_sub_cancel_right]
  · simp [subTerm,P,S,A,ha]
  intro i _ hne
  rcases lt_or_gt_of_ne hne with h|h
  · have he : P n n (n+n-i) = 0 := by
      simp [P,show ¬n+n-i<n by omega,show n+n-i ≠ n by omega]
    simp [subTerm,he]
  · have he : P n n i = 0 := by simp [P,h.not_gt,h.ne']
    have ht : S n n (leadS (diag G) n n) i = 0 := by simp [S,h.not_gt,h.ne']
    simp [subTerm,he,ht]

theorem original_regular (hs : sinh η ≠ 0) (x : Values n 0) :
    sample n (full (prodK (cosh η)) (diffK (cosh η)) x) =
      baseEquiv n (original n η x) + baseOffset n := by
  have h : exp η * exp (-η) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have he : exp η ≠ exp (-η) := by intro e;exact hs (by rw [sinh,e];ring)
  have hf := fun i j => (prodK_head (two_cosh η) h i j).1
  have hg := fun i j => (diffK_head (two_cosh η) h he i j).1
  have hu (i : ℕ) : diag (prodK (cosh η)) i i = 1 := by
    rw [(prodK_head (two_cosh η) h i i).2];simp [average]
  let y := baseCoeffs (original n η x)
  have heq : full (prodK (cosh η)) (diffK (cosh η)) x =
      Limit.monicValue 0 (2*n) y := by
    ext i
    rcases lt_trichotomy i (2*n) with hi|hi|hi
    · let v : Var n 0 := (baseIndex n).symm ⟨i,hi⟩
      have hh : eqIndex v = i := congrArg Fin.val ((baseIndex n).apply_symm_apply ⟨i,hi⟩)
      have hv : (Limit.monicValue 0 (2*n) y).coeff (eqIndex v) = Limit.segment n n 0 y v := by
        simp [Limit.segment,Limit.monic_coeff,Limit.monicVar,Limit.variableAt,hh,hi]
      rw [←hh,hv,full_coeff _ _ hf hg]
      exact (base_segment (original n η x) v).symm
    · rw [hi,two_mul n,base_top _ _ hf hg hu (n:=n),←two_mul n]
      simp [Limit.monic_coeff,Limit.monicVar]
    · rw [full_high _ _ hf hg _ _ (by omega)]
      simp [Limit.monic_coeff,Limit.monicVar,hi.not_gt,hi.ne']
  rw [heq]
  exact (basePoly_eval _).symm

theorem ordinary_second {a b : ℕ} (h : a = b) (η : ℂ) (Q T : ℂ[X]) (c : ℂ)
    (hd : T.natDegree ≤ b) (hh : T.coeff a = 0) :
    Nearby.secondAt η (coord a b c Q T) = T := by
  subst b
  ext i
  rw [Nearby.secondAt,second_coeff]
  rcases lt_trichotomy i a with hi|hi|hi
  · simp [S,hi,hi.ne,coord]
  · simp [S,hi,hh]
  · simp [S,hi.ne',hi.not_gt,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

theorem base_decoded (hm : 0 < m) (hp : δ m η ≠ 0) (hk : k*m ≤ n)
    (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    Auxiliary.scalar (recoverAt w d η x) = Auxiliary.scalar x.2.1 ∧
    first (recoverAt w d η x) = qMove w d (δ m η) x ∧
    C (δ m η) * Nearby.secondAt η (recoverAt w d η x) = tMove w d η (δ m η) x := by
  obtain ⟨hq,hq'⟩ := qdata_move hm hk (Nat.zero_le k) x w d (δ m η)
  obtain ⟨ht,ht',_⟩ := tdata_move hm hk (Nat.zero_le k) w d η (δ m η) x
  unfold recoverAt
  refine ⟨coord_scalar (p:=n-0*m) (b:=n+0*m) (a:=Auxiliary.scalar x.2.1) (by omega)
    _ _ (fun _ => scalar_one _ rfl),coord_first hq hq' _ _ _,?_⟩
  rw [ordinary_second (show n-0*m=n+0*m by simp) η _ _ _
    ((natDegree_C_mul_le _ _).trans ht) (by rw [coeff_C_mul,ht',mul_zero]),
    ←mul_assoc,←map_mul,mul_inv_cancel₀ hp,map_one,one_mul]

set_option maxHeartbeats 1000000 in
theorem output_full_regular (hm : 0 < m) (hs : sinh η ≠ 0) (hp : δ m η ≠ 0)
    (hk : k*m ≤ n) (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    output w d (η,x) = sample n
      (full (prodK (cosh η)) (diffK (cosh η)) (recoverAt w d η x)) := by
  obtain ⟨ha,hq,ht⟩ := base_decoded hm hp hk w d x
  have hn := (qdata_move hm hk (Nat.zero_le k) x w d (δ m η)).2
  have hB := (Nearby.first_monic x.2.1).2.trans_lt
    (show k-0 < k+0+1 by omega)
  have hV : (v0 d η x).natDegree < k+0+1 := Nat.lt_succ_of_le (moveV_bound _ _ _ _ _ _)
  funext i
  rw [Nearby.full_eq (by omega) hs,ha,hq]
  apply mul_left_cancel₀ hp
  have hh := normEval_scaled hs (node_pos i) hB hV
    (rfl : qMove w d (δ m η) x =
      monic x.1 * (first x.2.1).comp (orbitLambda m d) + C (δ m η)*leftMap w x.2.2)
    (rfl : tMove w d η (δ m η) x =
      monic x.1 * (v0 d η x).comp (orbitLambda m d) + C (δ m η)*rightMap w x.2.2)
    (Auxiliary.scalar x.2.1)
  rw [←ht,scale_W hs,eval_mul,eval_C] at hh
  dsimp only [sample,output]
  rw [hh,eval_add,eval_mul,eval_C,
    Limit.prod_eval (argSum_eval (node i) η) (argProd_eval (node i) η) _ hn]
  unfold pair Nearby.secondAt
  ring

theorem output_regular (hm : 0 < m) (hs : sinh η ≠ 0) (hp : δ m η ≠ 0)
    (hk : k*m ≤ n) (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    output w d (η,x) = baseEquiv n (original n η
      (unscaled n (δ m η)⁻¹ (baseRaw w d (η,scaleParam (δ m η) x)))) + baseOffset n := by
  rw [output_full_regular hm hs hp hk,
    cast_full (Nat.zero_mul m) (recoverAt w d η x),original_regular hs,scaled_recovery]

end XXZ.Step61.Chart
