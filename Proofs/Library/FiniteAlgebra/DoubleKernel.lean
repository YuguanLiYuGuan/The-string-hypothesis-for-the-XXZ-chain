import XXZ.PhaseThreeDoubleLead
import XXZ.PhaseThreeExtend

/-! Step 61 rank, §§3–4. After extending a putative dependence
to arbitrary values for the paired variables, extract successive
top coefficients. The last alternant is a change of monic basis
in a Vandermonde matrix at the fixed single nodes. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Double
open Step37
variable {n b : ℕ} {κ : Type*}

theorem alt_ne_zero {r : Fin n → ℕ} (hr : Degrees 0 r)
    {x : Fin n → ℝ} (hx : Function.Injective x) : alt r x ≠ 0 := by
  intro h
  unfold alt at h
  obtain ⟨a,ha,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let J := univ.filter fun i => a i ≠ 0
  have hJ : J.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image J r hJ
  let F := ∑ i ∈ J, C (a i) * Chebyshev.S ℝ (r i : ℤ)
  have hF : F = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hx
    · intro l
      have H := congrFun hker l
      simp only [mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply] at H
      rw [← sum_filter_of_ne (p := fun i => a i ≠ 0)
        (fun i _ hi h0 => hi (by rw [h0,mul_zero]))] at H
      simpa only [F, J, eval_finsetSum, eval_mul, eval_C, mul_comm] using H
    · rw [Fintype.card_fin]
      have ht := hr.tail j (Nat.zero_le _)
      apply lt_of_le_of_lt (b := r j) _ (by omega)
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_le _ _).trans ((natDegree_S _).le.trans (hmax i hi))
  have H : F.coeff (r j) = a j := by
    unfold F
    rw [finsetSum_coeff, sum_eq_single_of_mem j hj]
    · have hm := (monic_S (r j)).coeff_natDegree
      rw [natDegree_S] at hm
      rw [coeff_C_mul, hm, mul_one]
    · intro i hi hne
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [natDegree_S]
      exact lt_of_le_of_ne (hmax _ hi) (hr.anti.injective.ne hne)
  rw [hF,coeff_zero] at H
  exact (mem_filter.mp hj).2 H.symm

private theorem points_cons (hb : 2*(b+1) ≤ n+2) (hb' : 2*b ≤ n)
    (y : Fin (n+2-2*(b+1)) → ℝ) (e : n-2*b = n+2-2*(b+1))
    (z : Fin b → ℝ) (t : ℝ) :
    points hb y (Fin.cons t z) =
    Fin.cons t (Fin.cons (-t) (points hb' (y ∘ Fin.cast e) z)) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [show (0 : Fin (n+2)) = plus hb 0 by rfl,points_plus]
    rfl
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (n+1)).succ = minus hb 0 by rfl,points_minus]
      simp [minus]
    | succ i =>
      rw [Fin.cons_succ,Fin.cons_succ]
      rcases indices hb' i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [show (plus hb' k).succ.succ = plus hb k.succ by
          apply Fin.ext; simp only [plus, Fin.val_succ]; omega,
          points_plus, points_plus, Fin.cons_succ]
      · rw [show (minus hb' k).succ.succ = minus hb k.succ by
          apply Fin.ext; simp only [minus, Fin.val_succ]; omega,
          points_minus, points_minus, Fin.cons_succ]
      · rw [show (single hb' k).succ.succ = single hb (Fin.cast e k) by
          apply Fin.ext; simp only [single, Fin.val_succ, Fin.val_cast]; omega,
          points_single,points_single, Function.comp_apply]

theorem Degrees.drop {r : Fin (n+2) → ℕ} (hr : Degrees (b+1) r) :
    Degrees b (fun i : Fin n => r i.succ.succ) := by
  refine ⟨fun _ _ h => hr.anti (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr h)),?_,?_⟩
  · intro i j hi he hj
    apply hr.pair <;> simp only [Fin.val_succ] <;> omega
  · intro i hi
    have h := hr.tail i.succ.succ (by simp only [Fin.val_succ]; omega)
    simp only [Fin.val_succ] at h
    omega

private theorem remove_pair (I : Finset κ) (r : κ → Fin (n+2) → ℕ)
    (hr : ∀ v ∈ I, Degrees (b+1) (r v)) (E : ℕ) (hE : ∀ v ∈ I, r v 0 ≤ E+1)
    (c : κ → ℝ) (x : Fin n → ℝ)
    (hc : ∀ t : ℝ, ∑ v ∈ I, c v * alt (r v) (Fin.cons t (Fin.cons (-t) x)) = 0) :
    ∑ v ∈ I.filter (fun v => r v 0 = E+1), c v * alt (fun i => r v i.succ.succ) x = 0 := by
  have hf : ∑ v ∈ I, C (c v) * pairAlt (r v) x = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    simp only [Set.mem_ofPred_eq,eval_finsetSum,eval_mul,eval_C,pairAlt_eval,eval_zero,hc]
  have h := congrArg (fun f : ℝ[X] => f.coeff (E+1+E)) hf
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h
  have hn : (-1:ℝ)^E - (-1:ℝ)^(E+1) ≠ 0 := by
    rw [pow_succ]
    have hne : (-1:ℝ)^E ≠ 0 := pow_ne_zero _ (by norm_num)
    intro hzero
    apply hne
    linarith
  apply (mul_eq_zero.mp (show ((-1:ℝ)^E - (-1:ℝ)^(E+1)) *
    (∑ v ∈ I.filter (fun v => r v 0 = E+1), c v * alt (fun i => r v i.succ.succ) x) = 0 from ?_)).resolve_left hn
  refine Eq.trans ?_ h
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [pairAlt_coeff x (hr v hv) E (hE v hv)]
  split <;> ring

private theorem unrestricted_kernel (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ)
    (hy : Function.Injective y) (I : Finset κ) (r : κ → Fin n → ℕ)
    (hr : ∀ v ∈ I, Degrees b (r v)) (hinj : Set.InjOn r I)
    (c : κ → ℝ) (hc : ∀ z : Fin b → ℝ, ∑ v ∈ I, c v * alt (r v) (points hb y z) = 0) :
    ∀ v ∈ I, c v = 0 := by
  classical
  induction b generalizing n I with
  | zero =>
    intro v hv
    let z : Fin 0 → ℝ := fun _ => 0
    have hs : Function.Injective (points hb y z) := by
      intro i j he
      obtain ⟨k,rfl⟩ := (indices hb i).resolve_left (by rintro ⟨k,_⟩; exact Fin.elim0 k)
        |>.resolve_left (by rintro ⟨k,_⟩; exact Fin.elim0 k)
      obtain ⟨l,rfl⟩ := (indices hb j).resolve_left (by rintro ⟨l,_⟩; exact Fin.elim0 l)
        |>.resolve_left (by rintro ⟨l,_⟩; exact Fin.elim0 l)
      rw [points_single,points_single] at he
      exact congrArg _ (hy he)
    have h := hc z
    rw [sum_eq_single_of_mem v hv] at h
    · exact (mul_eq_zero.mp h).resolve_right (alt_ne_zero (hr v hv) hs)
    · intro w hw hne
      exfalso
      apply hne
      apply hinj hw hv
      funext i
      have := (hr v hv).tail i (by simp)
      have := (hr w hw).tail i (by simp)
      omega
  | succ b ih =>
    obtain _|_|n := n
    · omega
    · omega
    intro v hv
    by_contra hv0
    let J := I.filter fun w => c w ≠ 0
    obtain ⟨u, hu, hmax⟩ := exists_max_image J (fun w => r w 0) ⟨v,mem_filter.mpr ⟨hv,hv0⟩⟩
    have hJI : J ⊆ I := filter_subset _ _
    let E := r u (0 : Fin (n+1)).succ
    have huE : r u 0 = E+1 := (hr u (hJI hu)).first
    let K := J.filter fun w => r w 0 = E+1
    have hKI : K ⊆ I := (filter_subset _ _).trans hJI
    have hdeg : ∀ w ∈ J, r w 0 ≤ E+1 := fun w hw => (hmax w hw).trans_eq huE
    let r' := fun w (i : Fin n) => r w i.succ.succ
    have hr' : ∀ w ∈ K, Degrees b (r' w) := fun w hw => (hr _ (hKI hw)).drop
    have hinj' : Set.InjOn r' K := by
      intro w hw s hs he
      have h0 : r w 0 = r s 0 := (mem_filter.mp hw).2.trans (mem_filter.mp hs).2.symm
      apply hinj (hKI hw) (hKI hs)
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          rw [(hr _ (hKI hw)).first,(hr _ (hKI hs)).first] at h0
          exact Nat.succ.inj h0
        | succ i => exact congrFun he i
    have hb' : 2*b ≤ n := by omega
    have e : n-2*b = n+2-2*(b+1) := by omega
    have hy' : Function.Injective (y ∘ Fin.cast e) :=
      hy.comp (by intro i j hij; apply Fin.ext; simpa only [Fin.val_cast] using congrArg Fin.val hij)
    have H (z : Fin b → ℝ) : ∑ w ∈ K, c w * alt (r' w) (points hb' (y ∘ Fin.cast e) z) = 0 := by
      apply remove_pair J r (fun w hw => hr w (hJI hw)) E hdeg c
      intro t
      have h := hc (Fin.cons t z)
      rw [points_cons hb hb' y e z t, ← sum_filter_of_ne (p := fun w => c w ≠ 0)
        (fun w _ hw h0 => hw (by rw [h0,zero_mul]))] at h
      exact h
    exact (mem_filter.mp hu).2
      (ih hb' _ hy' K r' hr' hinj' H u (mem_filter.mpr ⟨hu,huE⟩))

theorem kernel (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ) (Z : Finset ℝ)
    (hy : Function.Injective y) (hyp : ∀ i j, y i ≠ -y j)
    (hZ : Z.card = 2*b) (hZp : ∀ r ∈ Z, ∀ t ∈ Z, r ≠ -t)
    (hdis : ∀ r ∈ Z, ∀ i, y i ≠ r ∧ y i ≠ -r)
    (c : Fin b.centralBinom → ℝ)
    (hc : ∀ z : Fin b → ℝ, Function.Injective z → (∀ i, z i ∈ Z) →
      ∑ v, c v * alt (d hb v) (points hb y z) = 0) :
    ∀ v, c v = 0 := by
  have h := extend hb y Z hy hyp hZ hZp hdis c hc
  exact fun v => unrestricted_kernel hb y hy univ (d hb) (fun w _ => d_degrees hb w)
    (d_injective hb).injOn c h v (mem_univ _)

end XXZ.Step61.Fixed.Double
