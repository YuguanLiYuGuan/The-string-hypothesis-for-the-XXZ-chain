import XXZ.PhaseFourDetFixedRoots
import XXZ.PhaseFourDetNodeFinal

/-! Step68_jacobian §2. In ordinary coefficient coordinates, successive
divisions by linear factors would lose the degree at each step. For
the weighted coefficients the norm does not grow in a division. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Rational
variable {S K : ℝ} {P Q : ℂ[X]}

def Weighted (S K : ℝ) (P : ℂ[X]) := ∀ j : ℕ, ‖P.coeff j‖ * S^j ≤ K

theorem Weighted.linear (h : Weighted S K P) (hs : 1 ≤ S) (hk : 0 ≤ K)
    {a : ℂ} (ha : ‖a‖+1 ≤ S) : Weighted S K (P /ₘ (X-C a)) := by
  let Q := P /ₘ (X-C a)
  have hs' : 0 < S := by linarith
  have hb (j : ℕ) (hj : Q.natDegree < j) : ‖Q.coeff j‖ * S^j ≤ K := by
    rw [coeff_eq_zero_of_natDegree_lt hj,norm_zero,zero_mul]
    exact hk
  intro i
  by_cases hi : Q.natDegree < i
  · exact hb i hi
  have hu (j : ℕ) (hj : j ≤ Q.natDegree+1) : ‖Q.coeff j‖*S^j ≤ K := by
    induction hj using Nat.decreasingInduction with
    | self => exact hb _ (by omega)
    | of_succ j _ ih =>
      apply le_of_mul_le_mul_right _ hs'
      rw [mul_assoc,←pow_succ]
      have he : Q.coeff j=P.coeff (j+1)+a*Q.coeff (j+1) := coeff_divByMonic_X_sub_C_rec _ _ _
      rw [he]
      apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
      rw [add_mul,norm_mul,mul_assoc]
      apply (add_le_add (h _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))).trans
      nlinarith
  exact hu i (by omega)

theorem successive (P : ℂ[X]) (hQ : Q.Monic) (a : ℂ) :
    P /ₘ ((X-C a)*Q)=(P /ₘ (X-C a)) /ₘ Q := by
  let L := X-C a
  let F := P /ₘ L
  have hl : L.Monic := monic_X_sub_C a
  refine (div_modByMonic_unique _ (P %ₘ L+L*(F %ₘ Q)) (hl.mul hQ) ⟨?_,?_⟩).1
  · change P %ₘ L+L*(F %ₘ Q)+L*Q*(F /ₘ Q)=P
    rw [add_assoc,mul_assoc,←mul_add,modByMonic_add_div]
    exact modByMonic_add_div _ _
  rw [degree_mul]
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · refine (degree_modByMonic_lt _ hl).trans_le ?_
    rw [degree_eq_natDegree hl.ne_zero,degree_eq_natDegree hQ.ne_zero,←Nat.cast_add]
    exact_mod_cast Nat.le_add_right _ _
  rw [degree_mul,WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hl.ne_zero)]
  exact degree_modByMonic_lt _ hQ

theorem Weighted.divide (h : Weighted S K P) (hs : 1 ≤ S) (hk : 0 ≤ K)
    (hm : Q.Monic) (hr : ∀ a, Q.IsRoot a → ‖a‖+1 ≤ S) :
    Weighted S K (P /ₘ Q) := by
  have hu (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖+1 ≤ S) :
      Weighted S K (P /ₘ (t.map (fun x => X-C x)).prod) := by
    induction t using Multiset.induction_on generalizing P with
    | empty => simpa using h
    | cons a t ih =>
      have hm' : (t.map (fun x => X-C x)).prod.Monic :=
        monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
      rw [Multiset.map_cons,Multiset.prod_cons,successive _ hm']
      exact ih (h.linear hs hk (ht a (by simp))) (fun b hb => ht b (by simp [hb]))
  have hv := hu Q.roots (fun a ha => hr a ((mem_roots hm.ne_zero).mp ha))
  rwa [←(IsAlgClosed.splits Q).eq_prod_roots_of_monic hm] at hv

end XXZ.Step65.Orbits.Rational

end

noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational
open Annulus Step37 FcWronskian Step60.Fusion
variable {S K : ℝ} {P Q : ℂ[X]} {N : ℕ}

def cost (N : ℕ) (S : ℝ) := ((N:ℝ)+1)*S^N

theorem div_bound (hd : P.natDegree ≤ N) (hs : 1 ≤ S)
    (hm : Q.Monic) (hr : ∀ a, Q.IsRoot a → ‖a‖+1 ≤ S) :
    coeffSum (P /ₘ Q) ≤ cost N S * coeffSum P := by
  have hp := coeffSum_nonneg P
  have hf : Weighted S (S^N * coeffSum P) P := by
    intro j
    by_cases hj : j ≤ N
    · rw [mul_comm (S^N)]
      refine mul_le_mul ?_ (pow_le_pow_right₀ hs hj) (by positivity) hp
      exact (coeff_euclidean _ _).trans (euclidean_le hp fun _ hz => value_unit hz _)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hj)),norm_zero,zero_mul]
    positivity
  have hg := hf.divide hs (by positivity) hm hr
  rw [cost,mul_assoc]
  apply sum_of_coeff (by rw [natDegree_divByMonic _ hm];omega)
  intro j
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hs)).trans (hg j)

theorem mod_bound (hd : P.natDegree ≤ N) (hs : 1 ≤ S)
    (hm : Q.Monic) (hr : ∀ a, Q.IsRoot a → ‖a‖+1 ≤ S) :
    coeffSum (P %ₘ Q) ≤ ((N:ℝ)+1)*(1+coeffSum Q*cost N S)*coeffSum P := by
  have hc := div_bound hd hs hm hr
  apply (coeffSum_le (natDegree_modByMonic_le_left.trans hd)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul,mul_assoc (coeffSum Q)]
  have hp := coeffSum_nonneg P
  have hq := coeffSum_nonneg Q
  apply euclidean_le (add_nonneg hp (mul_nonneg hq ((coeffSum_nonneg _).trans hc)))
  intro z hz
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add (value_unit hz _)
    (mul_le_mul (value_unit hz _) ((value_unit hz _).trans hc) (norm_nonneg _) hq)

theorem shift_small {t : ℂ} (ht : t.re=0) (v : ℂ) :
    ‖s (v+t)‖ ≤ 2+4*‖s v‖ := by
  obtain ⟨hs,hc⟩ := imaginary_hyp ht
  have ha : ‖sinh (v+t)‖ ≤ ‖sinh v‖+‖cosh v‖ := by
    rw [sinh_add]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc)
      (mul_le_of_le_one_right (norm_nonneg _) hs)
  have hb : ‖cosh v‖^2 ≤ 1+‖s v‖ := by
    rw [←norm_pow,←cosh_shift]
    simpa only [norm_one] using norm_add_le (1:ℂ) (s v)
  rw [s,norm_pow,s,norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans
  rw [s,norm_pow] at hb
  nlinarith [sq_nonneg (‖sinh v‖-‖cosh v‖)]

theorem prod_root {t : ℂ} (ht : t.re=0) (hr : ∀ a, Q.IsRoot a → ‖a‖ ≤ K)
    {y : ℂ} (hy : (Step61.Limit.prodForm (cosh t) Q.natDegree Q).IsRoot y) :
    ‖y‖ ≤ 2+4*K := by
  obtain ⟨u,hu⟩ := sinh_sq_surj 0 y
  have hu' : s u=y := by simpa [s] using hu
  rw [←hu'] at hy ⊢
  rw [IsRoot,Step61.Limit.prod_eval (argSum_eval u t) (argProd_eval u t) _ rfl] at hy
  rcases mul_eq_zero.mp hy with h|h
  · have hh := shift_small (t:=-(t/2)) (by simp [ht]) (u+t/2)
    rw [add_neg_cancel_right] at hh
    exact hh.trans (by linarith [hr _ h])
  have hh := shift_small (t:=t/2) (by simp [ht]) (u-t/2)
  rw [sub_add_cancel] at hh
  exact hh.trans (by linarith [hr _ h])

end XXZ.Step65.Orbits.Rational
