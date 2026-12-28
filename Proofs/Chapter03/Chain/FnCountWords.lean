import FnCount
import Mathlib.Analysis.Normed.Operator.Mul

/-! The exponential of an inner derivation. The argument with commuting
left and right multiplications follows OAI.KadisonKastler.exp_boundedCommutator_apply,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/KadisonKastler/ExponentialCommutator.lean
(Apache-2.0, Lean 4.34.1). Here the scalar field is real, the sign is
chosen for V K - K V and the conclusion is a HasSum statement. We use
mathlib4 v4.36.0, Apache-2.0, NormedSpace.exp_series_hasSum_exp'. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

open NormedSpace
section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def derivation (K : A) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip K - ContinuousLinearMap.mul ℝ A K

omit [CompleteSpace A] in
theorem derivation_apply (K X : A) : derivation K X = X * K - K * X := rfl

theorem exp_apply (L : A →L[ℝ] A) (X : A) :
    HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) • (L^n) X) (exp L X) :=
  (ContinuousLinearMap.apply ℝ A X).hasSum (exp_series_hasSum_exp' (𝕂:=ℝ) L)

theorem exp_left (K X : A) :
    exp (ContinuousLinearMap.mul ℝ A K) X = exp K * X := by
  have hp (n : ℕ) : (ContinuousLinearMap.mul ℝ A K ^ n) X = K^n * X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,mul_assoc]
      rfl
  apply (exp_apply _ X).unique
  simpa only [hp,smul_mul_assoc] using (exp_series_hasSum_exp' (𝕂:=ℝ) K).mul_right X

theorem exp_right (K X : A) :
    exp ((ContinuousLinearMap.mul ℝ A).flip K) X = X * exp K := by
  have hp (n : ℕ) : ((ContinuousLinearMap.mul ℝ A).flip K ^ n) X = X * K^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ,mul_apply_eq_comp,ih,← mul_assoc]
      rfl
  apply (exp_apply _ X).unique
  simpa only [hp,mul_smul_comm] using (exp_series_hasSum_exp' (𝕂:=ℝ) K).mul_left X

theorem exp_derivation (K X : A) (u : ℝ) :
    exp (u • derivation K) X = exp (u • (-K)) * X * exp (u • K) := by
  let : NormedAlgebra ℚ (A →L[ℝ] A) := .restrictScalars ℚ ℝ _
  let L := ContinuousLinearMap.mul ℝ A (u • (-K))
  let R := (ContinuousLinearMap.mul ℝ A).flip (u • K)
  have hc : Commute R L := by
    apply ContinuousLinearMap.ext
    intro Y
    exact mul_assoc _ _ _
  have he : u • derivation K = R + L := by
    simp only [L,R,derivation,map_smul,map_neg,smul_add,smul_neg,sub_eq_add_neg]
  rw [he,exp_add_of_commute hc,mul_apply_eq_comp]
  exact (exp_right _ _).trans (congrArg (fun Y => Y * exp (u • K)) (exp_left _ X))

end

theorem conjugate_series (K X : Physical N) (u : ℝ) :
    HasSum (fun n : ℕ => (u^n / n.factorial) • (derivation K ^ n) X) (conjugate K X u) := by
  rw [conjugate,← exp_derivation]
  have hp (n : ℕ) : ((u • derivation K)^n) X = u^n • (derivation K^n) X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' u,pow_succ' (derivation K),mul_apply_eq_comp,mul_apply_eq_comp,
        ih,smul_apply,map_smul,smul_smul]
  simpa only [hp,smul_smul,div_eq_mul_inv,mul_comm]
    using exp_apply (u • derivation K) X

#print axioms exp_derivation
#print axioms conjugate_series



/-! In each nested commutator we discard terms disjoint from the
current support. Using the constant function 1 on the remaining leaves
counts the words before cancellations. Using the identity sums them.
Pascal's identity is Nat.choose_succ_succ' in mathlib4 v4.36.0. -/

def delay {E : Type} [Zero E] (f : ℕ → E) : ℕ → E
  | 0 => 0
  | l+1 => f l

def words {E : Type} [AddCommMonoid E] (a : Finset ℤ) (T : ℤ → Physical N)
    (f : Physical N → E) : ℕ → ℕ → Finset ℤ → Physical N → E
  | 0, l, _, V => if l = 0 then f V else 0
  | n+1, l, s, V =>
    (∑ i ∈ a ∩ inner s, words a T f n l s (bracket T V i)) +
      delay (fun k => ∑ i ∈ a ∩ outer s, words a T f n k (grow s i) (bracket T V i)) l

theorem words_zero {E : Type} [AddCommMonoid E] (f : Physical N → E)
    {n l : ℕ} (h : n < l) : words a T f n l s V = 0 := by
  induction n generalizing s V l with
  | zero => simp [words,h.ne']
  | succ n ih =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [words,delay,ih (show n < l+1 by omega),ih (show n < l by omega),sum_const_zero,
        add_zero]

def number (d M n l : ℕ) := n.choose l * M^l * (d+l)^(n-l)

theorem number_step (d M n l : ℕ) :
    (d+l) * number d M n l + delay (fun k => M * number (d+1) M n k) l =
      number d M (n+1) l := by
  cases l with
  | zero => simp [delay,number,pow_succ,mul_comm]
  | succ l =>
    simp only [delay,number,Nat.choose_succ_succ',Nat.succ_sub_succ_eq_sub]
    rw [show d+1+l = d+(l+1) by omega]
    by_cases hl : l+1 ≤ n
    · rw [show n-l = n-(l+1)+1 by omega,pow_succ,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < l+1),pow_succ]
      ring

abbrev countWords (a : Finset ℤ) (T : ℤ → Physical N) :=
  words a T (fun _ => (1:ℕ))

theorem count_le {d M : ℕ} (hd : s.card ≤ d) (hm : (outer s).card ≤ M)
    (n l : ℕ) : countWords a T n l s V ≤ number d M n l := by
  induction n generalizing s V d l with
  | zero =>
    cases l <;> simp [countWords,words,number]
  | succ n ih =>
    rw [← number_step]
    unfold countWords
    rw [words]
    refine Nat.add_le_add ?_ ?_
    · have h : (a ∩ inner s).card ≤ d+l :=
        ((card_le_card (inter_subset_right : a ∩ inner s ⊆ inner s)).trans
        ((card_le_card (filter_subset _ _)).trans hd)).trans (Nat.le_add_right _ _)
      exact (sum_le_sum (fun i _ => ih (V:=bracket T V i) hd hm l)).trans
        (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ h)
    · cases l with
      | zero => exact le_rfl
      | succ l =>
        simp only [delay]
        have h : (a ∩ outer s).card ≤ M := (card_le_card inter_subset_right).trans hm
        refine le_trans (b := ∑ _i ∈ a ∩ outer s, number (d+1) M n l) ?_ ?_
        · refine sum_le_sum fun i hi => ih ?_ ((grow_outer (mem_inter.mp hi).2).trans hm) l
          rw [grow_card (mem_inter.mp hi).2]
          omega
        · rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ h

theorem count_for_intervals (m : ℕ) (f g : ℕ → ℤ) (n l : ℕ) :
    let s := (range m).biUnion fun i => Icc (f i) (g i)
    let d := ∑ i ∈ range m, (g i + 1 - f i).toNat
    countWords a T n l s V ≤ n.choose l * (2*m)^l * (d+l)^(n-l) :=
  count_le (intervals m f g).1 (intervals m f g).2 n l

abbrev groupSum (a : Finset ℤ) (T : ℤ → Physical N) := words a T id

theorem norm_group {J : ℝ} (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (n l : ℕ) :
    ‖groupSum a T n l s V‖ ≤ (countWords a T n l s V : ℝ) * ((2*J)^n * ‖V‖) := by
  induction n generalizing l s V with
  | zero => cases l <;> simp [groupSum,countWords,words]
  | succ n ih =>
    have aux (u : Finset ℤ) (hu : u ⊆ a) (p : ℤ → Finset ℤ) (k : ℕ) :
        ‖∑ i ∈ u, groupSum a T n k (p i) (bracket T V i)‖ ≤
        ((∑ i ∈ u, countWords a T n k (p i) (bracket T V i) : ℕ) : ℝ) *
          ((2*J)^(n+1) * ‖V‖) := by
      rw [Nat.cast_sum,sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (ih _).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using sum_bracket_bound (s:={i}) (T:=T) (J:=J) (by simpa using ht i (hu hi)) V
    unfold groupSum countWords
    simp only [words,Nat.cast_add,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (aux _ inter_subset_left (fun _ => s) l) ?_)
    cases l with
    | zero => simp [delay]
    | succ l => exact aux _ inter_subset_left (grow s) l

#print axioms words_zero
#print axioms number_step
#print axioms count_le
#print axioms count_for_intervals
#print axioms norm_group


theorem sum_delay {E : Type} [AddCommMonoid E] (n : ℕ) (f : ℕ → E) :
    ∑ l ∈ range (n+1), delay f l = ∑ l ∈ range n, f l := by
  rw [sum_range_succ']
  simp [delay]

theorem split_bracket (h : localOn a T s V) :
    derivation (∑ i ∈ a, T i) V =
    (∑ i ∈ a ∩ inner s, bracket T V i) + ∑ i ∈ a ∩ outer s, bracket T V i := by
  have hd : Disjoint (a ∩ inner s) (a ∩ outer s) := by
    rw [disjoint_left]
    exact fun _ hi hj => (mem_sdiff.mp (mem_inter.mp hj).2).2 (mem_inter.mp hi).2
  rw [derivation_apply,mul_sum,sum_mul,← sum_sub_distrib,← sum_union hd]
  symm
  apply sum_subset (union_subset inter_subset_left inter_subset_left)
  intro i hi hn
  refine sub_eq_zero.mpr (h i hi ?_).eq
  intro hi'
  by_cases h1 : i ∈ inner s
  · exact hn (mem_union_left _ (mem_inter.mpr ⟨hi,h1⟩))
  · exact hn (mem_union_right _ (mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hi',h1⟩⟩))

theorem nested (h : localOn a T s V) (hr : separated a T) (n : ℕ) :
    (derivation (∑ i ∈ a, T i) ^ n) V = ∑ l ∈ range (n+1), groupSum a T n l s V := by
  induction n generalizing s V with
  | zero => simp [groupSum,words]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,split_bracket h,map_add,map_sum,map_sum]
    simp only [groupSum,words,sum_add_distrib]
    rw [sum_delay,sum_comm (s:=range (n+1+1)),sum_comm (s:=range (n+1))]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [sum_range_succ,words_zero id (Nat.lt_succ_self n),add_zero]
      exact ih (step h hr (mem_inter.mp hi).1 (Subset.refl _) (mem_inter.mp hi).2)
    · apply sum_congr rfl
      intro i hi
      exact ih (step h hr (mem_inter.mp hi).1 (fun _ hj => mem_insert_of_mem (mem_insert_of_mem hj)) (by simp [grow,inner_iff]))

#print axioms nested
end XXZ.AnnalsGibbs.Original.Growth
end
