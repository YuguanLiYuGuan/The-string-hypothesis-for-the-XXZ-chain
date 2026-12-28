import XXZ.PhaseThreeAuxPairEval

/-! The coordinate formula recovers the full polynomial, including
its monic top coefficient. No untested truncation is used. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Auxiliary
open Step37.FcWronskian
variable {p b : ℕ} (F G : Kernel)

def part (x : Idx p b → ℂ) (i j : ℕ) : ℂ[X] :=
  C (scalar x * (first x).coeff i * (first x).coeff j) * F i j +
  C ((second (diag G) x).coeff i * (first x).coeff j) * G i j

def full (x : Idx p b → ℂ) : ℂ[X] :=
  ∑ k ∈ range (p+b+1), ∑ i ∈ range (k+1), part F G x i (k-i)

theorem full_coeff (hf : ∀ i j, (F i j).natDegree ≤ i+j)
    (hg : ∀ i j, (G i j).natDegree ≤ i+j)
    (x : Idx p b → ℂ) (l : ℕ) :
    (full F G x).coeff l = MvPolynomial.eval x (output F G p b l) := by
  unfold full output
  rw [finsetSum_coeff,map_sum]
  trans ∑ m ∈ Icc l (p+b), (∑ i ∈ range (m+1), part F G x i (m-i)).coeff l
  · symm
    refine sum_subset (fun i hi => mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) ?_
    intro m hm hl
    simp only [mem_Icc,mem_range] at *
    rw [finsetSum_coeff]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [part,coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((hf i (m-i)).trans_lt (by omega : i+(m-i)<l)),
      coeff_eq_zero_of_natDegree_lt ((hg i (m-i)).trans_lt (by omega : i+(m-i)<l))]
    ring
  refine sum_congr rfl fun m _ => ?_
  rw [subTop,finsetSum_coeff,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [part,coeff_add,coeff_C_mul,coeff_C_mul]
  simp only [scalar,subTerm,map_add,map_mul,MvPolynomial.eval_C,
    first_coeff,second_coeff]
  ring

theorem first_high (x : Idx p b → ℂ) (i : ℕ) (hi : p < i) :
    (first x).coeff i = 0 := by
  rw [first_coeff,P,dif_neg (by omega),if_neg hi.ne',map_zero]

theorem second_high (c : ℕ → ℕ → ℂ) (x : Idx p b → ℂ) (i : ℕ) (hi : b < i) :
    (second c x).coeff i = 0 := by
  rw [second_coeff]
  by_cases h : i=p
  · simp [S,h]
  · simp [S,h,show ¬i<b by omega,hi.ne']

theorem full_top (hpb : p ≤ b)
    (hf : ∀ i j, (F i j).natDegree ≤ i+j)
    (hg : ∀ i j, (G i j).natDegree ≤ i+j)
    (ha : ∀ i, diag F i i = 1) (hc : Skew (diag G)) (x : Idx p b → ℂ) :
    (full F G x).coeff (p+b) = 1 := by
  rw [full_coeff F G hf hg,output,Icc_self,sum_singleton,subTop_diag,top,map_sum,
    sum_eq_single_of_mem b (mem_range.mpr (by omega)),Nat.add_sub_cancel_right]
  · by_cases h : p = b
    · subst b
      simp [subTerm, P, S, A, ha]
    · have h' : p < b := lt_of_le_of_ne hpb h
      have hn : diag G b p ≠ 0 := fun h0 => h ((hc.zero b p).mp h0).symm
      simp [subTerm, S, P, h'.ne', show ¬b<p by omega, leadS, hn]
  intro i hi hne
  rcases lt_or_gt_of_ne hne with h|h
  · have he : P p b (p+b-i) = 0 := by
      simp [P,show ¬p+b-i<p by omega,show p+b-i ≠ p by omega]
    simp [subTerm,he]
  · have he : P p b i = 0 := by simp [P,show ¬i<p by omega,show i ≠ p by omega]
    have ht : S p b (leadS (diag G) p b) i = 0 := by
      simp [S,show ¬i<b by omega,show i ≠ p by omega,h.ne']
    simp [subTerm,he,ht]

theorem full_high (hf : ∀ i j, (F i j).natDegree ≤ i+j)
    (hg : ∀ i j, (G i j).natDegree ≤ i+j) (x : Idx p b → ℂ) (l : ℕ) (hl : p+b < l) :
    (full F G x).coeff l = 0 := by
  rw [full_coeff F G hf hg,output,Icc_eq_empty_of_lt hl,sum_empty,map_zero]

end XXZ.Step61.Auxiliary

