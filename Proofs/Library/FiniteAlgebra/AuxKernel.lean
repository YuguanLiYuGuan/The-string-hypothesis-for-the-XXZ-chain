import XXZ.PhaseThreeCenterPolynomial

/-! Both equations (5) and (10) in Step 61 have output degree i+j
or less on the input monomial pair (i,j). Use the diagonal i+j=k
to extract the weight-(p+b-k) component of the k-th coefficient. -/
noncomputable section
open Finset
namespace XXZ.Step61.Auxiliary
open Step37.WeightedMap
variable {p b : ℕ}

abbrev Kernel := ℕ → ℕ → Polynomial ℂ
def diag (F : Kernel) (i j : ℕ) := (F i j).coeff (i+j)

def subTop (F G : Kernel) (p b l m : ℕ) : MvPolynomial (Idx p b) ℂ :=
  ∑ i ∈ range (m+1), subTerm (fun i j => (F i j).coeff l) (fun i j => (G i j).coeff l)
    (leadS (diag G) p b) p b i (m-i)

def output (F G : Kernel) (p b l : ℕ) :=
  ∑ m ∈ Icc l (p+b), subTop F G p b l m

def site (F G : Kernel) (i : Idx p b) := output F G p b (eqIndex i)

variable (F G : Kernel)
open MvPolynomial

theorem subTop_diag (l : ℕ) : subTop F G p b l l = top (diag F) (diag G) p b l := by
  unfold subTop top
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [subTerm,diag,h,leadS]

theorem subTop_scale (hpb : p ≤ b) (x : Idx p b → ℂ) (l m : ℕ) :
    substitute wt x (subTop F G p b l m) =
      Polynomial.C (eval x (subTop F G p b l m)) * Polynomial.X^(p+b-m) := by
  apply Polynomial.funext
  intro t
  rw [substitute_eval,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,mul_comm]
  simp only [subTop,map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [term_scale _ _ _ hpb,h]

theorem component_site (hpb : p ≤ b) (i : Idx p b) (k : ℕ) (hk : out i ≤ k) :
    weightedHomogeneousComponent wt k (site F G i) =
    weightedHomogeneousComponent wt k (main (diag F) (diag G) i) := by
  apply MvPolynomial.funext
  intro x
  simp only [← sub_coeff,site,output,map_sum, Polynomial.finsetSum_coeff]
  have hi : eqIndex i < p+b := (finSumFinEquiv i).isLt
  rw [sum_eq_single_of_mem (eqIndex i) (mem_Icc.mpr ⟨le_rfl,hi.le⟩),subTop_diag]
  · rfl
  intro j hj hne
  rw [subTop_scale F G hpb,Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have := (mem_Icc.mp hj).1
  change p+b-eqIndex i ≤ k at hk
  rw [if_neg (show k ≠ p+b-j by omega),mul_zero]

theorem site_general (hpb : p ≤ b) (ha : ∀ i, diag F i i = 1) (hc : Skew (diag G)) :
    Module.Finite (ring (@site p b F G)) (MvPolynomial (Idx p b) ℂ) ∧
      General (@site p b F G) ((p+b).choose p) :=
  general_low hpb _ _ ha hc _ (component_site F G hpb)

end XXZ.Step61.Auxiliary

