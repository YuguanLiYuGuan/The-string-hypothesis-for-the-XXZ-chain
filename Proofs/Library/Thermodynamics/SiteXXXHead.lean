import XXZ.PhaseFourSiteXXXPoly
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Step 60 isotropic §3, step 63 ends (10)–(11).
For each shifted monomial calculate the first three coefficients.
The two extra powers of X avoid indices below zero. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Site.XXX

variable {n m k l i j : ℕ} {a b : ℂ} {p c : ℂ[X]}

structure Leading (p : ℂ[X]) (k : ℕ) (a b : ℂ) : Prop where
  bound : p.natDegree ≤ k
  monic : p.coeff k = 1
  next : (X^2*p).coeff (k+1) = a
  second : (X^2*p).coeff k = b

theorem Leading.one : Leading 1 0 0 0 := by
  constructor <;> simp [coeff_X_pow]

theorem Leading.more (h : Leading p k a b) (z : ℂ) :
    Leading ((X+C z)*p) (k+1) (a+z) (b+z*a) := by
  have hp : (X+C z).natDegree ≤ 1 := (natDegree_X_add_C _).le
  have he : X^2*((X+C z)*p) = X*(X^2*p)+C z*(X^2*p) := by ring
  constructor
  · exact (natDegree_mul_le_of_le hp h.bound).trans_eq (Nat.add_comm _ _)
  · rw [add_mul,coeff_add,coeff_X_mul,coeff_C_mul,h.monic,
      coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt (Nat.lt_succ_self _)),mul_zero,add_zero]
  · rw [he,coeff_add,coeff_X_mul,coeff_C_mul,h.next,coeff_X_pow_mul p 2 k,h.monic,mul_one]
  rw [he,coeff_add,coeff_X_mul,coeff_C_mul,h.second,h.next]

theorem leading_pow (z : ℂ) (k : ℕ) :
    Leading ((X+C z)^k) k (k*z) (k*(k-1:ℂ)/2*z^2) := by
  induction k with
  | zero => simpa using Leading.one
  | succ k ih =>
    rw [pow_succ']
    convert ih.more z using 1 <;> push_cast <;> ring

theorem leading_product (z w : ℂ) (k l : ℕ) :
    Leading ((X+C z)^k*(X+C w)^l) (k+l) (k*z+l*w)
      (k*(k-1:ℂ)/2*z^2 + k*z*(l*w) + l*(l-1:ℂ)/2*w^2) := by
  induction k with
  | zero => simpa using leading_pow w l
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add]
    convert ih.more z using 1 <;> push_cast <;> ring

def kernel (i j : ℕ) : ℂ[X] :=
  (X+C (1/2:ℂ))^(2*i+1) * (X+C (-1:ℂ))^(2*j) +
  (X+C (-1/2:ℂ))^(2*i+1) * (X+C (1:ℂ))^(2*j)

def weight (i j : ℕ) : ℂ :=
  (2*(i:ℂ)+1)*(2*i)/4 + 4*j*(j-i-1)

theorem kernel_bound (i j : ℕ) :
    (kernel i j).natDegree ≤ 2*i+1+2*j ∧
    (kernel i j).coeff (2*i+1+2*j) = 2 ∧
    (X^2*kernel i j).coeff (2*i+1+2*j) = weight i j := by
  have h := leading_product (1/2) (-1) (2*i+1) (2*j)
  have g := leading_product (-1/2) 1 (2*i+1) (2*j)
  refine ⟨natDegree_add_le_of_degree_le h.bound g.bound,?_,?_⟩
  · rw [kernel,coeff_add,h.monic,g.monic,one_add_one_eq_two]
  rw [kernel,mul_add,coeff_add,h.second,g.second,weight]
  push_cast
  ring

def β (n j : ℕ) (c : ℂ[X]) : ℂ := weight (2*n) j + 2*c.coeff (2*n-1)

theorem weight_sub (n i j : ℕ) :
    weight (2*n) i - weight (2*n) j = 4*((i:ℂ)-j)*(i+j-2*n-1) := by
  unfold weight
  push_cast
  ring

theorem weight_ne (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    weight (2*n) i - weight (2*n) j ≠ 0 := by
  rw [weight_sub]
  apply mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast hne)))
  intro he
  have hz : (i:ℂ)+j = 2*n+1 := by linear_combination he
  exact (show i+j ≠ 2*n+1 by omega) (by exact_mod_cast hz)

def term (n j : ℕ) (c : ℂ[X]) := ∑ i ∈ range (2*n+1), C (c.coeff i) * kernel i j

theorem term_bound (n j : ℕ) (c : ℂ[X]) :
    (term n j c).natDegree ≤ 4*n+1+2*j := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [mem_range] at hi
  exact ((natDegree_C_mul_le _ _).trans (kernel_bound i j).1).trans (by omega)

theorem term_top (hc : c.IsMonicOfDegree (2*n)) (j : ℕ) :
    (term n j c).coeff (4*n+1+2*j) = 2 := by
  rw [term,finsetSum_coeff,sum_eq_single_of_mem (2*n) (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,show c.coeff (2*n) = 1 by rw [←hc.1,coeff_natDegree,hc.2.leadingCoeff],
      one_mul,show 4*n+1+2*j = 2*(2*n)+1+2*j by omega,(kernel_bound _ _).2.1]
  intro i hi hne
  rw [mem_range] at hi
  exact coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans
    (kernel_bound i j).1).trans_lt (by omega))

theorem term_second (hn : 0 < n) (hc : c.IsMonicOfDegree (2*n)) (j : ℕ) :
    (term n j c).coeff (4*n-1+2*j) = β n j c := by
  have h1 : (kernel (2*n) j).coeff (4*n-1+2*j) = weight (2*n) j := by
    rw [←coeff_X_pow_mul _ 2,show 4*n-1+2*j+2 = 2*(2*n)+1+2*j by omega,
      (kernel_bound _ _).2.2]
  rw [term,finsetSum_coeff,sum_range_succ,coeff_C_mul,h1,
    show c.coeff (2*n) = 1 by rw [←hc.1,coeff_natDegree,hc.2.leadingCoeff],one_mul,
    sum_eq_single_of_mem (2*n-1) (mem_range.mpr (by omega))]
  · rw [coeff_C_mul,show 4*n-1+2*j = 2*(2*n-1)+1+2*j by omega,
      (kernel_bound _ _).2.1,β]
    ring
  intro i hi hne
  rw [mem_range] at hi
  exact coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans
    (kernel_bound i j).1).trans_lt (by omega))

end XXZ.Step61.Site.XXX

end
