import FnCountWords

/-! Summation over the order n at fixed extension count l gives a
factorial in l. The remaining sum is exponential again. We use
Nat.choose_mul_factorial_mul_factorial, NormedSpace.expSeries_div_hasSum_exp
and summable_prod_of_nonneg from mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 950000
variable {N : ℕ} {a s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

def termBound (d M : ℕ) (x y : ℝ) (l n : ℕ) :=
  (number d M n l : ℝ) * x^n / n.factorial * y

def row (d M : ℕ) (x y : ℝ) (l : ℕ) :=
  (M*x)^l / l.factorial * y * Real.exp ((d+l : ℝ)*x)

def total (d M : ℕ) (x y : ℝ) :=
  y * Real.exp (d*x) * Real.exp (M*x*Real.exp x)

theorem term_add (d M : ℕ) (x y : ℝ) (l k : ℕ) :
    termBound d M x y l (k+l) =
      (M*x)^l / l.factorial * y * (((d+l : ℝ)*x)^k / k.factorial) := by
  have he : (((k+l).choose l : ℕ) : ℝ) * l.factorial * k.factorial = (k+l).factorial := by
    exact_mod_cast (show (k+l).choose l * l.factorial * k.factorial = (k+l).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l k))
  have hl : (l.factorial:ℝ) ≠ 0 := by positivity
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  have hk' : ((k+l).factorial:ℝ) ≠ 0 := by positivity
  simp only [termBound,number,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    pow_add,mul_pow]
  field_simp
  rw [← he]
  ring

theorem sum_order (d M : ℕ) (x y : ℝ) (l : ℕ) :
    HasSum (termBound d M x y l) (row d M x y l) := by
  rw [← hasSum_nat_add_iff' l]
  have hz : ∑ i ∈ range l, termBound d M x y l i = 0 :=
    sum_eq_zero fun i hi => by
      simp [termBound,number,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  simp only [hz,sub_zero,term_add,row,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).mul_left _

theorem sum_extensions (d M : ℕ) (x y : ℝ) :
    HasSum (row d M x y) (total d M x y) := by
  have he (l : ℕ) : row d M x y l =
      y * Real.exp (d*x) * ((M*x*Real.exp x)^l / l.factorial) := by
    rw [row,add_mul,Real.exp_add,Real.exp_nat_mul x l,mul_pow ((M:ℝ)*x)]
    simp only [div_eq_mul_inv]
    ac_rfl
  simp only [funext he,total,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).mul_left _

theorem sum_both (d M : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable (fun p : ℕ × ℕ => termBound d M x y p.1 p.2) := by
  apply (summable_prod_of_nonneg (fun p => by
    change 0 ≤ termBound d M x y p.1 p.2
    unfold termBound
    positivity)).mpr
  refine ⟨fun l => (sum_order d M x y l).summable,?_⟩
  exact (sum_extensions d M x y).summable.congr fun l => (sum_order d M x y l).tsum_eq.symm

#print axioms sum_order
#print axioms sum_extensions
#print axioms sum_both

def coefficient (a : Finset ℤ) (T : ℤ → Physical N) (s : Finset ℤ)
    (V : Physical N) (u : ℝ) (l n : ℕ) :=
  (u^n / n.factorial) • groupSum a T n l s V

def layer (a : Finset ℤ) (T : ℤ → Physical N) (s : Finset ℤ)
    (V : Physical N) (u : ℝ) (l : ℕ) :=
  ∑' n, coefficient a T s V u l n

variable {J : ℝ} {d M : ℕ}

theorem norm_coefficient (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hd : s.card ≤ d) (hm : (outer s).card ≤ M) (u : ℝ) (l n : ℕ) :
    ‖coefficient a T s V u l n‖ ≤ termBound d M (2*J*|u|) ‖V‖ l n := by
  rw [coefficient,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
  have h : (countWords a T n l s V : ℝ) ≤ (number d M n l : ℝ) := by
    exact_mod_cast (count_le hd hm n l)
  refine (mul_le_mul_of_nonneg_left (norm_group hJ ht n l) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ (2*J)^n * ‖V‖)) (by positivity : 0 ≤ |u|^n / (n.factorial : ℝ))).trans ?_
  rw [termBound,mul_pow (2*J)]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ac_rfl

theorem norm_layer (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hd : s.card ≤ d) (hm : (outer s).card ≤ M) (u : ℝ) (l : ℕ) :
    ‖layer a T s V u l‖ ≤ row d M (2*J*|u|) ‖V‖ l :=
  tsum_of_norm_bounded (sum_order d M _ _ l) (norm_coefficient hJ ht hd hm u l)

theorem regroup (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (u : ℝ) :
    HasSum (layer a T s V u) (conjugate (∑ i ∈ a, T i) V u) := by
  have hab : Summable (Function.uncurry (coefficient a T s V u)) :=
    Summable.of_norm_bounded
      (sum_both s.card (outer s).card (show 0 ≤ 2*J*|u| by positivity) (norm_nonneg V))
      (fun p => norm_coefficient hJ ht le_rfl le_rfl u p.1 p.2)
  have hp : Summable (layer a T s V u) := hab.prod
  apply hp.hasSum_iff.mpr
  unfold layer
  rw [← hab.tsum_comm,← (conjugate_series _ _ _).tsum_eq]
  apply tsum_congr
  intro n
  rw [tsum_eq_sum (s:=range (n+1)),nested h hr,Finset.smul_sum]
  · rfl
  · intro l hl
    simp only [mem_range] at hl
    simp only [coefficient,groupSum,words_zero id (show n < l by omega),smul_zero]

theorem norm_conjugate (h : localOn a T s V) (hr : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hd : s.card ≤ d) (hm : (outer s).card ≤ M) (u : ℝ) :
    ‖conjugate (∑ i ∈ a, T i) V u‖ ≤ total d M (2*J*|u|) ‖V‖ :=
  (regroup h hr hJ ht u).norm_le_of_bounded (sum_extensions d M _ _) (norm_layer hJ ht hd hm u)

#print axioms norm_coefficient
#print axioms norm_layer
#print axioms regroup
#print axioms norm_conjugate
end XXZ.AnnalsGibbs.Original.Growth
end
