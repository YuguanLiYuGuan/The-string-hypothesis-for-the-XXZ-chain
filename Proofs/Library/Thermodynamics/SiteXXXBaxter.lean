import XXZ.PhaseFourSiteXXXHead

/-! Step 60, isotropic (6). The two largest possible coefficient
indices differ by two. At every comparison the next unknown
coefficient drops out by the leading equation. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Site.XXX

variable {n m k j : ℕ} {c u τ : ℂ[X]}

def RHS (c : ℂ[X]) (b : ℂ) (j : ℕ) :=
  (b+1/2)*c.eval ((b+1/2)^2)*((b-1)^2)^j +
  (b-1/2)*c.eval ((b-1/2)^2)*((b+1)^2)^j

structure Baxter (n : ℕ) (c u τ : ℂ[X]) : Prop where
  bound : τ.natDegree ≤ 4*n
  equation : ∀ b : ℂ, τ.eval b * b * u.eval (b^2) =
    (b+1/2)*c.eval ((b+1/2)^2)*u.eval ((b-1)^2) +
    (b-1/2)*c.eval ((b-1/2)^2)*u.eval ((b+1)^2)

theorem term_eval (hc : c.IsMonicOfDegree (2*n)) (b : ℂ) (j : ℕ) :
    (term n j c).eval b = RHS c b j := by
  have hd : c.natDegree < 2*n+1 := hc.1.trans_lt (Nat.lt_succ_self _)
  simp only [term,eval_finsetSum,kernel,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    RHS,eval_eq_sum_range' hd,mul_sum,sum_mul,←pow_mul,
    show (-1:ℂ)/2 = -(1/2) by ring,←sub_eq_add_neg]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ,pow_succ (b-1/2)]
  ring

def column (n j : ℕ) (c τ : ℂ[X]) := τ * X^(2*j+1) - term n j c

theorem Baxter.sum (h : Baxter n c u τ) (hc : c.IsMonicOfDegree (2*n))
    (hu : u.IsMonicOfDegree m) :
    ∑ j ∈ range (m+1), C (u.coeff j) * column n j c τ = 0 := by
  have hd : u.natDegree < m+1 := hu.1.trans_lt (Nat.lt_succ_self _)
  apply Polynomial.funext
  intro b
  have he := h.equation b
  rw [eval_eq_sum_range' hd,eval_eq_sum_range' hd,eval_eq_sum_range' hd] at he
  simp only [mul_sum] at he
  simp only [eval_finsetSum,column,eval_mul,eval_sub,term_eval hc,eval_C,eval_pow,
    eval_X,eval_zero,RHS]
  rw [←sub_eq_zero,←sum_add_distrib,←sum_sub_distrib] at he
  refine (sum_congr rfl ?_).trans he
  intro j _
  rw [pow_succ,pow_mul]
  ring

theorem column_bound (hτ : τ.natDegree ≤ 4*n) (j : ℕ) (c : ℂ[X]) :
    (column n j c τ).natDegree ≤ 4*n+1+2*j := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_le.trans (Nat.add_le_add hτ (natDegree_X_pow _).le)).trans
    (by omega)) (term_bound _ _ _)

theorem column_top (hc : c.IsMonicOfDegree (2*n)) (j : ℕ) (τ : ℂ[X]) :
    (column n j c τ).coeff (4*n+1+2*j) = τ.coeff (4*n)-2 := by
  rw [column,coeff_sub,term_top hc,show 4*n+1+2*j = 4*n+(2*j+1) by omega,coeff_mul_X_pow]

theorem Baxter.top (h : Baxter n c u τ) (hc : c.IsMonicOfDegree (2*n))
    (hu : u.IsMonicOfDegree m) : τ.coeff (4*n) = 2 := by
  have ht := congrArg (fun p : ℂ[X] => p.coeff (4*n+1+2*m)) (h.sum hc hu)
  rw [finsetSum_coeff,sum_eq_single_of_mem m (mem_range.mpr (by omega)),coeff_C_mul,
    show u.coeff m = 1 by rw [←hu.1,coeff_natDegree,hu.2.leadingCoeff],one_mul,column_top hc,
    coeff_zero,sub_eq_zero] at ht
  · exact ht
  intro i hi hn
  rw [mem_range] at hi
  exact coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le _ _).trans
    (column_bound h.bound i c)).trans_lt (by omega))

theorem column_second (hn : 0 < n) (hc : c.IsMonicOfDegree (2*n)) (j : ℕ) (τ : ℂ[X]) :
    (column n j c τ).coeff (4*n-1+2*j) = τ.coeff (4*n-2)-β n j c := by
  rw [column,coeff_sub,term_second hn hc,show 4*n-1+2*j = 4*n-2+(2*j+1) by omega,coeff_mul_X_pow]

theorem Baxter.step (h : Baxter n c u τ) (hn : 0 < n) (hc : c.IsMonicOfDegree (2*n))
    (hu : u.IsMonicOfDegree m) (hj : j ≤ m) :
    u.coeff j * (τ.coeff (4*n-2) - β n j c) +
      (∑ i ∈ Ioc j m, u.coeff i * (column n i c τ).coeff (4*n-1+2*j)) = 0 := by
  have ht := congrArg (fun p : ℂ[X] => p.coeff (4*n-1+2*j)) (h.sum hc hu)
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at ht
  have hz (i : ℕ) (hi : i < j) : (column n i c τ).coeff (4*n-1+2*j) = 0 := by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with e|e
    · rw [show 4*n-1+2*j = 4*n+1+2*i by omega,column_top hc,h.top hc hu,sub_self]
    exact coeff_eq_zero_of_natDegree_lt ((column_bound h.bound _ _).trans_lt (by omega))
  rw [←column_second hn hc,←sum_insert (f:=fun i => u.coeff i * (column n i c τ).coeff (4*n-1+2*j)) (show j ∉ Ioc j m by simp)]
  refine (sum_subset ?_ ?_).trans ht
  · intro i hi
    simp only [mem_insert,mem_Ioc,mem_range] at *
    omega
  intro i hi hne
  simp only [mem_insert,mem_Ioc,mem_range] at hi hne
  rw [hz i (by omega),mul_zero]

theorem Baxter.second (h : Baxter n c u τ) (hn : 0 < n) (hc : c.IsMonicOfDegree (2*n))
    (hu : u.IsMonicOfDegree m) : τ.coeff (4*n-2) = β n m c := by
  have he := h.step hn hc hu le_rfl
  rw [show u.coeff m = 1 by rw [←hu.1,coeff_natDegree,hu.2.leadingCoeff],
    one_mul,Ioc_self,sum_empty,add_zero,sub_eq_zero] at he
  exact he

theorem Baxter.recover (h : Baxter n c u τ) (hn : 0 < n) (hc : c.IsMonicOfDegree (2*n))
    (hu : u.IsMonicOfDegree m) (hm : m ≤ n) (hj : j < m) :
    u.coeff j = -(∑ i ∈ Ioc j m, u.coeff i * (column n i c τ).coeff (4*n-1+2*j)) /
      (weight (2*n) m - weight (2*n) j) := by
  rw [eq_div_iff (weight_ne hm (hj.le.trans hm) hj.ne'),←add_eq_zero_iff_eq_neg]
  have he := h.step hn hc hu hj.le
  rw [h.second hn hc hu,β,β,add_sub_add_right_eq_sub] at he
  exact he

end XXZ.Step61.Site.XXX

end



