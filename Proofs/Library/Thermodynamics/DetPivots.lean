import XXZ.PhaseFourDetEval

/-! Analytic recovery from the homogeneous transfer coefficients away
from exceptional parameters. The reciprocal formula uses only k ≤ n,
as in PhaseThreeRadiusOperator.value_real. The comparison for T uses
PhaseFourSiteRecovery.t_coeff_real. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Arithmetic.Axis

structure Pivots (n : ℕ) (α : ℂ) : Prop where
  sinh_ne : sinh α ≠ 0
  nonzero : ∀ k : ℕ, 0 < k → k ≤ n → sinh ((k:ℂ)*α) ≠ 0

namespace Pivots
variable {n : ℕ} {α : ℂ}

theorem denominator_ne (h : Pivots n α) {k : ℕ} (hk : k ≤ n) :
    numericC (exp (-α)) (denominator n k) ≠ 0 := by
  rw [denominator,map_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have hh := h.nonzero (j+1) (by omega) ((mem_range.mp hj).trans_le hk)
  rw [numericC_denStep]
  apply mul_ne_zero (pow_ne_zero _ (exp_ne_zero _))
  unfold Step61.Fixed.Comparison.pivot
  apply pow_ne_zero
  rw [←pow_mul,Nat.mul_comm,pow_mul,←exp_nat_mul,mul_neg,←(vacuum_cleared _ 0).1]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) hh

theorem t_pivot (h : Pivots n α) (j : Fin n) :
    AnalyticAt ℂ (fun z => (Step61.Site.pivot j z)⁻¹) α := by
  have he (z : ℂ) : (Step61.Site.pivot j z)⁻¹ =
      (2*sinh z) / (-(2*sinh (((n-j.val:ℕ):ℂ)*z))) := by
    rw [Step61.Site.pivot,inv_div,two_sinh,two_sinh,exp_neg,exp_neg,exp_nat_mul,neg_sub]
  simp_rw [he]
  have hh : sinh (((n-j.val:ℕ):ℂ)*α) ≠ 0 := h.nonzero _ (by omega) (by omega)
  have ha : AnalyticAt ℂ (fun z : ℂ => 2*sinh z) α := by fun_prop
  have hb : AnalyticAt ℂ (fun z : ℂ => -(2*sinh (((n-j.val:ℕ):ℂ)*z))) α := by fun_prop
  exact ha.div hb (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hh))

def reciprocal (n : ℕ) (y z : ℂ) : FcMat n :=
  ∑ j : Fin (2*n+1), y^j.val • normalizedBaxter n (exp (-z)) (min j.val (2*n-j.val))

theorem numeric_analytic (P : ℤ[X]) :
    AnalyticAt ℂ (fun z => numericC (exp (-z)) P) α := by
  change AnalyticAt ℂ (fun z => P.eval₂ (Int.castRingHom ℂ) (exp (-z))) α
  simp_rw [← eval_map,←coe_aeval_eq_eval]
  exact (show AnalyticAt ℂ (fun z : ℂ => exp (-z)) α by fun_prop).aeval_polynomial _

theorem rec_action (h : Pivots n α) (y : ℂ) :
    AtCenter α (fun p : Line n => p.baxter y) (reciprocal n y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j z
    simp only [reciprocal,normalizedBaxter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    refine MeromorphicAt.fun_sum (fun k _ => (MeromorphicAt.const _ _).mul ?_)
    exact ((numeric_meromorphic _ z).inv).mul (numeric_meromorphic (cleared n _ i j) z)
  · intro p
    have e : reciprocal n y p.η = Step61.Fixed.Comparison.A n p.q y := by
      rw [reciprocal,Step61.Fixed.Comparison.A,←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rcases min_choice j.val (2*n-j.val) with e|e
      · rw [e];rfl
      rw [e,(normalized_full n p.pos).2.1 j.val (by omega)];rfl
    rw [e];exact p.eigen_A y
  intro i j
  simp only [reciprocal,normalizedBaxter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_
  have hk : min k.val (2*n-k.val) ≤ n := by omega
  exact ((numeric_analytic _).inv (h.denominator_ne hk)).mul (numeric_analytic (cleared n _ i j))

theorem q_eval (h : Pivots n α) (x : ℂ) :
    ∃ a, EvalAt α 0 (fun p : Line n => (Q n p.w).eval x) a := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((1+2*x)^2-1) (by decide : 0<2)
  let y := 1+2*x+w
  have hy : (y-1)^2 = x*(4*y) := by unfold y; linear_combination hw
  have hn : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  have hx : (y-1)^2/(4*y) = x := (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr hy
  have ha : EvalAt α 0 (fun p : Line n => p.baxter y) 0 :=
    ⟨_,h.rec_action y,by rw [mulVec_zero,smul_zero]⟩
  have hh := (EvalAt.const ((4*y)^n)⁻¹).mul ha
  simp only [Line.baxter,A_eval n _ hn,hx,inv_mul_cancel_left₀
    (pow_ne_zero n (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hn))] at hh
  exact ⟨_,hh⟩

theorem q_coeff (h : Pivots n α) (i : Fin n) :
    ∃ a, EvalAt α 0 (fun p : Line n => p.w (.inl i)) a := by
  let y (j : Fin (n+1)) := (j.val:ℂ)
  have hy : Function.Injective y := fun j k e =>
    Fin.ext (by exact_mod_cast (show (j.val:ℂ) = k.val from e))
  have hs (p : Line n) : p.w (.inl i) = ∑ j, (Q n p.w).eval (y j) *
      (Lagrange.basis univ y j).coeff i.val := by
    have e : Q n p.w = Lagrange.interpolate univ y (fun j => (Q n p.w).eval (y j)) := by
      apply Lagrange.eq_interpolate hy.injOn
      refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,Fintype.card_fin,(Q_leading n p.w).2]
      exact_mod_cast Nat.lt_succ_self n
    have he := congrArg (fun P : ℂ[X] => P.coeff i.val) e
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] at he
    exact (input_low n 1 (p.w ∘ Sum.inl) i).symm.trans he
  choose a ha using fun j => h.q_eval (y j)
  simp only [hs]
  exact ⟨_,EvalAt.sum _ (fun j _ => (ha j).mul (EvalAt.const _))⟩

theorem t_coeff (h : Pivots n α) (j : Fin n) :
    ∃ a, EvalAt α 0 (fun p : Line n => p.w (.inr j)) a := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hu : ∀ k, ∃ a, EvalAt α 0 (fun p : Line n => above j p.w k) a := by
      rintro (k|k)
      · exact h.q_coeff k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk] using ih k hk
      · simp only [above,Sum.elim_inr,ite_eq_right hk]
        exact ⟨_,EvalAt.const _⟩
    choose a ha using hu
    have he := EvalAt.site_coeff (b:=fun p => above j p.w) (c:=a) ha (n+j.val)
    have hb := (EvalAt.scalar 0 (pivot_inv j) (h.t_pivot j)).mul
      ((EvalAt.const (((X:ℂ[X])^(2*n)).coeff (n+j.val))).sub he)
    simp only [t_coeff_real] at hb
    exact ⟨_,hb⟩

theorem coordinates (h : Pivots n α) :
    ∃ A : Index n → ℂ → FcMat n, ∀ j, AtCenter α (fun p => p.w j) (A j) := by
  have he : ∀ j, ∃ a, EvalAt α 0 (fun p : Line n => p.w j) a := by
    rintro (j|j)
    · exact h.q_coeff j
    · exact h.t_coeff j
  choose a ha using he
  choose A hA using fun j => (ha j).imp fun _ hk => hk.1
  exact ⟨A,hA⟩

end Pivots
end XXZ.Step65.Det
