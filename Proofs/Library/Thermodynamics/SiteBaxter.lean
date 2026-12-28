import XXZ.PhaseFourSiteRelation
import Mathlib.LinearAlgebra.Lagrange

/-! Step 61 §4, recovery of Q. The reciprocal polynomial already has
a matrix formula over ℤ[q], up to the explicit common denominators.
The interpolation nodes in the original variable can be fixed once. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian Fixed.Comparison

variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}

structure Eigenline (n : ℕ) (α : ℂ) (v : ℂ → Word n → ℂ) : Prop where
  regular : ∀ j, AnalyticAt ℂ (fun z => v z j) α
  ne : v α ≠ 0
  action : ∀ᶠ z in 𝓝 α, ∀ M ∈ fcAlgebra n (2*cosh z), ∃ a : ℂ, M *ᵥ v z = a • v z

theorem Eigenline.nonzero (h : Eigenline n α v) : ∀ᶠ z in 𝓝 α, v z ≠ 0 :=
  (continuousAt_pi.mpr fun j => (h.regular j).continuousAt).eventually_ne h.ne

theorem Eigenline.read (h : Eigenline n α v) {M : ℂ → Sq n ℂ} (hm : Entries M)
    (hM : ∀ z, M z ∈ fcAlgebra n (2*cosh z))
    {f : Line n → ℂ} (he : ∀ p : Line n, M p.η *ᵥ p.v = f p • p.v) :
    ∃ a, Related α v f a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.ne
  change v α j ≠ 0 at hj
  let a := fun z => (M z *ᵥ v z) j / v z j
  refine ⟨a,?_,M,hm,he,?_⟩
  · apply MeromorphicAt.div _ (h.regular j).meromorphicAt
    simp only [Matrix.mulVec,dotProduct]
    exact MeromorphicAt.fun_sum fun k _ =>
      (hm j k α).mul (h.regular k).meromorphicAt
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [h.action,(h.regular j).continuousAt.eventually_ne hj] with z hz hn
  obtain ⟨b,hb⟩ := hz _ (hM z)
  simp only [a,hb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

theorem numeric_meromorphic (P : ℤ[X]) :
    Meromorphic (fun z : ℂ => numericC (exp (-z)) P) := by
  intro z
  change MeromorphicAt (fun t : ℂ => P.eval₂ (Int.castRingHom ℂ) (exp (-t))) z
  simp_rw [← eval_map,←coe_aeval_eq_eval]
  exact ((show AnalyticAt ℂ (fun t : ℂ => exp (-t)) z by fun_prop).aeval_polynomial _).meromorphicAt

theorem baxter_entries (n : ℕ) (y : ℂ) :
    Entries (fun z => Fixed.Comparison.A n (exp (-z)) y) := by
  intro i j z
  simp only [Fixed.Comparison.A,normalizedBaxter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine MeromorphicAt.fun_sum (fun k _ => (MeromorphicAt.const _ _).mul ?_)
  exact ((numeric_meromorphic _ z).inv).mul (numeric_meromorphic (cleared n k i j) z)

theorem cleared_complex_mem (n k : ℕ) {q : ℂ} (hq : q ≠ 0) :
    specializeC q (cleared n k) ∈ fcAlgebra n (q+q⁻¹) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [cleared,map_one];exact one_mem _
    | succ j =>
      rw [cleared,map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [specializeC_smul,map_mul,normalizedTerm_map _ _ _ hq]
      refine Subalgebra.smul_mem _ (mul_mem (Subalgebra.smul_mem _ ?_ _) (ih i i.isLt)) _
      rw [normalizedTerm,normalizedCharge_eq _ _ hq]
      refine sub_mem (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ ?_ _) _)
        (Subalgebra.smul_mem _ (one_mem _) _)
      apply Subalgebra.sum_mem
      intro r _
      apply Subalgebra.smul_mem
      exact Algebra.subset_adjoin ⟨r,rfl⟩

theorem baxter_mem (n : ℕ) (z y : ℂ) :
    Fixed.Comparison.A n (exp (-z)) y ∈ fcAlgebra n (2*cosh z) := by
  rw [show 2*cosh z = exp (-z) + (exp (-z))⁻¹ by
    rw [two_cosh,←exp_neg,neg_neg,add_comm]]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (cleared_complex_mem n k (exp_ne_zero _)) _) _

theorem Eigenline.q_eval (h : Eigenline n α v) (x : ℂ) :
    ∃ a, Related α v (fun p => (Q n p.w).eval x) a := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((1+2*x)^2-1) (by decide : 0<2)
  let y := 1+2*x+w
  have hy : (y-1)^2 = x*(4*y) := by unfold y; linear_combination hw
  have hn : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  have hx : (y-1)^2/(4*y) = x := (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr hy
  obtain ⟨a,ha⟩ := h.read (baxter_entries n y) (fun z => baxter_mem n z y)
    (f:=fun p => p.baxter y) (fun p => p.eigen_A y)
  have hh := (Related.const ((4*y)^n)⁻¹).mul ha
  simp only [Line.baxter,A_eval n _ hn,hx,inv_mul_cancel_left₀
    (pow_ne_zero n (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hn))] at hh
  exact ⟨_,hh⟩

theorem Eigenline.q_coeff (h : Eigenline n α v) (i : Fin n) :
    ∃ a, Related α v (fun p => p.w (.inl i)) a := by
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
  exact ⟨fun z => ∑ j, a j z * (Lagrange.basis univ y j).coeff i.val,
    Related.sum _ (fun j _ => (ha j).mul (Related.const _))⟩

end XXZ.Step61.Site


