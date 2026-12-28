import XXZ.PhaseFourDetCenter

/-! Coefficients at the central fibre. The formulas of
PhaseFourSiteCoefficients and PhaseFourDetRelated are applied to
actual eigenvectors at α, including in a non-reduced fibre. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology
namespace XXZ.Step65.Det.EvalAt
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison

variable {n : ℕ} {α : ℂ} {v : Word n → ℂ} {f : Line n → ℂ} {a : ℂ}
    {w : Index n → ℂ}

theorem coeff {P : Line n → ℂ[X]} {R : ℂ[X]} {N : ℕ}
    (hp : ∀ p, (P p).natDegree ≤ N) (hr : R.natDegree ≤ N)
    (he : ∀ x : ℂ, EvalAt α v (fun p => (P p).eval x) (R.eval x)) (i : ℕ) :
    EvalAt α v (fun p => (P p).coeff i) (R.coeff i) := by
  let y (j : Fin (N+1)) := (j.val:ℂ)
  have hy : Function.Injective y := fun j k e =>
    Fin.ext (by exact_mod_cast (show (j.val:ℂ) = k.val from e))
  have h (B : ℂ[X]) (hb : B.natDegree ≤ N) :
      B.coeff i = ∑ j, B.eval (y j) * (Lagrange.basis univ y j).coeff i := by
    have e : B = Lagrange.interpolate univ y (fun j => B.eval (y j)) := by
      apply Lagrange.eq_interpolate hy.injOn
      refine degree_le_natDegree.trans_lt ?_
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hb
    conv_lhs => rw [e]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  simp only [fun p => h (P p) (hp p),h R hr]
  exact sum _ (fun i _ => (he (y i)).mul (const _))

theorem eval_input {N : ℕ} {b : Line n → Fin N → ℂ} {c : Fin N → ℂ}
    (h : ∀ j, EvalAt α v (fun p => b p j) (c j))
    (ha : EvalAt α v f a) (u : ℂ) :
    EvalAt α v (fun p => (input N u (b p)).eval (f p))
      ((input N u c).eval a) := by
  induction N with
  | zero => simp only [input,eval_C]; exact const _
  | succ N ih =>
    simp only [input,eval_add,eval_mul,eval_C,eval_X]
    exact (ha.mul (ih (b:=fun p j => b p j.succ) (c:=fun j => c j.succ)
      (fun j => h j.succ))).add (h 0)

theorem eval_reduce {N : ℕ} {b : Line n → Fin N → ℂ} {c : Fin N → ℂ}
    (h : ∀ j, EvalAt α v (fun p => b p j) (c j)) (u x : ℂ) :
    EvalAt α v (fun p => (reduce (cosh p.η) N u (b p)).1.eval x)
      ((reduce (cosh α) N u c).1.eval x) ∧
    EvalAt α v (fun p => (reduce (cosh p.η) N u (b p)).2.eval x)
      ((reduce (cosh α) N u c).2.eval x) := by
  induction N with
  | zero => simp only [reduce,eval_zero,eval_C]; exact ⟨const _,const _⟩
  | succ N ih =>
    obtain ⟨hh,hb⟩ := ih (b:=fun p j => b p j.succ) (c:=fun j => c j.succ)
      (fun j => h j.succ)
    have hs := scalar v (α:=α) (a:=fun z => (argSum (cosh z)).eval x) (fun z => by
      apply AnalyticAt.meromorphicAt; simp only [argSum,eval_add,eval_mul,eval_C,eval_X]; fun_prop)
      (by simp only [argSum,eval_add,eval_mul,eval_C,eval_X];fun_prop)
    have hp := scalar v (α:=α) (a:=fun z => (argProd (cosh z)).eval x) (fun z => by
      apply AnalyticAt.meromorphicAt; simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,
        div_eq_mul_inv]; fun_prop)
      (by simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,div_eq_mul_inv];fun_prop)
    simp only [reduce,eval_add,eval_mul,eval_sub,eval_C]
    exact ⟨(hs.mul hh).add hb,(h 0).sub (hp.mul hh)⟩

theorem eval_site {b : Line n → Index n → ℂ} {c : Index n → ℂ}
    (h : ∀ j, EvalAt α v (fun p => b p j) (c j)) (x : ℂ) :
    EvalAt α v (fun p => (site n (cosh p.η) (b p)).eval x)
      ((site n (cosh α) c).eval x) := by
  obtain ⟨h1,h2⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inl) (c:=c ∘ Sum.inl)
    (fun j => h (.inl j)) 1 x
  obtain ⟨h3,h4⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inr) (c:=c ∘ Sum.inr)
    (fun j => h (.inr j)) 0 x
  have hs := scalar v (α:=α) (a:=fun z => (argSum (cosh z)).eval x) (fun z => by
    apply AnalyticAt.meromorphicAt; simp only [argSum,eval_add,eval_mul,eval_C,eval_X]; fun_prop)
      (by simp only [argSum,eval_add,eval_mul,eval_C,eval_X];fun_prop)
  have hp := scalar v (α:=α) (a:=fun z => (argProd (cosh z)).eval x) (fun z => by
    apply AnalyticAt.meromorphicAt; simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,
      div_eq_mul_inv]; fun_prop)
      (by simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,div_eq_mul_inv];fun_prop)
  simp only [site,product,divided,eval_add,eval_mul,eval_sub,sq]
  exact (((hp.mul (h1.mul h1)).add ((hs.mul h1).mul h2)).add (h2.mul h2)).add
    ((const _).mul ((h3.mul h2).sub (h4.mul h1)))

theorem site_coeff {b : Line n → Index n → ℂ} {c : Index n → ℂ}
    (h : ∀ j, EvalAt α v (fun p => b p j) (c j)) (i : ℕ) :
    EvalAt α v (fun p => (site n (cosh p.η) (b p)).coeff i)
      ((site n (cosh α) c).coeff i) :=
  coeff (N:=n+n) (fun p => (site_leading n (cosh p.η) (b p)).2.le)
    (site_leading n (cosh α) c).2.le (eval_site h) i

theorem eval_B (h : ∀ j, EvalAt α v (fun p => p.w j) (w j)) :
    EvalAt α v (fun p => (B p.w).det) (B w).det := by
  apply EvalAt.det (L:=fun p => B p.w) (K:=B w)
  have hQ (i : ℕ) : EvalAt α v (fun p => (Q n p.w).coeff i)
      ((Q n w).coeff i) := by
    apply EvalAt.coeff (N:=n) (fun p => (Q_leading _ _).2.le) (Q_leading _ _).2.le
    intro t
    exact EvalAt.eval_input (b:=fun p => p.w ∘ Sum.inl) (c:=w ∘ Sum.inl)
      (fun j => h (.inl j)) (EvalAt.const t) 1
  have hT (i : ℕ) : EvalAt α v (fun p => (T n p.w).coeff i)
      ((T n w).coeff i) := by
    apply EvalAt.coeff (N:=n) (fun p => natDegree_le_of_degree_le (T_degree_lt _ _).le)
      (natDegree_le_of_degree_le (T_degree_lt _ _).le)
    intro t
    exact EvalAt.eval_input (b:=fun p => p.w ∘ Sum.inr) (c:=w ∘ Sum.inr)
      (fun j => h (.inr j)) (EvalAt.const t) 0
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    by_cases hc : i.val ∈ Set.Icc j.val (j.val+n)
    · simp only [ite_eq_left hc]
      simpa only [zero_sub] using ((EvalAt.const 0).sub (hT (i.val-j.val)))
    simp only [ite_eq_right hc]; exact EvalAt.const _
  | right j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_right]
    by_cases hc : i.val ∈ Set.Icc j.val (j.val+n)
    · simp only [ite_eq_left hc]; exact hQ _
    simp only [ite_eq_right hc]; exact EvalAt.const _

theorem jacobian (h : ∀ j, EvalAt α v (fun p => p.w j) (w j)) :
    EvalAt α v (fun p => (J (cosh p.η) p.w).det) (J (cosh α) w).det := by
  apply EvalAt.det (L:=fun p => J (cosh p.η) p.w) (K:=J (cosh α) w)
  intro i j
  simp only [centered_J]
  have hp := EvalAt.site_coeff (b:=fun p => p.w + direction j) (c:=w + direction j)
    (fun k => (h k).add (EvalAt.const _)) i.val
  have hm := EvalAt.site_coeff (b:=fun p => p.w - direction j) (c:=w - direction j)
    (fun k => (h k).sub (EvalAt.const _)) i.val
  exact (hp.sub hm).mul (EvalAt.const _)

theorem homogeneous (h : ∀ j, EvalAt α v (fun p => p.w j) (w j)) (hv : v ≠ 0) :
    site n (cosh α) w = X^(2*n) := by
  ext i
  have k := site_coeff (b:=fun p => p.w) (c:=w) h i
  simp only [Line.site_eq] at k
  exact k.eq (const _) hv

theorem unit (h : ∀ j, EvalAt α v (fun p => p.w j) (w j))
    (hv : v ≠ 0) (hs : sinh α ≠ 0) : (B w).det ≠ 0 := by
  have he : (cosh α)^2 ≠ 1 :=
    sub_ne_zero.mp (show nu (cosh α) ≠ 0 by rw [Ray.cosh_nu];exact pow_ne_zero _ hs)
  exact (det_B _ _ he (homogeneous h hv)).2

end XXZ.Step65.Det.EvalAt
