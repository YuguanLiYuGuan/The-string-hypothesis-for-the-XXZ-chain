import XXZ.PhaseFourSiteRelation
import Mathlib.LinearAlgebra.Lagrange

/-! Coefficient extraction and descending T comparison of (1).
Scalar multipliers may be arbitrary meromorphic functions of η. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Related
open Step33 Step37 FcWronskian Fixed.Comparison

variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}
  {f : Line n → ℂ} {a : ℂ → ℂ}

theorem coeff {P : Line n → ℂ[X]} {R : ℂ → ℂ[X]} {N : ℕ}
    (hp : ∀ p, (P p).natDegree ≤ N) (hr : ∀ z, (R z).natDegree ≤ N)
    (he : ∀ x : ℂ, Related α v (fun p => (P p).eval x) (fun z => (R z).eval x)) (i : ℕ) :
    Related α v (fun p => (P p).coeff i) (fun z => (R z).coeff i) := by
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
  simp only [fun p => h (P p) (hp p),fun z => h (R z) (hr z)]
  exact sum _ (fun i _ => (he (y i)).mul (const _))

theorem eval_input {N : ℕ} {b : Line n → Fin N → ℂ} {c : ℂ → Fin N → ℂ}
    (h : ∀ j, Related α v (fun p => b p j) (fun z => c z j))
    (ha : Related α v f a) (u : ℂ) :
    Related α v (fun p => (input N u (b p)).eval (f p))
      (fun z => (input N u (c z)).eval (a z)) := by
  induction N with
  | zero => simp only [input,eval_C]; exact const _
  | succ N ih =>
    simp only [input,eval_add,eval_mul,eval_C,eval_X]
    exact (ha.mul (ih (b:=fun p j => b p j.succ) (c:=fun z j => c z j.succ)
      (fun j => h j.succ))).add (h 0)

theorem eval_reduce {N : ℕ} {b : Line n → Fin N → ℂ} {c : ℂ → Fin N → ℂ}
    (h : ∀ j, Related α v (fun p => b p j) (fun z => c z j)) (u x : ℂ) :
    Related α v (fun p => (reduce (cosh p.η) N u (b p)).1.eval x)
      (fun z => (reduce (cosh z) N u (c z)).1.eval x) ∧
    Related α v (fun p => (reduce (cosh p.η) N u (b p)).2.eval x)
      (fun z => (reduce (cosh z) N u (c z)).2.eval x) := by
  induction N with
  | zero => simp only [reduce,eval_zero,eval_C]; exact ⟨const _,const _⟩
  | succ N ih =>
    obtain ⟨hh,hb⟩ := ih (b:=fun p j => b p j.succ) (c:=fun z j => c z j.succ)
      (fun j => h j.succ)
    have hs := scalar v α (a:=fun z => (argSum (cosh z)).eval x) (fun z => by
      apply AnalyticAt.meromorphicAt; simp only [argSum,eval_add,eval_mul,eval_C,eval_X]; fun_prop)
    have hp := scalar v α (a:=fun z => (argProd (cosh z)).eval x) (fun z => by
      apply AnalyticAt.meromorphicAt; simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,
        div_eq_mul_inv]; fun_prop)
    simp only [reduce,eval_add,eval_mul,eval_sub,eval_C]
    exact ⟨(hs.mul hh).add hb,(h 0).sub (hp.mul hh)⟩

theorem eval_site {b : Line n → Index n → ℂ} {c : ℂ → Index n → ℂ}
    (h : ∀ j, Related α v (fun p => b p j) (fun z => c z j)) (x : ℂ) :
    Related α v (fun p => (site n (cosh p.η) (b p)).eval x)
      (fun z => (site n (cosh z) (c z)).eval x) := by
  obtain ⟨h1,h2⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inl) (c:=fun z => c z ∘ Sum.inl)
    (fun j => h (.inl j)) 1 x
  obtain ⟨h3,h4⟩ := eval_reduce (b:=fun p => b p ∘ Sum.inr) (c:=fun z => c z ∘ Sum.inr)
    (fun j => h (.inr j)) 0 x
  have hs := scalar v α (a:=fun z => (argSum (cosh z)).eval x) (fun z => by
    apply AnalyticAt.meromorphicAt; simp only [argSum,eval_add,eval_mul,eval_C,eval_X]; fun_prop)
  have hp := scalar v α (a:=fun z => (argProd (cosh z)).eval x) (fun z => by
    apply AnalyticAt.meromorphicAt; simp only [argProd,eval_pow,eval_sub,eval_C,eval_X,
      div_eq_mul_inv]; fun_prop)
  simp only [site,product,divided,eval_add,eval_mul,eval_sub,sq]
  exact (((hp.mul (h1.mul h1)).add ((hs.mul h1).mul h2)).add (h2.mul h2)).add
    ((const _).mul ((h3.mul h2).sub (h4.mul h1)))

theorem site_coeff {b : Line n → Index n → ℂ} {c : ℂ → Index n → ℂ}
    (h : ∀ j, Related α v (fun p => b p j) (fun z => c z j)) (i : ℕ) :
    Related α v (fun p => (site n (cosh p.η) (b p)).coeff i)
      (fun z => (site n (cosh z) (c z)).coeff i) :=
  coeff (N:=n+n) (fun p => (site_leading n (cosh p.η) (b p)).2.le)
    (fun z => (site_leading n (cosh z) (c z)).2.le) (eval_site h) i

end XXZ.Step61.Site.Related

