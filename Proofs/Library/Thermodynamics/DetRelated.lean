import XXZ.PhaseFourDetCentered
import XXZ.PhaseFourSiteMatrix

/-! Continue the Sylvester determinant and the coefficient Jacobian on
each recovered line. Finite products and coefficient extraction are
taken before passing to the punctured neighbourhood. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ} {w : ℂ → Index n → ℂ}

theorem related_prod {ι : Type} (s : Finset ι)
    {F : ι → Line n → ℂ} {A : ι → ℂ → ℂ}
    (h : ∀ j ∈ s, Related α v (F j) (A j)) :
    Related α v (fun p => ∏ j ∈ s, F j p) (fun z => ∏ j ∈ s, A j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Related.const (v:=v) (α:=α) 1)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem related_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Line n → Matrix ι ι ℂ} {N : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, Related α v (fun p => M p i j) (fun z => N z i j)) :
    Related α v (fun p => (M p).det) (fun z => (N z).det) := by
  simp only [Matrix.det_apply']
  exact Related.sum _ (fun σ _ =>
    (Related.const _).mul (related_prod _ (fun i _ => h (σ i) i)))

theorem related_B (h : Coordinates α v w) :
    Related α v (fun p => (B p.w).det) (fun z => (B (w z)).det) := by
  apply related_det (M:=fun p => B p.w) (N:=fun z => B (w z))
  have hQ (i : ℕ) : Related α v (fun p => (Q n p.w).coeff i)
      (fun z => (Q n (w z)).coeff i) := by
    apply Related.coeff (N:=n) (fun p => (Q_leading _ _).2.le) (fun z => (Q_leading _ _).2.le)
    intro t
    exact Related.eval_input (b:=fun p => p.w ∘ Sum.inl) (c:=fun z => w z ∘ Sum.inl)
      (fun j => h (.inl j)) (Related.const t) 1
  have hT (i : ℕ) : Related α v (fun p => (T n p.w).coeff i)
      (fun z => (T n (w z)).coeff i) := by
    apply Related.coeff (N:=n) (fun p => natDegree_le_of_degree_le (T_degree_lt _ _).le)
      (fun z => natDegree_le_of_degree_le (T_degree_lt _ _).le)
    intro t
    exact Related.eval_input (b:=fun p => p.w ∘ Sum.inr) (c:=fun z => w z ∘ Sum.inr)
      (fun j => h (.inr j)) (Related.const t) 0
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    by_cases hc : i.val ∈ Set.Icc j.val (j.val+n)
    · simp only [ite_eq_left hc]
      simpa only [zero_sub] using ((Related.const 0).sub (hT (i.val-j.val)))
    simp only [ite_eq_right hc]; exact Related.const _
  | right j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_right]
    by_cases hc : i.val ∈ Set.Icc j.val (j.val+n)
    · simp only [ite_eq_left hc]; exact hQ _
    simp only [ite_eq_right hc]; exact Related.const _

theorem related_J (h : Coordinates α v w) :
    Related α v (fun p => (J (cosh p.η) p.w).det) (fun z => (J (cosh z) (w z)).det) := by
  apply related_det (M:=fun p => J (cosh p.η) p.w) (N:=fun z => J (cosh z) (w z))
  intro i j
  simp only [centered_J]
  have hp := Related.site_coeff (b:=fun p => p.w + direction j) (c:=fun z => w z + direction j)
    (fun k => (h k).add (Related.const _)) i.val
  have hm := Related.site_coeff (b:=fun p => p.w - direction j) (c:=fun z => w z - direction j)
    (fun k => (h k).sub (Related.const _)) i.val
  exact (hp.sub hm).mul (Related.const _)

end XXZ.Step65.Det
