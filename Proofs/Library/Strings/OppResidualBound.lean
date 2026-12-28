import StringsIX.OppResidue
import StringsIX.CoreNorm
import AnnalsGibbs.TerminalNorm
import AnnalsGibbs.NormScalarPass

/-! Transfer both Gibbs seminorm estimates from the scalar quotient to the
full-space residual, without inverting a quantum integer at the last node. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}


theorem rem_free (hp : Interior M η) (u : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Product.State) (σ : Equiv.Perm (Fin n)) (b : ℝ),
      0 ≤ b →
      (∀ i j, let A := ScalarQuotient.entry M η u σ i j
              freeNorm S A + freeNorm S Aᴴ ≤ b) →
      ∀ i j, freeNorm S (Opp.rem hp u σ i j) + freeNorm S (Opp.rem hp u σ i j)ᴴ ≤ C*b := by
  let f := fun t : DoubleIndex M M × DoubleIndex M M × Coord M × Coord M =>
    ‖coeff hp t.1 t.2.1 t.2.2.1 t.2.2.2‖
  obtain ⟨H,hH⟩ := (Set.finite_range f).bddAbove
  refine ⟨2 * (Fintype.card (Coord M × Coord M) * |H|) + 1,by positivity,?_⟩
  intro n S σ b hb h i j
  let T (x : Coord M × Coord M) := ScalarQuotient.entry M η u σ x.1 x.2
  let z (x : Coord M × Coord M) := coeff hp i j x.1 x.2
  have hZ (x : Coord M × Coord M) : ‖z x‖ ≤ |H| :=
    (hH (Set.mem_range_self (f:=f) (i,j,x))).trans (le_abs_self _)
  have e : Opp.rem hp u σ i j = ∑ x, z x • T x := by
    rw [Fintype.sum_prod_type,rem_eq]
  rw [e]
  refine (Terminal.freeNorm_terms (S:=S) T z hb (abs_nonneg H) hZ
    (fun x => h x.1 x.2)).trans ?_
  rw [add_mul,one_mul]
  simp only [mul_assoc]
  exact le_add_of_nonneg_right hb

theorem scalar_bounds (hp : Interior M η) {K : ℝ} (hK : 0 < K)
    (h : ∀ n (σ : Equiv.Perm (Fin n)) i j, ‖pass0 M η u σ i j‖ ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ n (σ : Equiv.Perm (Fin n)) i j,
      ‖unitLine M η i‖ ≤ B ∧ ‖leftScalar hp u σ j‖ ≤ B ∧
      ‖Opp.rem hp u σ i j‖ ≤ B := by
  let a := fun i => ‖unitLine M η i‖
  let f := fun i => ‖dualLine hp (Pi.single i 1)‖
  let t := ∑ i, f i * K
  let s := ∑ i, a i
  have hs : 0 ≤ s := sum_nonneg fun _ _ => norm_nonneg _
  have ht : 0 ≤ t := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hK.le
  refine ⟨s+t+(K+s*t),by positivity,?_⟩
  intro n σ i j
  have h₁ : ‖unitLine M η i‖ ≤ s :=
    single_le_sum (f:=a) (fun _ _ => norm_nonneg _) (mem_univ i)
  have h₂ : ‖leftScalar hp u σ j‖ ≤ t := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h _ _ _ _) (norm_nonneg _))
  refine ⟨h₁.trans ?_,h₂.trans ?_,?_⟩
  · exact (le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_add_of_nonneg_left hs).trans (le_add_of_nonneg_right (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add (h _ _ _ _) ((norm_smul_le _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) hs))).trans (le_add_of_nonneg_left (add_nonneg hs ht)))

#print axioms rem_free
#print axioms scalar_bounds
end XXZ.StringsIX.Resonance.Opp
end
