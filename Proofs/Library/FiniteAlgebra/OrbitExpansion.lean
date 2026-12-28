import XXZ.PhaseThreeOrbitZ
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Finite interpolation in the fibres of Z.  The expansion is an identity
in the original polynomial ring. In particular no choice of a root of
Z(X)-z is needed in forming its coefficients. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step60.Fusion
variable {m : ℕ}

theorem expand_monic {Z : ℂ[X]} (hZ : Z.Monic) (hd : Z.natDegree = m) (hm : 0 < m)
    (p : ℂ[X]) : ∃ a : ℕ → ℂ[X], p = ∑ i ∈ range m, (a i).comp Z * X^i := by
  suffices ∀ k : ℕ, ∀ f : ℂ[X], f.natDegree ≤ k →
      ∃ a : ℕ → ℂ[X], f = ∑ i ∈ range m, (a i).comp Z * X^i from this _ p le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f hf
    by_cases hl : f.natDegree < m
    · refine ⟨fun i => C (f.coeff i),?_⟩
      simpa only [C_comp] using f.as_sum_range_C_mul_X_pow' hl
    have hn : Z ≠ 1 := by intro h;rw [h,natDegree_one] at hd;omega
    have hr := natDegree_modByMonic_lt f hZ hn
    rw [hd] at hr
    obtain ⟨a,ha⟩ := ih (f /ₘ Z).natDegree (by rw [natDegree_divByMonic f hZ,hd]; omega)
      (f /ₘ Z) le_rfl
    refine ⟨fun i => C ((f %ₘ Z).coeff i) + X * a i,?_⟩
    simp only [add_comp,C_comp,mul_comp,X_comp,add_mul,sum_add_distrib,
      mul_assoc,← Finset.mul_sum,← ha,← (f %ₘ Z).as_sum_range_C_mul_X_pow' hr]
    exact (modByMonic_add_div _ _).symm

theorem eval_separate (hm : 0 < m) {z : Fin m → ℂ} (hz : Function.Injective z)
    (c : ℕ → ℂ) (h : ∀ j, (∑ i ∈ range m, c i * z j ^ i) = 0)
    (k : ℕ) (hk : k < m) : c k = 0 := by
  let F : ℂ[X] := ∑ i ∈ range m, C (c i) * X^i
  have hF : F = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hz
    · intro j;simpa only [F,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h j
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (b := m-1) (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
      intro i hi
      rw [mem_range] at hi
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have he : F.coeff k = c k := by
    unfold F
    rw [finsetSum_coeff,
      sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    intro i _ hne
    simp [hne.symm]
  rw [← he,hF,coeff_zero]

end XXZ.Step60.Fusion

