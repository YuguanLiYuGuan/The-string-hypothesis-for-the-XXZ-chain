import XXZ.Paper93BCentreLimit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lemma 8.4 in the original hypotheses

The Cauchy input can be recovered directly from Mathlib's first
barycentric interpolation formula, without importing a further library.
-/

noncomputable section
open Finset Matrix Lagrange Polynomial
namespace XXZ.Paper93B.Centre

/-- The first barycentric formula turns a kernel vector into an interpolating
    polynomial of degree less than the number of its distinct zeros. -/
theorem cauchy_nonzero : CauchyNonzero := by
  intro n z x hd hz hx he
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let w := nodalWeight univ x
  let b := fun a => v a / w a
  have hw (a) : w a ≠ 0 := nodalWeight_ne_zero hx.injOn (mem_univ a)
  have hp : interpolate univ x b = 0 := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hz.injOn
      (degree_interpolate_lt b hx.injOn) (by simp) ?_
    intro i _
    rw [eval_interpolate_not_at_node b (fun a _ => sub_ne_zero.mp (hd i a)), eval_zero]
    have h : (∑ a, w a * (z i - x a)⁻¹ * b a) = (C z x *ᵥ v) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine sum_congr rfl fun a _ => ?_
      change w a * (z i - x a)⁻¹ * (v a / w a) = (z i - x a)⁻¹ * v a
      rw [← mul_div_assoc, div_eq_iff (hw a)]
      ring
    rw [show nodalWeight univ x = w from rfl, h, hker, Pi.zero_apply, mul_zero]
  apply hv
  funext a
  have ha := eval_interpolate_at_node b hx.injOn (mem_univ a)
  rw [hp, eval_zero] at ha
  exact (div_eq_zero_iff.mp ha.symm).resolve_right (hw a)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {P S : ℂ[X]}

private theorem degree_S (hs : S.degree < k) : S.natDegree ≤ k := by
  by_cases h : S = 0
  · simp [h]
  exact ((natDegree_lt_iff_degree_lt h).mpr hs).le

/-- The complementary identity and both sums in §8.4, for complex nodes. -/
theorem complement_and_sums {z : ι → ℂ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k) (hz : Function.Injective z)
    (hz0 : ∀ i, z i ≠ 0) (hp : P.IsMonicOfDegree k) (hs : S.degree < k)
    (hf : centre P S = nodal univ z) :
    let u := nodeValues z P S
    (∀ I : Finset ι, I.card = k → B z u Iᶜ = P.eval 0 * B z u I / L z I) ∧
    (∑ I ∈ subsets ι k, B z u I) = k.factorial ∧
    (∑ I ∈ subsets ι k, B z u I / L z I) = k.factorial / P.eval 0 := by
  have h := complement cauchy_nonzero hn hk hz hz0 hp (degree_S hs) hf
  have hsum := sum_B_factorial hn hk hz hz0 hp (degree_S hs) hf
  exact ⟨h, hsum, sum_div_L hn (constant_ne_zero hz0 hf) h hsum⟩

/-- Lemma 8.4 including the exceptional preimages. -/
theorem lim_squares {l : ι → ℝ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : P.IsMonicOfDegree k) (hs : S.degree < k)
    (hf : centre P S = nodal univ (fun i => (l i : ℂ))) :
    let z : ι → ℂ := fun i => l i
    let u := nodeValues z P S
    let J := (LinearMap.toMatrix' (fderiv ℂ (G z) u).toLinearMap).det
    ‖J‖ = ‖P.eval 0‖ * (∑ I ∈ subsets ι k, ‖B z u I‖ ^ 2 / ‖L z I‖) ∧
    Real.sqrt ‖(nodal univ z).eval 0‖ * (k.factorial : ℝ) ^ 2 / (∑ I ∈ subsets ι k, ‖L z I‖) ≤ ‖J‖ :=
  (squares cauchy_nonzero hn hk hl hz hp (degree_S hs) hf).2

end XXZ.Paper93B.Centre
end
