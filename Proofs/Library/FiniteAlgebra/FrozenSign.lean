import XXZ.PhaseThreeFrozenShift
import XXZ.PhaseThreeFrozenDescent

/-! Rational limits of the physical fusion sum. Factoring off X uses
only nonzero leading roots. No assertion of reciprocity in an
individual layer is used here. -/
noncomputable section
open Polynomial Finset Filter
namespace XXZ.FusionPhysicalFrozenAllColumns
open FusionPhysicalFrozenGrid FusionPhysicalFrozenShift FusionPhysicalFrozenRowFormula

variable {I : Type*} [Fintype I] {f : I → ℤ} {b : I → ℂ} {n j : ℕ}

def Observed (n : ℕ) (f : I → ℤ) (b : I → ℂ) (j : ℕ) :=
  ∃ (B : ℂ[X]) (r : ℕ), (∀ᶠ z in cofinite, B.eval z = z^r * leading n j f b z) ∧
    B.eval 1 = 0 ∧ (Odd j → B.eval (-1) = 0)

theorem read_poly (nz : ∀ i, b i ≠ 0) (prod : ∏ i, -b i = 1) (jp : 0<j)
    (obs : Observed n f b j) :
    ∃ (H : ℂ[X]) (m : ℕ), H * denominator f b j = X^m * numerator f b j ∧
      H.eval 1 = 0 ∧ (Odd j → H.eval (-1) = 0) := by
  obtain ⟨B,r,ev,hp,hm⟩ := obs
  refine ⟨C ((mid f b j)⁻¹) * X^(height f j) * B, r+2*n, ?_, by simp [hp],
    fun h => by simp [hm h]⟩
  have hm' := (nonzero f b nz j).2.2
  apply Polynomial.eq_of_infinite_eval_eq
  suffices w : ∀ᶠ z in cofinite, (C ((mid f b j)⁻¹) * X^(height f j) * B *
      denominator f b j).eval z = (X^(r+2*n) * numerator f b j).eval z by
    simpa using (mem_cofinite.mp w).infinite_compl
  have hd : denominator f b j ≠ 0 := by
    simp only [denominator, FusionPhysicalFrozenColumnRoots.of_marks]
    exact mul_ne_zero (FusionPhysicalFrozenColumnRoots.monic _).ne_zero
      (FusionPhysicalFrozenColumnRoots.monic _).ne_zero
  have hd' : ∀ᶠ z in cofinite, (denominator f b j).eval z ≠ 0 := by
    apply mem_cofinite.mpr
    apply (denominator f b j).roots.toFinset.finite_toSet.subset
    intro z hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd).mpr (not_not.mp hz))
  filter_upwards [ev, formula (f:=f) nz (2*n) jp, hd', eventually_cofinite_ne (0:ℂ)] with z hz hz' ez no
  have g := leading_eq (f:=f) nz prod j n no
  rw [hz'] at g
  simp only [eval_mul,eval_C,eval_pow,eval_X,hz,pow_add]
  calc
    _ = (mid f b j)⁻¹ * z^r * (z^(height f j) * leading n j f b z) *
      (denominator f b j).eval z := by ring
    _ = _ := by rw [g]; field_simp
end XXZ.FusionPhysicalFrozenAllColumns

