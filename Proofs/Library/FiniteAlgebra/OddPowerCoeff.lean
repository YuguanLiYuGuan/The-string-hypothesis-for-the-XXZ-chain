import XXZ.PhaseThreeOddPower
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Section 2 of step61_rank.md.  The substitution t=z Catalan(z²)
solves t=z(1+t²), so it undoes the free-point change of parameter.
Its zero constant term makes the coefficient transformation triangular.
The normalizing series can be obtained from any one Slater column. -/
noncomputable section
open Finset Matrix PowerSeries
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

def nodeSeries (p : Pairing n) (w : Word n) : PowerSeries ℝ :=
  ∏ a ∈ singles p w, ((1 + C (node p a) * X) * (1 - C (node p a) * X)⁻¹)

theorem nodeSeries_constant (p : Pairing n) (w : Word n) :
    constantCoeff (nodeSeries p w) = 1 := by
  simp [nodeSeries, constantCoeff_inv]

namespace OddPower

private def cat : PowerSeries ℝ :=
  expand 2 (by decide) (PowerSeries.map (Nat.castRingHom ℝ) catalanSeries)

private def param : PowerSeries ℝ := X * cat

private theorem param_eq : param = (1 + param^2) * X := by
  have hc : cat ^ 2 * X ^ 2 + 1 = cat := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
    have h' := congrArg (expand 2 (by decide)) h
    simpa only [map_add, map_mul, map_one, map_pow, map_X, expand_X, cat] using h'
  unfold param
  calc
    X * cat = X * (cat ^ 2 * X ^ 2 + 1) := congrArg (X * ·) hc.symm
    _ = _ := by ring

private theorem one_factor (y : ℝ) :
    (1 + param^2 - C y * param) * ((1 + C y * X) * (1 - C y * X)⁻¹) =
    1 + param^2 + C y * param := by
  have hm := PowerSeries.mul_inv_cancel (1 - C y * X) (by simp)
  have ha : (1 + param^2) * (1 - C y * X) = 1 + param^2 - C y * param := by
    linear_combination C y * param_eq
  have hb : (1 + param^2) * (1 + C y * X) = 1 + param^2 + C y * param := by
    linear_combination -C y * param_eq
  rw [← ha, ← hb]
  calc
    _ = ((1 + param^2) * (1 + C y * X)) * ((1 - C y * X) * (1 - C y * X)⁻¹) := by ring
    _ = _ := by rw [hm,mul_one]

private theorem factorization (p : Pairing n) (w : Word n) :
    Polynomial.aeval param (denominator p w) * nodeSeries p w =
      Polynomial.aeval param (numerator p w) := by
  simp only [denominator, numerator, nodeSeries, map_prod, map_add, map_sub, map_mul, map_pow,
    map_one, Polynomial.aeval_X, Polynomial.aeval_C, PowerSeries.algebraMap_eq,
    ← Finset.prod_mul_distrib]
  exact prod_congr rfl fun a _ => one_factor _

private theorem denominator_ne (p : Pairing n) (w : Word n) :
    Polynomial.aeval param (denominator p w) ≠ 0 := by
  intro he
  have h := congrArg constantCoeff he
  simp [denominator, param] at h

private theorem free_constant (p : Pairing n) (w : Word n) :
    constantCoeff (Polynomial.aeval param (freeEigen p w)) ≠ 0 := by
  have hc (f : Polynomial ℝ) : constantCoeff (Polynomial.aeval param f) = f.eval 0 := by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.eval_add]
    | monomial i r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [param]
  rw [hc]
  exact freeEigen_zero_ne p w

private theorem cross_series (p : Pairing n) (w v : Word n) :
    Polynomial.aeval param (freeEigen p w) * nodeSeries p v =
      Polynomial.aeval param (freeEigen p v) * nodeSeries p w := by
  have h := congrArg (Polynomial.aeval param) (freeEigen_cross p w v)
  simp only [map_mul, ← factorization] at h
  apply mul_left_cancel₀ (mul_ne_zero (denominator_ne p w) (denominator_ne p v))
  linear_combination h

private theorem normalize (p : Pairing n) :
    ∃ F : PowerSeries ℝ, ∀ w : Word n,
      nodeSeries p w = Polynomial.aeval param (freeEigen p w) * F := by
  have hv : Nonempty (Word n) := Fintype.card_pos_iff.mp (by
    rw [sector_card]
    exact Nat.choose_pos (by omega))
  obtain ⟨v⟩ := hv
  refine ⟨nodeSeries p v * (Polynomial.aeval param (freeEigen p v))⁻¹, fun w => ?_⟩
  rw [← mul_assoc, cross_series p w v,
    mul_comm (Polynomial.aeval param (freeEigen p v)), mul_assoc,
    PowerSeries.mul_inv_cancel _ (free_constant p v), mul_one]

private theorem coeff_aeval_mul (f : Polynomial ℝ) (F : PowerSeries ℝ) (j : ℕ) :
    coeff j (Polynomial.aeval param f * F) =
      ∑ i ∈ range (j+1), f.coeff i * coeff j (param^i * F) := by
  have hd : f.natDegree < j+1+f.natDegree := by omega
  rw [Polynomial.aeval_eq_sum_range' hd, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _))
  intro i _ hi
  have hji : ¬i ≤ j := by rw [mem_range] at hi; omega
  rw [param, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hji, mul_zero]

theorem coeff_linear (p : Pairing n) (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ w : Word n,
      coeff j (nodeSeries p w) = ∑ i ∈ range (j+1), (freeEigen p w).coeff i * c i := by
  obtain ⟨F,hF⟩ := normalize p
  refine ⟨fun i => coeff j (param^i * F), fun w => ?_⟩
  rw [hF, coeff_aeval_mul]

end OddPower

/-- A Taylor coefficient of the normalized product uses only transfer
coefficients up to its own index, with scalars independent of the word. -/
theorem nodeSeries_action (p : Pairing n) (j : ℕ) :
    ∃ T ∈ Submodule.span ℝ (opCoeff n 0 '' Set.Iic j),
      T * slaterMatrix p =
        slaterMatrix p * diagonal (fun w => coeff j (nodeSeries p w)) := by
  obtain ⟨c,hc⟩ := OddPower.coeff_linear p j
  refine ⟨∑ i ∈ range (j+1), c i • opCoeff n 0 i, ?_, ?_⟩
  · apply Submodule.sum_mem
    exact fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩)
  · rw [Matrix.sum_mul]
    ext s w
    simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      opCoeff_slater, Matrix.mul_diagonal, hc, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring

end XXZ.Step61.Fixed
