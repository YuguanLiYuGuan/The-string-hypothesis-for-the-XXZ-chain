import XXZ.PhaseThreePrimitiveRealize
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Formal expansions at Y = 0 for the scalar denominators in Step 20.
The inverse of every 1 ± q^a Y is computed coefficient by coefficient.
No bound on the degree of an eigenvalue's numerator enters this step. -/

noncomputable section
open PowerSeries Finset
namespace XXZ.Step61.Fixed.Comparison

variable {n : ℕ}

def RealizedSeries (F : Line n → ℂ⟦X⟧) : Prop :=
  ∀ k : ℕ, Realized (fun p => coeff k (F p))

namespace RealizedSeries

variable {F G : Line n → ℂ⟦X⟧}

theorem C_mem {f : Line n → ℂ} (hf : Realized f) :
    RealizedSeries (fun p => C (f p)) := by
  intro k
  simp only [coeff_C]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    exact hf
  simp only [ite_eq_right hk]
  exact Realized.zero

theorem X_mem : RealizedSeries (fun _ : Line n => (X : ℂ⟦X⟧)) := by
  intro k
  simp only [coeff_X]
  split
  · exact Realized.one
  · exact Realized.zero

theorem zero : RealizedSeries (fun _ : Line n => (0 : ℂ⟦X⟧)) := by
  intro k
  simp only [map_zero]
  exact Realized.zero

theorem one : RealizedSeries (fun _ : Line n => (1 : ℂ⟦X⟧)) := by
  simpa using C_mem (Realized.one (n := n))

theorem add (hF : RealizedSeries F) (hG : RealizedSeries G) :
    RealizedSeries (fun p => F p + G p) := by
  intro k
  simp only [map_add]
  exact (hF k).add (hG k)

theorem sub (hF : RealizedSeries F) (hG : RealizedSeries G) :
    RealizedSeries (fun p => F p - G p) := by
  intro k
  simp only [map_sub]
  exact (hF k).sub (hG k)

set_option maxHeartbeats 500000 in
theorem mul (hF : RealizedSeries F) (hG : RealizedSeries G) :
    RealizedSeries (fun p => F p * G p) := by
  intro k
  simp only [coeff_mul]
  exact Realized.sum (antidiagonal k) (F := fun (x : ℕ × ℕ) (p : Line n) => coeff x.1 (F p) * coeff x.2 (G p))
    (fun x _ => (hF x.1).mul (hG x.2))

theorem pow (hF : RealizedSeries F) (k : ℕ) : RealizedSeries (fun p => F p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (n := n))
  | succ k ih => simpa only [pow_succ] using ih.mul hF

theorem sum {ι : Type*} (s : Finset ι) {W : ι → Line n → ℂ⟦X⟧}
    (h : ∀ i ∈ s, RealizedSeries (W i)) : RealizedSeries (fun p => ∑ i ∈ s, W i p) := by
  intro k
  simp only [map_sum]
  exact Realized.sum s (F := fun i p => coeff k (W i p)) (fun i hi => h i hi k)

/-- The recurrence for an inverse needs only the previous coefficients. -/
theorem inv (hF : RealizedSeries F) (hc : ∀ p, constantCoeff (F p) = 1) :
    RealizedSeries (fun p => (F p)⁻¹) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    simp only [coeff_inv k, hc, inv_one]
    by_cases hk : k = 0
    · simp only [ite_eq_left hk]
      exact Realized.one
    simp only [ite_eq_right hk, neg_mul, one_mul]
    apply Realized.neg
    apply Realized.sum (antidiagonal k) (F := fun x p =>
      if x.2 < k then coeff x.1 (F p) * coeff x.2 (F p)⁻¹ else 0)
    intro x _
    by_cases hx : x.2 < k
    · simp only [ite_eq_left hx]
      exact (hF x.1).mul (ih x.2 hx)
    simp only [ite_eq_right hx]
    exact Realized.zero

end RealizedSeries
end XXZ.Step61.Fixed.Comparison
