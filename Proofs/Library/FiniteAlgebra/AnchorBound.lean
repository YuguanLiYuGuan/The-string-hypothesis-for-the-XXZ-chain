import XXZ.PhaseThreeAnchorLift
import XXZ.PhaseThreePrimitiveDet

/-! An upper bound from interpolation with algebraic integer coefficients.
The denominators in the realized expressions still have integral initial
term one. The extra coefficient ring is only used on the limiting rows. -/
noncomputable section
open Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step22 Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n

theorem leading_le {p : ℕ → Frame n} (hp : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (w : I → ℤ) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, Test p w (fun j => if i=j then (d i : ℂ) else 0))
    {a : OrderBasis n} (ha : PrimitiveCoordinates a) :
    |((orderGram a).leadingCoeff : ℝ)| ≤ ((∏ i,d i : ℕ):ℝ)^2 := by
  by_cases he : (orderGram a).leadingCoeff = 0
  · rw [he,Rat.cast_zero,abs_zero]
    exact sq_nonneg _
  have h (V : Sq n ℂ) (hV : ∀ i, Reads p w (V i)) :
      ∃ t : ℤ, V.det^2 = (t:ℂ)^2 * ((orderGram a).leadingCoeff : ℂ) := by
    unfold Reads at hV
    choose f hf hlim using hV
    exact limit_det_sq p (-w) f V hp hf hlim ha
  have hh := integral_det (Reads p w) he h (diagonal (fun i => (d i:ℂ))) (by
    intro i
    exact ht i)
  apply le_of_integral he (Finset.prod_pos (fun i _ => hd i)).ne'
  rw [det_diagonal] at hh
  simpa only [Nat.cast_prod] using hh

theorem log_le {p : ℕ → Frame n} (hp : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (w : I → ℤ) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (ht : ∀ i, Test p w (fun j => if i=j then (d i : ℂ) else 0))
    (b : ℕ) (hb : ∀ i, d i ≤ (2*(2*n))^(b*(2*n))) (hn : 0 < n) :
    ∃ a : OrderBasis n, IntegralCoordinates a ∧
      Real.log |((orderGram a).leadingCoeff : ℝ)| ≤
        (2*b:ℝ) * dimR n * lengthR n * Real.log (2 * lengthR n) := by
  obtain ⟨a,ha,ha'⟩ := exists_primitive_orderBasis n
  refine ⟨a,ha,?_⟩
  have hh : (∏ i,d i) ≤ (2*(2*n))^(b*(2*n)*Fintype.card (Word n)) := by
    rw [pow_mul,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod' (fun i _ => hb i)
  have hh' : ((∏ i,d i : ℕ):ℝ)^2 ≤
      ((2 * lengthR n)^(b*(2*n)*Fintype.card (Word n)))^2 := by
    unfold lengthR
    gcongr
    exact_mod_cast hh
  have hl : 1 ≤ (2 * lengthR n) := by unfold lengthR; linarith [(show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)]
  have hD := (leading_le hp w d hd ht ha').trans hh'
  by_cases hz : ((orderGram a).leadingCoeff : ℝ) = 0
  · rw [hz,abs_zero,Real.log_zero]
    have := Real.log_nonneg hl
    have hd' : 0 < dimR n := Step22.states_pos _
    have hh : 0 < lengthR n := by unfold lengthR; positivity
    positivity
  have := Real.log_le_log (abs_pos.mpr hz) hD
  rw [Real.log_pow, Real.log_pow] at this
  apply this.trans_eq
  unfold dimR lengthR
  rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _]
  push_cast
  ring

end XXZ.Step61.Fixed.Anchor

