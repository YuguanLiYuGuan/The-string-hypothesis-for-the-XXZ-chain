import XXZ.ArithmeticUpper
import XXZ.ArithmeticEnergy
import XXZ.ArithmeticMass
import XXZ.ArithmeticPotential

/-! What a real weak limit forces at a single fixed real point and at
each finite set of Chebyshev nodes. No uniform convergence of potentials
or simplicity of the finite roots is assumed. -/
open MeasureTheory Filter Polynomial
open scoped Topology
noncomputable section
namespace XXZ.Arithmetic
variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.eventually_potential_lt (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (hreal : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, potential (P n) x < b := by
  have he := d.real_law hr hS hreal
  obtain ⟨hi,hz⟩ := arcsine_potential_zero hx
  have hn := arcsine_ae_ne x
  rw [← he] at hi hz hn
  have hp : ∀ n, ∀ z ∈ (polyC (P n)).roots, 0 < ‖2 * (x:ℂ) - 2 * (z / 2)‖ := by
    intro n z h
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    apply norm_pos_iff.mpr
    intro e
    exact hr n z h (by rw [← sub_eq_zero.mp e]; simp)
  have hu := d.eventually_log_lt (f := fun z => ‖2 * (x:ℂ) - 2 * z‖)
    (by fun_prop) hp (hn.mono fun _ h => norm_pos_iff.mpr h) hi (hz.trans_lt hb)
  filter_upwards [hu] with n h
  rw [potential_eq (fun e => by simpa [e] using d.positive n) (hr n) x]
  exact h

theorem RootLimit.eventually_angle_lt (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (hreal : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0)
    {s : ℕ} (hs : 0 < s) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, angleValue (P n) s < b := by
  have he := d.real_law hr hS hreal
  obtain ⟨hi,hz⟩ := arcsine_test_zero hs
  rw [← he] at hi hz
  have hn := (d.chebyshev hr hs).1
  have hp : ∀ n, ∀ z ∈ (polyC (P n)).roots, 0 < test (angleQ s) (z / 2) := by
    intro n z h
    rw [test, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact norm_pos_iff.mpr ((hr n).angleQ hs z h)
  have hu := d.eventually_log_lt (continuous_test (angleQ s)) hp
    (hn.mono fun _ h => lt_of_le_of_ne (norm_nonneg _) h.symm) hi (hz.trans_lt hb)
  filter_upwards [hu] with n h
  rw [angleValue_eq (fun e => by simpa [e] using d.positive n) (hr n) hs]
  exact h

theorem RootLimit.angleValue_tendsto_zero (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (hS : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀)
    (hreal : ∀ᵐ z ∂(μ : Measure ℂ), z.im = 0)
    {s : ℕ} (hs : 0 < s) :
    Tendsto (fun n => angleValue (P n) s) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, fun _ hb => d.eventually_angle_lt hr hS hreal hs hb⟩
  intro b hb
  have hl := d.small.const_mul (-((angleQ s).natDegree : ℝ))
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds hb)] with n hn
  have hp : P n ≠ 0 := fun e => by simpa [e] using d.positive n
  apply lt_of_lt_of_le hn
  change _ * rate (P n) ≤ angleValue (P n) s
  rw [angleValue_eq hp (hr n) hs, rate, ← mul_div_assoc, rootAvg]
  simp only [test, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact div_le_div_of_nonneg_right
    (log_resultant_lower (P n) _ hp ((hr n).angleQ hs)) (Nat.cast_nonneg _)

end XXZ.Arithmetic
