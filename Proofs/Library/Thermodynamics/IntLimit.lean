import XXZ.PhaseFourIntBound
import XXZ.PhaseFourIntDen
/-! The normalization cost has the same leading term as the endpoint factor.
This removes the one-sided scalar premise in the real asymptotic formula. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace XXZ.Step65.Integral
open Arithmetic Step70 Step70.Angles Step70.Poles Step70.Relative Step37 Step33

theorem floor_limit : Tendsto floorTerm atTop (𝓝 0) := by
  have ht : Tendsto (fun n => density n * V n 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun n => 8*|V n 0|) ?_ (by simpa using at_origin.abs.const_mul 8)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h := density_mem hn
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ density n by linarith [h.1])]
    exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
  unfold floorTerm
  simpa only [one_mul,zero_add,sub_self] using (ht.add (endpoint_tendsto.mul_const (log 4))).sub den_limit

theorem arithmetic_constants (hp : ∀ᶠ n in atTop, Det.AtPositive n) :
    ∃ b : ℕ → ℝ, Constants b ∧ Lower b := by
  have hh : ∀ n : ℕ, ∃ b : ℝ, 2 ≤ n → Det.AtPositive n → floorTerm n ≤ b ∧
      ∀ a ∈ Set.Ioo (0:ℝ) 1, Irrational a → Ray.normalized n a = Gfinite n a + b := by
    intro n
    by_cases h : 2 ≤ n ∧ Det.AtPositive n
    · exact (bound h.1 h.2).imp fun _ h _ _ => h
    exact ⟨0,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose b hb using hh
  refine ⟨b,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 2,hp] with n hn h using (hb n hn h).2
  intro ε he
  filter_upwards [eventually_ge_atTop 2,hp,
    floor_limit.eventually (Ioi_mem_nhds (neg_lt_zero.mpr he))] with n hn h h'
  exact lt_of_lt_of_le h' (hb n hn h).1

theorem lp (hp : ∀ᶠ n in atTop, Det.AtPositive n) (h : TypicalJ)
    {p : ℝ≥0∞} (hle : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) := by
  obtain ⟨b,hb,hl⟩ := arithmetic_constants hp
  exact Relative.lp hb h hl hle ht

theorem moving (hp : ∀ᶠ n in atTop, Det.AtPositive n) (h : MovingJ)
    {C : ℝ} (hC : ∀ᶠ n in atTop, Near.IntervalEstimate n C) :
    MovingIrrational := by
  obtain ⟨b,hb,hl⟩ := arithmetic_constants hp
  exact Relative.moving hb h hl hC

end XXZ.Step65.Integral
end
