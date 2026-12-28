import AnnalsGibbs.ClaudeTBAWrong

/-!
The lower bound (5.9) for the function f_x of (5.8) on the wrong branch (10_axisroots.tex, 33-78).

For Δ > 1 put f_x(u) = V(x+iu) - νu/2.  If ν ≤ 1/2 and V(nt+y) - V(nt-y) = I_{n+1}(x,y) + G_n(x,y), then
f_x(nt+y) - f_x(nt-y) ≥ c/n for n ≥ n₁, with c and n₁ uniform in x and in δ ≤ y < t.  With (5.6) this is the statement of the
paper: if E_{n₀}(x,y) ≠ 0, then the bound holds along y_n = y, t - y, y, … for all large n.  The same statement is given for
Δ = 1, where f_x(u) = V(x+iu) - ν log u and the bound is c/n².
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis
open LogQuad (V fx samp)
open scoped LogQuad

/-- (5.8) for Δ > 1: f_x(u) = V(x+iu) - νu/2, where ν is the mass of μ. -/
def fC (μ : Measure Cyl) (x : Circ) (u : ℝ) : ℝ := VC μ x u - μ.real univ * (u / 2)

/-- (5.9) for Δ > 1: if W(nt+y) - W(nt-y) = π K_y * (a_n + H_{n-2}), which is I_{n+1} + G_n by (5.7), and ν ≤ 1/2, then
f(nt+y) - f(nt-y) ≥ c/n for f(u) = W(u) - νu/2 and n ≥ n₁; c and n₁ do not depend on x, on y ∈ [δ,t) and on W. -/
theorem circ_lowerwrong {Δ : ℝ} (hΔ : 1 < Δ) {ν : ℝ} (hν : ν ≤ 1/2) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, δ ≤ y → y < Real.arcosh Δ →
      ∀ W : ℝ → ℝ, W (n * Real.arcosh Δ + y) - W (n * Real.arcosh Δ - y) =
        π * (conv volume (KiC (Real.arcosh Δ) y) ((circleModel Δ hΔ).a n) x + (circHeights Δ hΔ).KH H (n-2) y x) →
      c / (n:ℝ) ≤ (W (n * Real.arcosh Δ + y) - ν * ((n * Real.arcosh Δ + y) / 2)) -
        (W (n * Real.arcosh Δ - y) - ν * ((n * Real.arcosh Δ - y) / 2)) := by
  obtain ⟨c, hc, n₁, h⟩ := circ_growth hΔ hH hp hlow hδ
  refine ⟨c, hc, n₁, fun n hn x y h1 h2 W hW => ?_⟩
  have h3 := h n hn x y h1 h2
  rw [← hW] at h3
  have h4 : ν * y ≤ 1/2 * y := mul_le_mul_of_nonneg_right hν (hδ.le.trans h1)
  linarith

/-- (5.6) and (5.9) for Δ > 1: let μ have mass at most 1/2.  There are c > 0 and n₁ such that at every point with
δ ≤ y ≤ t - δ and E_{n₀}(x,y) ≠ 0 where the property of Lemma 5.2 holds at (x,y) and (x,t-y),
f_x(nt+y_n) - f_x(nt-y_n) ≥ c/n for all n ≥ n₁. -/
theorem circ_wrong {Δ : ℝ} (hΔ : 1 < Δ) {μ : Measure Cyl} [IsFiniteMeasure μ] (hν : μ.real univ ≤ 1/2)
    {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum H I) {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, δ ≤ y → y ≤ Real.arcosh Δ - δ →
      (circHeights Δ hΔ).Propagates (VC μ) I x y → (circHeights Δ hΔ).Propagates (VC μ) I x (Real.arcosh Δ - y) →
      (circHeights Δ hΔ).E (VC μ) I n₀ x y ≠ 0 →
      c / (n:ℝ) ≤ fC μ x (n * Real.arcosh Δ + (circHeights Δ hΔ).alt n₀ n y) -
        fC μ x (n * Real.arcosh Δ - (circHeights Δ hΔ).alt n₀ n y) := by
  obtain ⟨c, hc, n₁, h⟩ := circ_lowerwrong hΔ hν hH hp hlow hδ
  refine ⟨c, hc, max n₁ (n₀+2), fun n hn x y h1 h2 h3 h4 hE => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
  have h5 := (circHeights Δ hΔ).wrong_branch hH hp hI (hδ.trans_le h1) (h2.trans_lt (sub_lt_self _ hδ)) h3 h4 hn₀ hE m
  have h6 : δ ≤ (circHeights Δ hΔ).alt n₀ (n₀+2+m) y ∧ (circHeights Δ hΔ).alt n₀ (n₀+2+m) y < Real.arcosh Δ := by
    rcases (circHeights Δ hΔ).alt_mem n₀ (n₀+2+m) y with e | e
    · rw [e]; exact ⟨h1, by linarith⟩
    · rw [e]
      change δ ≤ Real.arcosh Δ - y ∧ Real.arcosh Δ - y < Real.arcosh Δ
      constructor <;> linarith
  refine h (n₀+2+m) ((le_max_left _ _).trans hn) x _ h6.1 h6.2 (VC μ x) ?_
  rw [show n₀ + 2 + m - 2 = n₀ + m by omega]
  exact h5

/-- (5.6) and (5.9) at Δ = 1: the same with f_x(u) = V(x+iu) - ν log u and the bound c/n², uniformly in |x| ≤ R and
δ ≤ y ≤ 1 - δ. -/
theorem line_wrong {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hν : μ.real univ ≤ 1/2)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum H I) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, |x| ≤ R → δ ≤ y → y ≤ 1 - δ →
      lineHeights.Propagates (VL μ) I x y → lineHeights.Propagates (VL μ) I x (1 - y) →
      lineHeights.E (VL μ) I n₀ x y ≠ 0 →
      c / (n:ℝ)^2 ≤ fx μ x (n + lineHeights.alt n₀ n y) - fx μ x (n - lineHeights.alt n₀ n y) := by
  obtain ⟨c, hc, n₁, h⟩ := line_lowerwrong hν hH hp hlow R hδ
  refine ⟨c, hc, max n₁ (n₀+2), fun n hn x y hx h1 h2 h3 h4 hE => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_right n₁ (n₀+2)).trans hn)
  have h5 := lineHeights.wrong_branch hH hp hI (hδ.trans_le h1) (h2.trans_lt (sub_lt_self _ hδ)) h3 h4 hn₀ hE m
  have h6 : δ ≤ lineHeights.alt n₀ (n₀+2+m) y ∧ lineHeights.alt n₀ (n₀+2+m) y ≤ 1 - δ := by
    rcases lineHeights.alt_mem n₀ (n₀+2+m) y with e | e
    · rw [e]; exact ⟨h1, h2⟩
    · rw [e]
      change δ ≤ 1 - y ∧ 1 - y ≤ 1 - δ
      constructor <;> linarith
  refine h (n₀+2+m) ((le_max_left _ _).trans hn) x _ hx h6.1 h6.2 (VL μ x) ?_
  rw [show ((n₀+2+m : ℕ):ℝ) * lineHeights.t = ((n₀+2+m : ℕ):ℝ) from mul_one _] at h5
  rw [show n₀ + 2 + m - 2 = n₀ + m by omega]
  exact h5

#print axioms circ_lowerwrong
#print axioms circ_wrong
#print axioms line_wrong
end XXZ.AnnalsGibbs.TBA.Axis
end
