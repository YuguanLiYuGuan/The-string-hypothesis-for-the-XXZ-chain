import ProofDivisionRows

/-! 05_column.tex:61–67 before any replacement of the temperature rows.
All variables occur once in the mixed derivative. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open scoped Matrix.Norms.L2Operator Topology Real
set_option maxHeartbeats 1200000
variable {L k m : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

def difference (W : Q.Weights) (z Δ : ℝ) (P A : Product.Physical L) (β : Variables k) : ℂ :=
  spin W z Δ A β / spin W z Δ P β - spin W z Δ A β / spin W z Δ (L:=L) 1 β

theorem difference_same (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hL : 2 ≤ L) (P A : Product.Physical L)
    (hp : mean (freeExponent 0 z Δ L) P ≠ 0) :
    Same (n:=k) (difference W z Δ P A) (fun β => error z Δ P A (∑ i, β i)) := by
  have hs := spin_same (z:=z) (k:=k) hW hw hΔ hL
  have h1 := (hs A).ratio (hs P) (by rw [spin_zero hW hw hΔ hL]; exact hp)
  have h2 := (hs A).ratio (hs 1) (by
    rw [spin_zero hW hw hΔ hL,mean,mul_one,mean_one (free_self 0 z Δ L)]
    exact one_ne_zero)
  have h := h1.plus ((Same.scalar (-1)).times h2)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- The normalized denominator lies exponentially close to one and the
constant term of the quotient is therefore well-defined for large L. -/
theorem small_denominator {P A : ∀ L, Product.Physical L} (hc : Control z Δ P A) :
    ∃ E γ : ℝ, 0 < E ∧ 0 < γ ∧ ∀ L, ‖mean (freeExponent 0 z Δ L) (P L)-1‖ ≤ E*Real.exp (-γ*L) := by
  obtain ⟨E,γ,hE,hγ,h⟩ := hc
  refine ⟨E,γ,hE,hγ,fun L => ?_⟩
  have h1 : mean (freeExponent 0 z Δ L) 1 = 1 := by
    rw [mean,mul_one,mean_one (free_self 0 z Δ L)]
  rw [← h1, ← Clu.mean_sub]
  exact (mean_le_freeNorm (free_self 0 z Δ L) _).trans (h L).1

def Coefficient (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop,
    let P := Steps.passP W m L u 0
    let A := deriv (Steps.passP W m L u) 0
    spin W z Δ P (0 : Variables k) ≠ 0 ∧ spin W z Δ 1 (L:=L) (0 : Variables k) = 1 ∧
    AnalyticAt ℂ (difference W z Δ P A) (0 : Variables k) ∧
    ‖Jets.mixed direction univ (difference W z Δ P A) (0 : Variables k)‖ ≤
      C * L^(k+1) * Real.exp (-γ*L)

theorem coefficient (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (h : PhysicalEstimate W m u z Δ) : Coefficient W m u z Δ := by
  obtain ⟨E,δ,hE,hδ,hd⟩ := small_denominator h.2.1
  have lim : Tendsto (fun L : ℕ => E*Real.exp (-δ*L)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul E
  obtain ⟨γ,hγ,hj⟩ := h.2.2
  refine ⟨γ,hγ,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := hj k
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 2,hk,lim.eventually (gt_mem_nhds zero_lt_one)] with L hL hLk he
  let P := Steps.passP W m L u 0
  let A := deriv (Steps.passP W m L u) 0
  have hp : mean (freeExponent 0 z Δ L) P ≠ 0 := by
    intro h0
    have ht : ‖mean (freeExponent 0 z Δ L) P - 1‖ < 1 := (hd L).trans_lt he
    simp [h0] at ht
  have eq := difference_same (k:=k) hW hw hΔ hL P A hp
  refine ⟨?_,?_,eq.left,(by rw [eq.equal univ]; exact hLk.2)⟩
  · rw [spin_zero hW hw hΔ hL]; exact hp
  · rw [spin_zero hW hw hΔ hL,mean,mul_one,mean_one (free_self 0 z Δ L)]

theorem coefficient_isotropic (M : ℕ) (hx : u.re ≠ 0) (hy : |u.im| < 1) (z : ℝ) :
    Coefficient Q.rational (M+1) u z 1 :=
  coefficient Physical.linear Complex.I_ne_zero (by simp [Q.rational]) (isotropic M hx hy z)

theorem coefficient_easyAxis (M : ℕ) {t : ℝ} (hx : Real.sin (u.re/2) ≠ 0)
    (hy : |u.im| < t) (z : ℝ) :
    Coefficient (Q.trigonometric t) (M+1) u z (Real.cosh t) := by
  apply coefficient (Physical.sin t) (PairAxis.sine_eta ((abs_nonneg _).trans_lt hy)) _ (easyAxis M hx hy z)
  change Complex.cos (Complex.I * (t:ℂ)) = _
  rw [mul_comm,Complex.cos_mul_I,Complex.ofReal_cosh]

theorem coefficient_rows {α x : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x ≠ 0) (z : ℝ) :
    Coefficient (Q.hyperbolic (π*α)) (Inv.dimR α k - 2 + 1)
      (x + (Line.phase (parityD α k) : ℂ) * Complex.I) z (Real.cos (π*α)) := by
  have hy : |(0:ℝ)| < π * (Plane.row α k).c := by
    rw [abs_zero]
    exact mul_pos Real.pi_pos ((Plane.isLen_len h0 h1).c_pos hk hk2)
  have hr := PairCol.interior_of (Steps.eta_sinh (π*α)) (row_admissible h0 h1 hk hk2 hy)
  apply coefficient (Physical.sinh _) (Steps.eta_sinh_ne hr) _ (rows h0 h1 hk hk2 hx z)
  change Complex.cosh (Complex.I * ((π*α:ℝ):ℂ)) = _
  rw [mul_comm,Complex.cosh_mul_I,Complex.ofReal_cos]

#print axioms difference_same
#print axioms small_denominator
#print axioms coefficient
#print axioms coefficient_isotropic
#print axioms coefficient_easyAxis
#print axioms coefficient_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
