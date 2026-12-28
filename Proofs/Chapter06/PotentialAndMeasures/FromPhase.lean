import AFYMatch
import Bridge.SixDensity

/-! The passage from the analytic phase limit to DD follows the earlier
project proof Bridge/SixDensity.lean, avail_of_phase (lines 102–138).
We retain the uniform convergence for use with Jensen's formula. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Raw
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {N : ℕ → ℕ} {x₁ x₂ : ℝ}

theorem dd_of_phase {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Ψ : ∀ L, Ω L → ℂ → ℂ} {T : ℝ → ℝ} {s τ : ℝ}
    (hτ : 0 < τ) (h : Har.PhaseLim P σ (fun L => (N L : ℝ)) Ψ T x₁ x₂ s τ)
    (hZ : ∀ᶠ a : Σ L, Ω L in likely P, Pairs.Regular (Ψ a.1 a.2) x₁ x₂ s) :
    ContinuousOn T (Icc x₁ x₂) ∧
    TendstoUniformlyOn (fun a : Sigma Ω => fun x : ℝ =>
      Har.DD (N a.1) (Ψ a.1 a.2) ((x:ℂ) - s * Complex.I))
      (fun x => -2 * σ * T x) (likely P) (Icc x₁ x₂) := by
  obtain ⟨q, q1, q2, q3⟩ := h
  have hin : ∀ x ∈ Icc x₁ x₂, (x:ℂ) - s * Complex.I ∈ Har.Rect x₁ x₂ s τ := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [show ((x:ℂ) - s * Complex.I).re = x by simp]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [show ((x:ℂ) - s * Complex.I).im + s = 0 by simp, abs_zero]; exact hτ
  have hq : ∀ x ∈ Icc x₁ x₂, q ((x:ℂ) - s * Complex.I) = T x := fun x hx => q2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : Continuous fun x : ℝ => (x:ℂ) - s * Complex.I := by fun_prop
  have hTc : ContinuousOn T (Icc x₁ x₂) :=
    (Complex.continuous_re.comp_continuousOn (q1.continuousOn.comp hc.continuousOn hin)).congr fun x hx => by
      change T x = (q ((x:ℂ) - s * Complex.I)).re
      rw [hq x hx, Complex.ofReal_re]
  refine ⟨hTc,Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_⟩
  have h3 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ ∃ w ∈ (fun x : ℝ => (x:ℂ) - s * Complex.I) '' Icc x₁ x₂,
      η/2 ≤ ‖Har.dph σ (N a.1) (Ψ a.1 a.2) w - q w‖ := by
    refine (q3 _ (isCompact_Icc.image hc) (image_subset_iff.2 hin) (η/2) (half_pos hη)).congr fun L => ?_
    simp only [mem_ofPred_eq, not_not]
  have h4 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ ∃ x ∈ Icc x₁ x₂,
      η ≤ |Har.DD (N a.1) (Ψ a.1 a.2) ((x:ℂ) - s * Complex.I) - -2 * σ * T x| := by
    filter_upwards [h3, hZ] with a h5 h6
    rintro ⟨x, hx, h7⟩
    obtain ⟨U, u1, u2, u3, u4⟩ := h6
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [Har.DD_dph hσ2 _ (u2.differentiableAt (u1.mem_nhds (u4 x hx))) (u3 _ (u4 x hx))] at h7
    set D := Har.dph σ (N a.1) (Ψ a.1 a.2) ((x:ℂ) - s * Complex.I) with hD
    have h8 : ‖D - q ((x:ℂ) - s * Complex.I)‖ < η/2 := by
      by_contra h9; exact h5 ⟨_, mem_image_of_mem _ hx, not_lt.1 h9⟩
    rw [hq x hx] at h8
    have h9 := Complex.abs_re_le_norm (D - T x)
    rw [Complex.sub_re, Complex.ofReal_re] at h9
    rw [show -2 * σ * D.re - -2 * σ * T x = (-2 * σ) * (D.re - T x) by ring, abs_mul, abs_mul, hσ1, abs_neg, abs_two] at h7
    linarith
  filter_upwards [h4] with a ha
  intro x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_not_ge fun hg => ha ⟨x,hx,hg⟩

/-- T is the original quotient with extended fused factors.
The functions ψ use the Baxter sums and are only compared on punctured germs. -/
theorem fused_of_phase {d : ℕ} {S : ∀ n, Ω n → Set ℝ}
    (T : ∀ n, Ω n → QuotientTerms d) (ψ : ∀ n, Ω n → ℂ → ℂ) (s : ℝ)
    (N : ℕ → ℕ) {y : ℝ → ℝ}
    (pos : ∀ n i, ∀ x ∈ S n i, Avail (ψ n i) x)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (u v σ τ : ℝ) (f : ℝ → ℝ),
      u < v ∧ (∀ x ∈ Icc u v, 0 < f x) ∧
      (σ = 1 ∨ σ = -1) ∧ 0 < τ ∧
      Har.PhaseLim P σ (fun n => (N n:ℝ)) (fun n i => (T n i).ratio) f u v s τ ∧
      (∀ᶠ p : Sigma Ω in likely P, Pairs.Regular (T p.1 p.2).ratio u v s) ∧
      ∀ᶠ p : Sigma Ω in likely P, ∃ W : QuotientTerms d,
        (∀ j, FusedFactor (N p.1) C R y u v (W.num j)) ∧
        (∀ j, FusedFactor (N p.1) C R y u v (W.den j)) ∧
        (∀ x ∈ S p.1 p.2, 0 < |y x| → |y x| ≤ δ →
          (ψ p.1 p.2 =ᶠ[𝓝[≠] (x:ℂ)] fun z => (T p.1 p.2).ratio (z - s * Complex.I)) ∧
          ∃ φ : ℂ → ℂ, Tendsto φ (𝓝[≠] (x:ℂ)) (𝓝 (y x:ℂ)) ∧
            ∀ᶠ z in 𝓝[≠] (x:ℂ), (T p.1 p.2).ScaledAt W (z - s * Complex.I) (φ z)) ∧
        ∀ x ∈ Icc u v, |y x| ≤ 2 * δ ∧ (T p.1 p.2).ScaledAt W (x - s * Complex.I) (y x)) :
    FusedEstimates d (likely P) (fun p => N p.1) (fun p => S p.1 p.2) y := by
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [h] with δ hδ
  obtain ⟨u,v,σ,τ,f,huv,hf,hσ,hτ,hq,hr,hw⟩ := hδ
  obtain ⟨hcon,hd⟩ := dd_of_phase (N := N) (Ψ := fun n i => (T n i).ratio) hσ hτ hq hr
  refine ⟨u,v,s,σ,f,fun p => (T p.1 p.2).ratio, huv,hcon,hf,hσ,hr,hd,?_⟩
  filter_upwards [hw] with p hp
  obtain ⟨W,ha,hb,hg,ht⟩ := hp
  refine ⟨W.num,W.den,ha,hb,?_,?_⟩
  · intro x hx h₁ h₂
    obtain ⟨hg',φ,hφ,hg''⟩ := hg x hx h₁ h₂
    refine ⟨φ,_,pos _ _ x hx,hφ,?_⟩
    filter_upwards [hg',hg''] with z hz hz'
    exact hz.trans hz'.ratio_eq
  · exact fun x hx => ⟨(ht x hx).1,(ht x hx).2.ratio_eq⟩

#print axioms dd_of_phase
#print axioms fused_of_phase
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
