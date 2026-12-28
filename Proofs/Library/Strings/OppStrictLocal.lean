import StringsIX.OppStrictBound
import StringsIX.OppIXGeneralStrip
import StringsIX.OppIXEdgeLocal

/-! Local uniform bound on the normalized insertion for every
sector vector and every length, independently of temperature. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}


variable {a g δ : ℝ} {τ : ℂ → ℂ} {v : ℂ}

theorem weight_analytic (hv : v.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (periodic : Bool) (M L : ℕ) (t a g : ℝ) :
    AnalyticAt ℂ (weightDer periodic M L t a g τ) v := by
  let u := Twisted.start M t v
  have hu := strip_off hv M t
  let A := factor periodic (M+1) L t a g τ 0
  let B := factor periodic (M+1) L t a g τ 1
  let H := den periodic (M+1) L t a g
  have ha : AnalyticAt ℂ A u := spec_analytic hu ht _ _ _ _ _ _ _
  have hb : AnalyticAt ℂ B u := spec_analytic hu ht _ _ _ _ _ _ _
  have hd : AnalyticAt ℂ H u := den_analytic hu _ _ _ _ _ _
  have hd₀ : H u ≠ 0 := den_ne hu _ _ _ _ _ _
  have hc : AnalyticAt ℂ (Twisted.start M t) v :=
    by
      unfold Twisted.start
      exact (analyticAt_id.sub analyticAt_const).div_const
  let F (u : ℂ) := ((A u * deriv B u - deriv A u * B u) / (4 * H u)) /
    (mult periodic * (L:ℂ))
  have hf : AnalyticAt ℂ F u := (((ha.mul hb.deriv).sub (ha.deriv.mul hb)).div
      ((show AnalyticAt ℂ (fun _ : ℂ => (4:ℂ)) u from analyticAt_const).mul hd) (mul_ne_zero (by norm_num) hd₀)).div_const
  refine (hf.comp (f:=Twisted.start M t) hc).congr ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually_ne hv] with w hw
  rw [weightDer, value_deriv (strip_off hw M t) ht]
  rfl

theorem weighted_near
    (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hv : v ∈ Twisted.domain phaseBit δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 v, ∀ j : Sigma (fun L => Sector L (m L)),
      ‖weightDer periodic M j.1 t a g (f j.1 j.2) w‖ ≤ C := by
  obtain ⟨R,D,hR,hD,hU⟩ := start_local_bounds hv hp hd
  have hu := strip_off hv.1 M t
  have he : ∀ᶠ w : ℂ in 𝓝 v, (Twisted.start M t w).re ≠ 0 :=
    (Complex.continuous_re.comp (Twisted.start_continuous M t)).continuousAt.eventually_ne hu
  cases periodic
  · obtain ⟨W, hw⟩ := edgeWeight_local (Ends.mk t a g) hu (M+1)
    let C := ∑ _ : Terms (M+1) (M+1), (W*(R*R) + W*(D*R + R*D))
    refine ⟨|C|,?_⟩
    filter_upwards [hU,he,((Twisted.start_continuous M t).tendsto v).eventually hw]
      with w h' hne hw'
    rintro ⟨L,i⟩
    by_cases hL : L = 0
    · subst L
      simpa only [weightDer,Nat.cast_zero,mul_zero,div_zero,norm_zero] using abs_nonneg C
    refine value_le hn hne (h L) i ?_ (abs_nonneg C)
    exact (open_bound hn hne h' hR hD hw' (show 1 ≤ L by omega)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))
  let C := ∑ i, ‖twistW (M+1) a i‖ * D
  refine ⟨|C|,?_⟩
  filter_upwards [hU,he] with w h' hne
  rintro ⟨L,i⟩
  refine value_le hn hne (h L) i ?_ (abs_nonneg C)
  exact (periodic_bound h' a g L).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _))

#print axioms weight_analytic
#print axioms weighted_near
end XXZ.StringsIX.Resonance.Opp.General
end
