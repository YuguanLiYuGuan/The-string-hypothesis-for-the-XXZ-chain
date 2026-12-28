import XXZ.PhaseFourFourierSamples

/-! Two sequences satisfying the same shift relations have identical
limiting nonzero angular modes. Subsequence selection is per radial test. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology ENNReal
namespace XXZ.Step70.Harmonic
open Angles Fusion
attribute [local instance] period

def Match (μ ν : FiniteMeasure Cylinder) : Prop :=
  ∀ᵐ x : ℝ, ∀ m : ℕ, 0 < m → moment μ m x = moment ν m x

namespace Samples

def eqns (s : Samples) (a x : ℝ) (φ : ℕ → ℕ) (θ : CircleAngle) :=
  let f := fun n => physical (s.n n) (s.P n) x (s.u n) θ
  Relations (score a θ) (field x a θ)
    (fun n i => rlog (s.n (φ n)) ((f (φ n)).l i))
    (fun n i => rlog (s.n (φ n)) ((f (φ n)).r i))

def obeys (s : Samples) (a : ℝ) :=
  ∀ᵐ x : ℝ, ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ θ ∂(volume : Measure CircleAngle), s.eqns a x (ψ ∘ φ) θ

lemma eqns.comp {s : Samples} {a x : ℝ} {ψ φ : ℕ → ℕ} {θ : CircleAngle}
    (h : s.eqns a x ψ θ) (hφ : Tendsto φ atTop atTop) :
    s.eqns a x (ψ ∘ φ) θ :=
  fun i j hij => (h i j hij).comp hφ

theorem matching {a : ℝ} (hi : Irrational a) {s t : Samples} {μ ν : FiniteMeasure Cylinder}
    (hs : s.obeys a) (ht : t.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hv : Tendsto t.u atTop (𝓝 a))
    (hr : Tendsto s.roots atTop (𝓝 μ)) (hr' : Tendsto t.roots atTop (𝓝 ν)) :
    Match μ ν := by
  filter_upwards [s.off,t.off,hs,ht] with x h₁ h₂ hsx htx
  obtain ⟨ψ,hψ,h₃⟩ := hsx id tendsto_id
  obtain ⟨φ,hφ,h₄⟩ := htx ψ hψ
  let e := ψ ∘ φ
  let F := fun n => s.seriesSum x (e n) - t.seriesSum x (e n)
  have he := hψ.comp hφ
  have hf : ∀ᵐ θ ∂(volume : Measure CircleAngle), Tendsto (fun n => F n θ) atTop (𝓝 0) := by
    filter_upwards [score_generic hi,h₃,h₄] with θ hg hA hB
    have h := difference hg (hA.comp hφ) hB
    have h₀ : Tendsto (fun n => s.vals x θ (e n) - t.vals x θ (e n)) atTop (𝓝 0) := h
    have h' := (Complex.continuous_ofReal.tendsto 0).comp h₀
    simpa only [F,Pi.sub_apply,Function.comp_def,Complex.ofReal_sub,Complex.ofReal_zero,
      s.vals_eq h₁,t.vals_eq h₂] using h'
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at hf
  intro m hm
  have bs (i : ℕ) : Bdd 2 (s.seriesSum x i) := FourierSum_bdd (h₁ i) (s.bound i) _
  have bt (i : ℕ) : Bdd 2 (t.seriesSum x i) := FourierSum_bdd (h₂ i) (t.bound i) _
  have h₅ := tends (F:=F) (fun n => (bs (e n)).sub (bt (e n))) hf (m:ℤ)
  have h₆ := ((s.limits h₁ hu hr m).sub (t.limits h₂ hv hr' m)).comp he
  apply mul_left_cancel₀ (prefactor_ne hi hm)
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique h₆ (h₅.congr' (Eventually.of_forall fun n =>
    sub_coeff (bs (e n)) (bt (e n)) _))

end Samples
end XXZ.Step70.Harmonic
end
