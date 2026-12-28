import XXZ.PhaseFourFourierExtract
import XXZ.PhaseFourFourierActual
import XXZ.PhaseFourSiteStripCross

/-! Step 70 (2). The finite-lift compactness and all recurrence
exceptional estimates are now instantiated on the actual monic Q. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Step70 Step70.Termwise Step70.Shift Step70.Angles
open Harmonic Fusion
variable {a c : ℝ} {u : ℕ → ℝ}
  (s : ∀ n, Physical.Data n (u n)) (r : ∀ n, Word n)

theorem sample_mass :
    ∀ᶠ n in atTop, ((sample s r).roots n).mass=2 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply NNReal.eq
  change (empirical n (lifts (Q n ((s n).w (r n)))) : Measure Cylinder).real univ = _
  rw [Measure.real,empirical,FiniteMeasure.toMeasure_mk,smul_apply,smul_eq_mul,atoms_univ,
    card_lifts,(Q_leading _ _).2,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp

theorem sample_tight (ha : a ∈ Ioo (0:ℝ) 1) (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) : (sample s r).Controlled := by
  obtain ⟨B,hB,h⟩ := sample_bound ha hu hc ht
  exact ⟨B,hB,h.mono fun n hn => hn (s n) (r n)⟩

theorem sample_relations (hi : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (u n))
    (h : ∀ᵐ x : ℝ, AdjacentOrders s r x a) : (sample s r).obeys a := by
  filter_upwards [h,show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff];simp] with x h₁ hx
  intro ψ hψ
  obtain ⟨φ,hφ,h₂⟩ := shift_extract (physical_invariant (fun n => Q n ((s n).w (r n))) x u)
    hi hi' hu (one_lt_cosh.mpr hx) (h₁.realizes hx hi hu hm hi') hψ
  refine ⟨φ,hφ,?_⟩
  exact h₂

theorem roots_of_reference (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (u n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, admissible c n (u n))
    (h : ∀ᵐ x : ℝ, AdjacentOrders s r x a) (hr : Samples.Reference a) :
    ∃ ν : FiniteMeasure Cylinder, (ν:Measure Cylinder) = candidate a ∧
      Tendsto (sample s r).roots atTop (𝓝 ν) :=
  Samples.identify ha hi (sample_tight s r ha hu hc ht) (sample_mass s r)
    (sample_relations s r hi hu hm hi' h) hu hr

end XXZ.Step65.Station
end
