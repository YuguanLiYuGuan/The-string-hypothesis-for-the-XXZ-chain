import AnnalsGibbs.ClaudeTBAIdent
import AnnalsGibbs.ClaudeTBAAxEqm

/-!
Data for the end of Section 5.2: the densities ρ = T - H of a competitor satisfy (7.5) and
Σ_j j∫ρ_j < ∞, the right side of (1.6) as a measure on any space containing the lines Im w = v, and the
joint continuity of a_u(x) and 𝓗(x,u) for u > 0 on the line and on the circle.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ}

/-- The densities ρ = T - H of a competitor of Section 4.1 satisfy (7.5) and Σ_j j∫ρ_j < ∞. -/
theorem Densities.of_competitor {H T : ℕ → X → ℝ} (C : Competitor μ M.S.s H T) :
    Densities M H (fun j x => T j x - H j x) := by
  obtain ⟨H', T', C', he⟩ := M.exists_comp C
  have iT : ∀ j, 1 ≤ j → Integrable (T j) μ := fun j hj => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact (C'.T_int n).congr (he n).2.symm
  have iρ : ∀ j, 1 ≤ j → Integrable (fun x => T j x - H j x) μ := fun j hj => (iT j hj).sub (C.int j hj)
  have h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ T j x - H j x ∧ T j x - H j x ≤ T j x := fun j hj => by
    filter_upwards [C.nonneg j hj, C.le j hj] with x h1 h2
    exact ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩
  have e : (fun j x => T j x - (T j x - H j x)) = H := by funext j x; ring
  have h7 := (densities_iff (M := M) iT iρ h0).2 (by rw [e]; exact C)
  refine ⟨iρ, C.int, fun j hj => (h0 j hj).mono fun x hx => hx.1, ?_, fun i hi => (h7 i hi).1, fun i hi => ?_⟩
  · obtain ⟨c, _, _, hc⟩ := C'.exists_limit
    refine (summable_nat_add_iff 1).1 ((C'.hasSum_mass hc).summable.congr fun j => ?_)
    push_cast
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(he j).1, (he j).2] with x h1 h2
    rw [h1, h2]
  · filter_upwards [(h7 i hi).2] with x hx
    rwa [sub_add_cancel]

/-- The right side of (1.6): Σ_j Σ_{k=1}^j (x ↦ pt(x, θ_{j,k}))_*(ρ_j dx), θ_{j,k} = (2k-j-1)t. -/
def target {Y : Type*} [MeasurableSpace Y] (μ : Measure X) (t : ℝ) (ρ : ℕ → X → ℝ) (pt : X → ℝ → Y) :
    Measure Y :=
  Measure.sum fun j : ℕ => ∑ k ∈ Finset.Icc 1 j,
    (μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map fun x => pt x ((2*(k:ℝ) - j - 1) * t)

theorem strM_map {Y : Type*} [MeasurableSpace Y] (t : ℝ) (ρ : ℕ → X → ℝ) {pt : X → ℝ → Y}
    (hp : Measurable fun p : X × ℝ => pt p.1 p.2) :
    (strM μ t ρ).map (fun p => pt p.1 p.2) = target μ t ρ pt := by
  unfold strM target
  rw [Measure.map_sum hp.aemeasurable]
  congr 1
  funext j
  unfold rowM
  rw [Measure.map_finset_sum hp.aemeasurable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_map hp (meas_lift _)]
  rfl

end General

theorem ULine_abs (x u : ℝ) : ULine x |u| = ULine x u := by rw [ULine_eq, ULine_eq, sq_abs]

theorem line_A_cont : ContinuousOn (fun p : ℝ × ℝ => aLine p.2 p.1) (univ ×ˢ Ioi 0) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2) (univ ×ˢ Ioi 0) := continuous_snd.continuousOn
  have h2 : ContinuousOn (fun p : ℝ × ℝ => π * (p.1^2 + p.2^2)) (univ ×ˢ Ioi 0) :=
    Continuous.continuousOn (by fun_prop)
  have h3 : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0:ℝ), π * (p.1^2 + p.2^2) ≠ 0 := by
    intro p hp
    have h4 : 0 < p.2 := hp.2
    have h5 : 0 < p.1^2 + p.2^2 := by positivity
    exact (mul_pos Real.pi_pos h5).ne'
  exact h1.div h2 h3

theorem line_U_cont : ContinuousOn (fun p : ℝ × ℝ => ULine p.1 p.2) (univ ×ˢ Ioi 0) := by
  have e : (fun p : ℝ × ℝ => ULine p.1 p.2) = fun p => Real.log ((p.1^2 + p.2^2)/4) / 2 :=
    funext fun p => ULine_eq _ _
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1^2 + p.2^2)/4) (univ ×ˢ Ioi 0) :=
    Continuous.continuousOn (by fun_prop)
  rw [e]
  refine (h1.log fun p hp => ?_).div_const 2
  have h4 : 0 < p.2 := hp.2
  positivity

theorem lineJoint : lineHeights.Joint :=
  ⟨line_A_cont, fun {_} hY x => (aLine_pos hY x).le, line_U_cont⟩

theorem UCirc_abs (x : Circ) (u : ℝ) : UCirc x |u| = UCirc x u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change UCirc (x : Circ) |u| = UCirc (x : Circ) u
  rw [UCirc_coe, UCirc_coe, USin_eq, USin_eq, Real.cosh_abs]

/-- Continuity on Circ × (0,∞) may be checked on ℝ × (0,∞). -/
theorem circ_contOn {f : Circ × ℝ → ℝ} (h : ∀ p : ℝ × ℝ, 0 < p.2 →
    ContinuousAt (fun p : ℝ × ℝ => f ((p.1 : Circ), p.2)) p) : ContinuousOn f (univ ×ˢ Ioi 0) := by
  rintro ⟨x, u⟩ hp
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → Circ) (id : ℝ → ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  exact ((hq.continuousAt_comp_iff (g := f) (x := (x, u))).1 (h (x, u) hp.2)).continuousWithinAt

theorem circJoint {Δ : ℝ} (hΔ : 1 < Δ) : (circHeights Δ hΔ).Joint where
  A_cont := by
    refine circ_contOn (f := fun p => aCirc p.2 p.1) fun p hp => ?_
    have h1 : ContinuousAt (fun p : ℝ × ℝ => Real.sinh p.2) p := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℝ => 2 * π * (Real.cosh p.2 - Real.cos p.1)) p := by fun_prop
    have h3 : 2 * π * (Real.cosh p.2 - Real.cos p.1) ≠ 0 := by
      have := den_pos hp p.1
      positivity
    exact h1.div h2 h3
  A_nonneg := fun {Y} hY x => (aCirc_pos hY x).le
  U_cont := by
    refine circ_contOn (f := fun p => UCirc p.1 p.2) fun p hp => ?_
    have e : (fun p : ℝ × ℝ => UCirc (p.1 : Circ) p.2) =
        fun p => Real.log ((Real.cosh p.2 - Real.cos p.1) / 2) / 2 := funext fun p => by
      rw [UCirc_coe, USin_eq]
    have h1 : ContinuousAt (fun p : ℝ × ℝ => (Real.cosh p.2 - Real.cos p.1) / 2) p := by fun_prop
    rw [e]
    refine (h1.log ?_).div_const 2
    have := den_pos hp p.1
    positivity

#print axioms Densities.of_competitor
#print axioms lineJoint
#print axioms circJoint
end XXZ.AnnalsGibbs.TBA.Axis
