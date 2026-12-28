import Original56.LineData
import AnnalsGibbs.ClaudeTBAGapC22

/-!
Determination of the line measures at irrational angles by the differences along the orbits (13_matching.tex:93-102).

m is a finite measure on heights and centres that satisfies `Jumps`, that is (5.29) at the exits, its reflection and the equality
of the lines where the comparison in (5.28) is unchanged.  Δ_θ = m_θ - m_θ^str = `lineD m (strS α ρ τ) θ` is a signed measure
on ℝ.  Here 0 < α ≤ 1/2; the lists for 1/2 < α < 1 are those of 1-α (01_statement.tex:103-106).
The statements of l. 90-93 on the first closer edges are `Ang.closer_bounded` and `Ang.exits_finite`; the sum over the orbit
does not need them.

* `step_irr`: m_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = m_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx at every edge ϑ ≠ π, as for the strings.
* `diff_step`: Δ_{ϑ-a} = Δ_{ϑ+a} for ϑ ≠ π (l. 95-97).
* `diff_sum_le`, `diff_sum`: the sum of the total variations of Δ along an orbit is at most ν + Σ_j u_j ∫ρ_j = 2ν (l. 97-101).
* `lines_irr`: Δ is constant on an infinite tail of every orbit, hence zero (l. 102).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Species
open Axis (Cyl mC)

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {m : Measure (Circ × ℝ)}

/-! ### The difference at one edge -/

/-- At an edge without exit and entrance the comparison is unchanged and the lines agree. -/
theorem step_flat (hL : IsLen α Λ) (h : Jumps α Λ ρ m) (τ : ℝ → ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) {s : ℝ}
    (h3 : π * (row α r).A < s) (h4 : s < π * ((row α r).A + (row α r).c)) :
    lineM m (((π + s : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-((π + s : ℝ) : Circ)) =
      lineM m (((π + s : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ ((π + s : ℝ) : Circ) := by
  have x1 : exitM α Λ ρ τ ((π + s : ℝ) : Circ) = 0 := exitM_zero ρ τ fun i hi h =>
    no_exit hL h1 h2 h3 h4 hi (Or.inl rfl) (by rw [one_mul]; exact h)
  have x2 : exitM α Λ ρ τ (-((π + s : ℝ) : Circ)) = 0 := exitM_zero ρ τ fun i hi h =>
    no_exit hL h1 h2 h3 h4 hi (Or.inr rfl) (by rw [neg_one_mul, AddCircle.coe_neg, h, neg_neg])
  rw [x1, x2, add_zero, add_zero, ← AddCircle.coe_sub, ← AddCircle.coe_add, add_sub_assoc, add_assoc]
  exact h.flat r h1 h2 s h3 h4

/-- At the offset πA_r of a type r with a successor the edge is the exit or the entrance of r, and (5.29) applies. -/
theorem step_row (hL : IsLen α Λ) (h : Jumps α Λ ρ m) (τ : ℝ → ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ) :
    lineM m (((π + π * (row α r).A : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-((π + π * (row α r).A : ℝ) : Circ)) =
      lineM m (((π + π * (row α r).A : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ ((π + π * (row α r).A : ℝ) : Circ) := by
  have j1 := h.exit r h1 h2
  have j2 := h.entrance h1 h2
  obtain ⟨x1, x2⟩ := exitM_row hL ρ τ h1 h2
  have e0 : exitH α (.U r) = π * (1 - (row α r).σ * (row α r).A) := rfl
  have e1 : tU α r = exitH α (.U r) := rfl
  rw [AddCircle.coe_sub, AddCircle.coe_add, e1] at j1 j2
  rw [AddCircle.coe_neg] at j2
  rcases Plane.sg_cases α r with hσ | hσ
  · have e : ((π + π * (row α r).A : ℝ) : Circ) = -((exitH α (.U r) : ℝ) : Circ) := by
      rw [← AddCircle.coe_neg, e0, hσ]
      exact coe_eq 1 (by push_cast; ring)
    rw [e, neg_neg, x1, x2, add_zero]
    exact j2.symm
  · have e : ((π + π * (row α r).A : ℝ) : Circ) = ((exitH α (.U r) : ℝ) : Circ) := by
      rw [e0, hσ]; congr 1; ring
    rw [e, x1, x2, add_zero]
    exact j1

/-- At the edge 0 the two lines are reflections of each other. -/
theorem step_zero (hL : IsLen α Λ) (h : Jumps α Λ ρ m) (τ : ℝ → ℝ) :
    lineM m (((π + π : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-((π + π : ℝ) : Circ)) =
      lineM m (((π + π : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ ((π + π : ℝ) : Circ) := by
  have e : ((π + π : ℝ) : Circ) = 0 := by
    rw [show (0:Circ) = ((0:ℝ) : Circ) from rfl]
    exact coe_eq 1 (by push_cast; ring)
  have h2 : exitM α Λ ρ τ 0 = 0 := exitM_zero ρ τ fun i hi => (exit_ne hL hi).1
  rw [e, neg_zero, h2, zero_sub, zero_add, h.refl]

/-- The equation at the edge ϑ from the equation at -ϑ, by reflection. -/
theorem step_neg (h : Jumps α Λ ρ m) {ϑ : Circ}
    (h1 : lineM m (-ϑ - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (- -ϑ) = lineM m (-ϑ + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-ϑ)) :
    lineM m (ϑ - ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ (-ϑ) = lineM m (ϑ + ((π*α : ℝ) : Circ)) + exitM α Λ ρ τ ϑ := by
  rw [neg_neg, show -ϑ - ((π*α : ℝ) : Circ) = -(ϑ + ((π*α : ℝ) : Circ)) by abel,
    show -ϑ + ((π*α : ℝ) : Circ) = -(ϑ - ((π*α : ℝ) : Circ)) by abel, h.refl, h.refl] at h1
  exact h1.symm

theorem step_irr_pos (hL : IsLen α ⊤) (h : Jumps α ⊤ ρ m) (τ : ℝ → ℝ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ π) :
    lineM m (((π + s : ℝ) : Circ) - ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ (-((π + s : ℝ) : Circ)) =
      lineM m (((π + s : ℝ) : Circ) + ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ ((π + s : ℝ) : Circ) := by
  rcases h1.eq_or_lt with rfl | h1
  · exact step_zero hL h τ
  by_cases h2 : ∃ r : ℕ, s = π * (row α (r+1)).A
  · obtain ⟨r, rfl⟩ := h2
    exact step_row hL h τ (by omega) (ENat.natCast_lt_top _)
  · push Not at h2
    obtain ⟨r, h3, h4⟩ := Ang.exists_row hL h0 h1 h2
    exact step_flat hL h τ (by omega) le_top h3 h4

/-- **The differences of the line measures at irrational angles** (13_matching.tex:70-77,95-97): at every edge ϑ ≠ π,
m_{ϑ-a} + Σ_{-t_j=ϑ} ρ_j dx = m_{ϑ+a} + Σ_{t_j=ϑ} ρ_j dx. -/
theorem step_irr (hL : IsLen α ⊤) (h : Jumps α ⊤ ρ m) (τ : ℝ → ℝ) {ϑ : Circ} (hϑ : ϑ ≠ ((π : ℝ) : Circ)) :
    lineM m (ϑ - ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ (-ϑ) = lineM m (ϑ + ((π*α : ℝ) : Circ)) + exitM α ⊤ ρ τ ϑ := by
  have hπ := Real.pi_pos
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  change (t : Circ) ≠ _ at hϑ
  change lineM m ((t : Circ) - _) + exitM α ⊤ ρ τ (-(t : Circ)) = lineM m ((t : Circ) + _) + exitM α ⊤ ρ τ (t : Circ)
  obtain ⟨y, n, hy, e⟩ := exists_rep (t - π)
  have e1 : (t : Circ) = ((π + π * y : ℝ) : Circ) := coe_eq n (by linear_combination e)
  have hs : |π * y| ≤ π := by rw [abs_mul, abs_of_pos hπ]; nlinarith
  rw [abs_le] at hs
  rcases lt_trichotomy (π * y) 0 with h2 | h2 | h2
  · have h1 := step_irr_pos hL h τ (s := -(π * y)) (by linarith) (by linarith [hs.1])
    have e2 : ((π + -(π * y) : ℝ) : Circ) = -(t : Circ) := by
      rw [e1, ← AddCircle.coe_neg]; exact coe_eq 1 (by push_cast; ring)
    rw [e2] at h1
    exact step_neg h h1
  · exact absurd (by rw [e1, h2, add_zero]) hϑ
  · rw [e1]
    exact step_irr_pos hL h τ h2 hs.2

/-! ### The signed measures Δ_θ -/

/-- Two measures with the same differences at ϑ: Δ_{ϑ-a} = Δ_{ϑ+a}. -/
theorem diff_of_step {m m' : Measure (Circ × ℝ)} [IsFiniteMeasure m] [IsFiniteMeasure m'] {E F : Measure ℝ} [IsFiniteMeasure E]
    [IsFiniteMeasure F] {θ θ' : Circ} (h1 : lineM m θ + E = lineM m θ' + F) (h2 : lineM m' θ + E = lineM m' θ' + F) :
    lineD m m' θ = lineD m m' θ' := by
  have h3 := Measure.toSignedMeasure_congr h1
  have h4 := Measure.toSignedMeasure_congr h2
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at h3 h4
  have h5 := sub_eq_sub_iff_add_eq_add.2 (h3.trans (add_comm _ _))
  have h6 := sub_eq_sub_iff_add_eq_add.2 (h4.trans (add_comm _ _))
  unfold lineD
  rw [sub_eq_sub_iff_add_eq_add]
  exact (sub_eq_sub_iff_add_eq_add.1 (h5.trans h6.symm)).trans (add_comm _ _)

section Irr
variable (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ)
include hL C

/-- **Δ_{ϑ-a} = Δ_{ϑ+a} at every edge ϑ ≠ π** (13_matching.tex:95-97). -/
theorem diff_step [IsFiniteMeasure m] [IsFiniteMeasure (strS α ρ τ)] (h : Jumps α ⊤ ρ m) {ϑ : Circ}
    (hϑ : ϑ ≠ ((π : ℝ) : Circ)) :
    lineD m (strS α ρ τ) (ϑ - ((π*α : ℝ) : Circ)) = lineD m (strS α ρ τ) (ϑ + ((π*α : ℝ) : Circ)) := by
  have f1 := exitM_fin hL C ϑ
  have f2 := exitM_fin hL C (-ϑ)
  exact diff_of_step (step_irr hL h τ hϑ) (str_step α ⊤ ρ τ ϑ)

/-- The vertices of an orbit are distinct, so Σ_k ‖Δ_{θ+2ka}‖_TV is at most the mass of m plus Σ_j u_j ∫ρ_j. -/
theorem diff_sum_le (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] [IsFiniteMeasure (strS α ρ τ)] (θ : Circ) :
    ∑' k : ℤ, (lineD m (strS α ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ))).totalVariation univ ≤
      m univ + ENNReal.ofReal (nuS α ⊤ ρ τ) := by
  refine (lineD_sum _ _ (orbit_inj hL θ)).trans (add_le_add le_rfl (le_of_eq ?_))
  have := target_fin hL C
  rw [← target_real hL C, ofReal_measureReal]
  unfold strS
  rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]

/-- **The sum of the total variations along an orbit is at most 2ν** (13_matching.tex:97-101), if m has mass at most ν and
Σ_j u_j ∫ρ_j = ν. -/
theorem diff_sum [IsFiniteMeasure m] [IsFiniteMeasure (strS α ρ τ)] {ν : ℝ} (hm : m.real univ ≤ ν) (hν : nuS α ⊤ ρ τ = ν)
    (θ : Circ) :
    ∑' k : ℤ, (lineD m (strS α ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ))).totalVariation univ ≤ ENNReal.ofReal (2 * ν) := by
  have h0 : 0 ≤ ν := measureReal_nonneg.trans hm
  refine (diff_sum_le hL C m θ).trans ?_
  have h1 := ENNReal.ofReal_le_ofReal hm
  rw [ofReal_measureReal] at h1
  rw [hν, two_mul ν, ENNReal.ofReal_add h0 h0]
  exact add_le_add h1 le_rfl

/-- **The line measures at irrational angles** (13_matching.tex:93-102): a finite measure that satisfies (5.29), its
reflection and the equalities of `Jumps` has at every height θ the restriction Σ_{θ_{j,k}=θ} ρ_j dx.  Between the edge π and
infinity Δ does not change along the orbit of θ, and the sum of the total variations is finite. -/
theorem lines_irr [IsFiniteMeasure m] (h : Jumps α ⊤ ρ m) (θ : Circ) : lineM m θ = lineM (strS α ρ τ) θ := by
  have := strS_fin hL C
  refine lineD_zero ?_
  obtain ⟨D, hD0⟩ : ∃ D : ℤ → SignedMeasure ℝ, D = fun k : ℤ =>
    lineD m (strS α ρ τ) (θ + ((k * (2 * (π*α)) : ℝ) : Circ)) := ⟨_, rfl⟩
  have z : D 0 = lineD m (strS α ρ τ) θ := by rw [hD0]; simp
  have step : ∀ k : ℤ, θ + (((2 * k + 1) * (π*α) : ℝ) : Circ) ≠ ((π : ℝ) : Circ) → D k = D (k+1) := fun k hk => by
    have h' := diff_step hL C h hk
    rw [add_sub_assoc, add_assoc, ← AddCircle.coe_sub, ← AddCircle.coe_add] at h'
    rw [hD0]
    beta_reduce
    rw [show ((k:ℝ) * (2 * (π*α))) = (2 * k + 1) * (π*α) - π*α by ring,
      show (((k + 1 : ℤ) : ℝ) * (2 * (π*α))) = (2 * k + 1) * (π*α) + π*α by push_cast; ring]
    exact h'
  -- one of the two tails does not meet the edge π
  have tail : ∃ f : ℕ → ℤ, Function.Injective f ∧ ∀ n : ℕ, D (f n) = D 0 := by
    by_cases hn : ∃ n₀ : ℕ, θ + (((2 * ((n₀ : ℤ) : ℝ) + 1) * (π*α) : ℝ) : Circ) = ((π : ℝ) : Circ)
    · obtain ⟨n₀, h0⟩ := hn
      refine ⟨fun n => -(n:ℤ), fun a b hab => by simpa using hab, fun n => ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih]
        have h1 := step (-((n+1 : ℕ) : ℤ)) fun h2 => by
          have h3 := orbit_inj hL θ (a₁ := (n : ℤ) + n₀ + 1) (a₂ := 0) (by
            beta_reduce
            have h4 := h2.trans h0.symm
            have h5 := add_left_cancel h4
            obtain ⟨l, hl⟩ := coe_iff.1 h5
            congr 1
            refine coe_eq (-l) ?_
            push_cast at hl ⊢
            linear_combination -hl)
          omega
        rw [h1]
        congr 1
        push_cast; ring
    · push Not at hn
      refine ⟨fun n => (n:ℤ), fun a b hab => by simpa using hab, fun n => ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, step n (hn n)]
        push_cast; rfl
  obtain ⟨f, hf, ht⟩ := tail
  have h1 : ∑' n : ℕ, (D (f n)).totalVariation univ ≤ ∑' k : ℤ, (D k).totalVariation univ :=
    tsum_comp_le_tsum_of_injective hf fun k : ℤ => (D k).totalVariation univ
  have h2 : ∑' k : ℤ, (D k).totalVariation univ < ⊤ := by
    rw [hD0]
    exact (diff_sum_le hL C m θ).trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩)
  have h3 : (D 0).totalVariation univ = 0 := by
    by_contra h4
    have h5 := h1.trans_lt h2
    simp only [ht] at h5
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h4] at h5
    exact lt_irrefl _ h5
  rw [← z]
  exact VectorMeasure.ext fun s _ => SignedMeasure.null_of_totalVariation_zero _ (measure_mono_null (subset_univ s) h3)

end Irr

#print axioms step_irr
#print axioms diff_step
#print axioms diff_sum
#print axioms lines_irr

end XXZ.AnnalsGibbs.TBA.Original
end
