import Bridge.SixState

/-! Theorem 6.3(3). For the line, the compact part has |x| bounded
above and bounded away from 0. For the circle, omit neighbourhoods of
0, π and 2π in the chosen representatives. In both cases retain only
positive physical centres for open ends. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set
open scoped Real
set_option autoImplicit false

def CoversEnds (R : Regime) (e : Bdry) {ι : Type} (coord : ι → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : Set ℝ, IsCompact K ∧ K ⊆ R.inner e ∧
    ∀ x ∈ R.centres e, x ∉ K → ∃ i, |coord i x| ≤ δ

def rationalCoord : Fin 2 → ℝ → ℝ := ![id, fun x => x⁻¹]

def hyperbolicCoord : Fin 3 → ℝ → ℝ :=
  ![id, fun x => Real.exp (x/2), fun x => Real.exp (-(x/2))]

def circleCoord : Fin 3 → ℝ → ℝ := ![id, fun x => x - π, fun x => x - 2 * π]

theorem rationalCoord_injective (i : Fin 2) : Function.Injective (rationalCoord i) := by
  fin_cases i
  · exact Function.injective_id
  · exact inv_injective

theorem hyperbolicCoord_injective (i : Fin 3) : Function.Injective (hyperbolicCoord i) := by
  fin_cases i
  · exact Function.injective_id
  · intro x y h
    change Real.exp (x/2) = Real.exp (y/2) at h
    linarith [Real.exp_injective h]
  · intro x y h
    change Real.exp (-(x/2)) = Real.exp (-(y/2)) at h
    linarith [Real.exp_injective h]

theorem circleCoord_injective (i : Fin 3) : Function.Injective (circleCoord i) := by
  fin_cases i
  · exact Function.injective_id
  · exact fun _ _ h => sub_left_inj.mp h
  · exact fun _ _ h => sub_left_inj.mp h

private theorem coversEnds_line (R : Regime) (e : Bdry) (hp : R.p.re = 0)
    (hX : R.X = univ) (ho : R.Xo = Ioi 0) {ι : Type} (coord : ι → ℝ → ℝ)
    (i : ι) (h0 : ∀ x, coord i x = x)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ x, M ≤ |x| → ∃ k, |coord k x| ≤ δ) :
    CoversEnds R e coord := by
  intro δ hδ
  obtain ⟨M, hM⟩ := ht δ hδ
  have avoid (x : ℝ) (hx : x ≠ 0) (k : ℤ) : 2*x ≠ k * R.p.re := by
    rw [hp, mul_zero]
    exact mul_ne_zero two_ne_zero hx
  cases e with
  | periodic φ =>
    refine ⟨Icc (-M) (-δ) ∪ Icc δ M, isCompact_Icc.union isCompact_Icc, ?_, ?_⟩
    · intro x hx
      refine ⟨by rw [Regime.centres, hX]; exact mem_univ _, avoid x ?_⟩
      rcases hx with hx | hx
      · exact ne_of_lt (hx.2.trans_lt (neg_neg_of_pos hδ))
      · exact ne_of_gt (hδ.trans_le hx.1)
    · intro x _ hx
      by_cases h : |x| ≤ δ
      · exact ⟨i, by rw [h0]; exact h⟩
      apply hM
      by_contra! hsmall
      rw [abs_lt] at hsmall
      rcases lt_or_ge x 0 with hneg | hpos
      · rw [abs_of_neg hneg] at h
        exact hx (.inl ⟨hsmall.1.le, by linarith⟩)
      · rw [abs_of_nonneg hpos] at h
        exact hx (.inr ⟨(not_le.mp h).le, hsmall.2.le⟩)
  | opened gm gp rev =>
    refine ⟨Icc δ M, isCompact_Icc, ?_, ?_⟩
    · intro x hx
      have hx0 := hδ.trans_le hx.1
      exact ⟨by rw [Regime.centres, ho]; exact hx0, avoid x hx0.ne'⟩
    · intro x hx h
      rw [Regime.centres, ho, mem_Ioi] at hx
      rcases le_or_gt x δ with hle | hgt
      · exact ⟨i, by rw [h0, abs_of_pos hx]; exact hle⟩
      apply hM
      rw [abs_of_pos hx]
      exact (lt_of_not_ge fun h' => h ⟨hgt.le, h'⟩).le

theorem coversEnds_rational (e : Bdry) : CoversEnds rational e rationalCoord := by
  refine coversEnds_line _ _ rfl rfl rfl _ 0 (fun _ => rfl) ?_
  intro δ hδ
  refine ⟨δ⁻¹, fun x hx => ⟨1, ?_⟩⟩
  change |x⁻¹| ≤ δ
  rw [abs_inv]
  exact inv_le_of_inv_le₀ hδ hx

theorem coversEnds_hyperbolic (α : ℝ) (e : Bdry) :
    CoversEnds (hyperbolic α) e hyperbolicCoord := by
  have hp : (hyperbolic α).p.re = 0 := by
    change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0
    simp
  refine coversEnds_line _ _ hp rfl rfl _ 0 (fun _ => rfl) ?_
  intro δ hδ
  refine ⟨-2 * Real.log δ, ?_⟩
  intro x hx
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h] at hx
    refine ⟨1, ?_⟩
    change |Real.exp (x/2)| ≤ δ
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (show x/2 ≤ Real.log δ by linarith)).trans_eq (Real.exp_log hδ)
  · rw [abs_of_nonneg h] at hx
    refine ⟨2, ?_⟩
    change |Real.exp (-(x/2))| ≤ δ
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (show -(x/2) ≤ Real.log δ by linarith)).trans_eq (Real.exp_log hδ)

private theorem circle_avoid {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) (h1 : x ≠ π)
    (k : ℤ) : 2*x ≠ (k : ℝ) * (2 * π) := by
  intro h
  have he : x = k * π := by linarith
  have hpos : (0:ℝ) < k := by
    by_contra! hk
    linarith [mul_nonpos_of_nonpos_of_nonneg hk Real.pi_pos.le]
  have hlt : (k:ℝ) < 2 := by
    by_contra! hk
    linarith [mul_le_mul_of_nonneg_right hk Real.pi_pos.le]
  have hki : (0:ℤ) < k := by exact_mod_cast hpos
  have hki' : k < (2:ℤ) := by exact_mod_cast hlt
  rw [show k = 1 by omega, Int.cast_one, one_mul] at he
  exact h1 he

theorem coversEnds_trigonometric (Δ : ℝ) (e : Bdry) :
    CoversEnds (trigonometric Δ) e circleCoord := by
  intro δ hδ
  have hlow (x : ℝ) (hx : x ∈ Icc δ (π - δ)) : 0 < x ∧ x < π :=
    ⟨hδ.trans_le hx.1, by linarith [hx.2]⟩
  have hhigh (x : ℝ) (hx : x ∈ Icc (π + δ) (2*π - δ)) : π < x ∧ x < 2*π :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have lower {x : ℝ} (h0 : 0 < x) (hπ : x ≤ π) (hx : x ∉ Icc δ (π - δ)) :
      ∃ i, |circleCoord i x| ≤ δ := by
    rcases le_or_gt x δ with h | h
    · exact ⟨0, by change |x| ≤ δ; rwa [abs_of_pos h0]⟩
    · refine ⟨1, ?_⟩
      change |x - π| ≤ δ
      rw [abs_of_nonpos (sub_nonpos.mpr hπ)]
      have : π - δ < x := lt_of_not_ge fun h' => hx ⟨h.le, h'⟩
      linarith
  cases e with
  | periodic φ =>
    refine ⟨Icc δ (π - δ) ∪ Icc (π + δ) (2*π - δ),
      isCompact_Icc.union isCompact_Icc, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨ha, hb⟩ := hlow x hx
        have hc : x < 2 * π := by linarith
        exact ⟨⟨ha, hc.le⟩, circle_avoid ha hc hb.ne⟩
      · obtain ⟨ha, hb⟩ := hhigh x hx
        have hc := Real.pi_pos.trans ha
        exact ⟨⟨hc, hb.le⟩, circle_avoid hc hb ha.ne'⟩
    · intro x hx h
      change x ∈ Ioc 0 (2 * π) at hx
      rcases le_or_gt x π with hπ | hπ
      · exact lower hx.1 hπ (fun h' => h (.inl h'))
      rcases le_or_gt x (π+δ) with h1 | h1
      · refine ⟨1, ?_⟩
        change |x - π| ≤ δ
        rw [abs_of_pos (sub_pos.mpr hπ)]
        linarith
      · have h2 : 2*π - δ < x := lt_of_not_ge fun h' => h (.inr ⟨h1.le, h'⟩)
        refine ⟨2, ?_⟩
        change |x - 2 * π| ≤ δ
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith
  | opened gm gp rev =>
    refine ⟨Icc δ (π - δ), isCompact_Icc, ?_, ?_⟩
    · intro x hx
      obtain ⟨ha, hb⟩ := hlow x hx
      exact ⟨⟨ha, hb⟩, circle_avoid ha (by linarith) hb.ne⟩
    · exact fun _ hx => lower hx.1 hx.2.le

#print axioms rationalCoord_injective
#print axioms hyperbolicCoord_injective
#print axioms circleCoord_injective
#print axioms coversEnds_rational
#print axioms coversEnds_hyperbolic
#print axioms coversEnds_trigonometric
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
