import AnnalsGibbs.ClaudeTBARel
import AnnalsGibbs.ClaudeTBABareE

/-!
The modes of the root measure on the cylinder with a periodic imaginary part.  For a measure invariant under
complex conjugation, x + iθ ↦ x - iθ, and satisfying (5.3) for all rows of an infinite table,
sin(na) ∫ e^{inθ+iqx} dμ = -(-1)ⁿ Σ_j σ_j ρ̂_j(q) sin(nπA_j) for n ≠ 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth

variable {α : ℝ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} {I : ℕ → ℝ → ℝ → ℝ}

/-! ### Complex conjugation -/

/-- Complex conjugation x + iθ ↦ x - iθ.  The two ends Re w = ±∞ are fixed. -/
def reflCyl : Cyl → Cyl := Sum.map (fun p => (-p.1, p.2)) id

theorem meas_reflCyl : Measurable reflCyl :=
  measurable_fun_sum (measurable_inl.comp (measurable_fst.neg.prodMk measurable_snd)) measurable_inr

theorem mC_refl (hμ : μ.map reflCyl = μ) : (mC μ).map (fun p : Circ × ℝ => (-p.1, p.2)) = mC μ := by
  have hm : Measurable (fun p : Circ × ℝ => (-p.1, p.2)) := by fun_prop
  ext A hA
  rw [Measure.map_apply hm hA, mC, inl_emb.comap_apply, inl_emb.comap_apply]
  conv_rhs => rw [← hμ, Measure.map_apply meas_reflCyl (measurableSet_inl_image.2 hA)]
  congr 1
  ext p
  rcases p with p | b <;> simp [reflCyl]

theorem UCirc_neg (θ : Circ) (x : ℝ) : UCirc (-θ) x = UCirc θ x := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change UCirc (-(θ : Circ)) x = UCirc (θ : Circ) x
  rw [← AddCircle.coe_neg, UCirc_coe, UCirc_coe, USin_eq, USin_eq, Real.cos_neg]

theorem Ea_neg (a : ℝ) (θ : Circ) (x : ℝ) : Ea a (-θ, x) = -Ea a (θ, x) := by
  unfold Ea ell
  simp only
  rw [show -θ - (a : Circ) = -(θ + (a : Circ)) by abel, show -θ + (a : Circ) = -(θ - (a : Circ)) by abel, UCirc_neg, UCirc_neg]
  ring

theorem DD_neg (hμ : μ.map reflCyl = μ) (a : ℝ) (θ : Circ) (x : ℝ) : DD a (mC μ) (-θ, x) = -DD a (mC μ) (θ, x) := by
  have hm : Measurable (fun p : Circ × ℝ => (-p.1, p.2)) := by fun_prop
  unfold DD
  conv_lhs => rw [← mC_refl hμ]
  have hs : AEStronglyMeasurable (fun q : Circ × ℝ => Ea a ((-θ, x) - q)) ((mC μ).map fun p : Circ × ℝ => (-p.1, p.2)) :=
    ((Ea_meas a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [integral_map hm.aemeasurable hs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [← Ea_neg]
  congr 1
  refine Prod.ext ?_ rfl
  change -θ - -q.1 = -(θ - q.1)
  abel

/-! ### Integrals over the circle -/

theorem circ_half {F : Circ → ℂ} (hF : Integrable F) :
    ∫ θ, F θ = ∫ s in (0:ℝ)..π, (F ((π + s : ℝ) : Circ) + F (-((π + s : ℝ) : Circ))) := by
  have hπ := Real.pi_pos
  have h0 := (AddCircle.measurePreserving_mk (2*π) 0).integrable_comp_of_integrable hF
  rw [zero_add] at h0
  have h1 : IntervalIntegrable (fun t : ℝ => F (t : Circ)) volume 0 (2*π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]; exact h0
  have i1 : IntervalIntegrable (fun t : ℝ => F (t : Circ)) volume 0 π :=
    h1.mono_set (by rw [uIcc_of_le hπ.le, uIcc_of_le (by positivity)]; exact Icc_subset_Icc_right (by linarith))
  have i2 : IntervalIntegrable (fun t : ℝ => F (t : Circ)) volume π (2*π) :=
    h1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by positivity)]; exact Icc_subset_Icc_left hπ.le)
  have h2 := AddCircle.intervalIntegral_preimage (2*π) 0 F
  rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals i1 i2] at h2
  have h3 := intervalIntegral.integral_comp_sub_left (fun t : ℝ => F (t : Circ)) π (a := 0) (b := π)
  have h4 := intervalIntegral.integral_comp_add_left (fun t : ℝ => F (t : Circ)) π (a := 0) (b := π)
  rw [sub_self, sub_zero] at h3
  rw [add_zero, ← two_mul] at h4
  have j1 : IntervalIntegrable (fun s : ℝ => F ((π - s : ℝ) : Circ)) volume 0 π := by
    have := i1.comp_sub_left π
    rw [sub_self, sub_zero] at this
    exact this.symm
  have j2 : IntervalIntegrable (fun s : ℝ => F ((π + s : ℝ) : Circ)) volume 0 π := by
    have := i2.comp_add_left π
    rw [sub_self, show 2*π - π = π by ring] at this
    exact this
  rw [← h2, ← h3, ← h4, add_comm, ← intervalIntegral.integral_add j2 j1]
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  congr 2
  rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨1, by rw [zsmul_eq_mul]; push_cast; ring⟩

theorem ae_of_circ {P : Circ → Prop} (h : ∀ᵐ θ : Circ, P θ) : ∀ᵐ s : ℝ, s ∈ Ioo 0 π → P ((π + s : ℝ) : Circ) := by
  have hπ := Real.pi_pos
  have h1 := (AddCircle.measurePreserving_mk (2*π) π).quasiMeasurePreserving.ae h
  rw [ae_restrict_iff' measurableSet_Ioc] at h1
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) π).quasiMeasurePreserving.ae h1] with s hs h2
  exact hs ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- The transform in x of V(θ-a,x) - V(θ+a,x) at almost every phase θ = π + s. -/
theorem off_transform [IsFiniteMeasure μ] (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ)
    (hD : ∀ r, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r) :
    ∀ᵐ s : ℝ, s ∈ Ioo 0 π → ∀ q : ℝ, q ≠ 0 →
      ft (fun x => DD (π*α) (mC μ) (((π + s : ℝ) : Circ), x)) q = ((π / q : ℝ) : ℂ) * gS α T ρ τ q s := by
  have h1 := ae_of_circ (Measure.ae_ae_of_ae_prod (VC_diff μ (π*α)))
  have h2 := ae_of_circ (DD_tr (π*α) (mC μ)).1.prod_right_ae
  have h3 : ∀ᵐ s : ℝ, ∀ r : ℕ, s ≠ π * (row α (r+1)).A := ae_all_iff.2 fun r => Measure.ae_ne volume _
  have h4 := off_eq hL fun r h1 _ => hD r h1
  rw [Measure.volume_eq_prod] at h4
  have h5 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h4)
  filter_upwards [h1, h2, h3, h5] with s a1 a2 a3 a5 hs q hq
  obtain ⟨r, b1, b2⟩ := exists_row hL hs.1 hs.2 a3
  rw [← C.comb_tail hL q b1 b2]
  refine off_ft hL (fun r h1 _ => hD r h1) le_top b1 b2 (a2 hs) ?_ hq
  filter_upwards [a1 hs, a5] with x c1 c2
  have c3 := c2 r le_top b1 b2
  simp only [Prod.swap_prod_mk] at c3
  rw [← c3, ← c1]
  congr 2
  · unfold VP
    congr 1
    change ((π + s : ℝ) : Circ) - ((π*α : ℝ) : Circ) = _
    rw [← AddCircle.coe_sub]
    congr 1
    change π + s - π*α = π + (s - π*α)
    ring
  · unfold VP
    congr 1
    change ((π + s : ℝ) : Circ) + ((π*α : ℝ) : Circ) = _
    rw [← AddCircle.coe_add]
    congr 1
    change π + s + π*α = π + (s + π*α)
    ring

/-- The modes n ≠ 0, q ≠ 0 of the root measure. -/
theorem modes [IsFiniteMeasure μ] (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ)
    (hD : ∀ r, 1 ≤ r → DRow α (Plane.holes ⊤ T ρ τ) μ r) (hμ : μ.map reflCyl = μ) {n : ℤ} (hn : n ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    (Real.sin (n * (π*α)) : ℂ) * ∫ p, circChars.wave n q p ∂(mC μ) = -(Real.cos (n * π) : ℂ) *
      ∑' j : ℕ, (((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) q := by
  have hπ := Real.pi_pos
  obtain ⟨i0, h0⟩ := DD_tr (π*α) (mC μ)
  have h1 := h0 n hn q
  have hw : Integrable (fun p => circChars.wave n q p * (DD (π*α) (mC μ) p : ℂ)) ((volume : Measure Circ).prod (volume : Measure ℝ)) := by
    refine i0.ofReal.bdd_mul (c := 1) (circChars.continuous_wave n q).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    exact (circChars.norm_wave n q p).le
  set f : Circ → ℂ := fun θ => ft (fun x => DD (π*α) (mC μ) (θ, x)) q with hf
  have h2 : ∀ θ : Circ, ∫ x : ℝ, circChars.wave n q (θ, x) * (DD (π*α) (mC μ) (θ, x) : ℂ) = ek n θ * f θ := by
    intro θ
    rw [hf]
    unfold ft
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ek n θ * Complex.exp (q * x * Complex.I) * _ = _
    ring
  have i2 := hw.integral_prod_left
  rw [integral_prod _ hw] at h1
  simp only [h2] at h1 i2
  have h3 : ∀ θ, f (-θ) = -f θ := by
    intro θ
    rw [hf]
    simp only
    unfold ft
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [DD_neg hμ]; push_cast; ring
  rw [circ_half i2] at h1
  obtain ⟨i3, S, hS, h4⟩ := C.gS_sine hL n hq
  have h5 : ∫ s in (0:ℝ)..π, (ek n ((π + s : ℝ) : Circ) * f ((π + s : ℝ) : Circ) + ek n (-((π + s : ℝ) : Circ)) * f (-((π + s : ℝ) : Circ))) =
      ∫ s in (0:ℝ)..π, (2 * Complex.I * (Real.cos (n * π) : ℂ) * ((π / q : ℝ) : ℂ)) * ((Real.sin (n * s) : ℂ) * gS α T ρ τ q s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [off_transform hL C hD, Measure.ae_ne volume π] with s h6 h7 h8
    rw [uIoc_of_le hπ.le] at h8
    have h9 := h6 ⟨h8.1, lt_of_le_of_ne h8.2 h7⟩ q hq
    rw [h3, show f ((π + s : ℝ) : Circ) = ((π / q : ℝ) : ℂ) * gS α T ρ τ q s from h9]
    have h10 := ek_neg_coe n (π + s)
    have h11 : Real.sin (n * (π + s)) = Real.cos (n * π) * Real.sin (n * s) := by
      rw [mul_add, Real.sin_add, Real.sin_int_mul_pi]; ring
    rw [h11] at h10
    have h12 : ek n ((π + s : ℝ) : Circ) = ek n (-((π + s : ℝ) : Circ)) + 2 * ((Real.cos (n * π) * Real.sin (n * s) : ℝ) : ℂ) * Complex.I := by
      rw [← h10]; ring
    rw [h12]; push_cast; ring
  rw [h5, intervalIntegral.integral_const_mul, h4] at h1
  rw [hS.tsum_eq]
  have hn2 : ((n:ℝ)^2 + q^2) ≠ 0 := by positivity
  have hn3 : (((n:ℝ)^2 + q^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn2
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  have hπ' : (π:ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have h6 : (4 * π * Complex.I / (((n:ℝ)^2 + q^2 : ℝ) : ℂ)) * ((Real.sin (n * (π*α)) : ℂ) * ∫ p, circChars.wave n q p ∂(mC μ)) =
      (4 * π * Complex.I / (((n:ℝ)^2 + q^2 : ℝ) : ℂ)) * (-(Real.cos (n * π) : ℂ) * S) := by
    have e1 : (4 * π * Complex.I / (((n:ℝ)^2 + q^2 : ℝ) : ℂ)) * ((Real.sin (n * (π*α)) : ℂ) * ∫ p, circChars.wave n q p ∂(mC μ)) =
        -(-(4 * π * Real.sin (n * (π*α)) / ((n:ℝ)^2 + q^2) : ℝ) * Complex.I * ∫ p, circChars.wave n q p ∂(mC μ)) := by
      push_cast; ring
    rw [e1, ← h1]
    push_cast
    push_cast at hn3
    field_simp
    ring
  refine mul_left_cancel₀ ?_ h6
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ') Complex.I_ne_zero) hn3

#print axioms circ_half
#print axioms off_transform
#print axioms modes
end XXZ.AnnalsGibbs.TBA.Ang
end
