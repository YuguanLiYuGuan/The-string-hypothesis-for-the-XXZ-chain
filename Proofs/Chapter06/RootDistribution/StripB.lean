import Original56.StripA
import AnnalsGibbs.ClaudeTBALineM

/-!
Line measures from the distributional Laplacian for Δ < 1 (13_matching.tex:1-38).

For Δ < 1 the height is the variable on the circle, V(x+iθ) = `VC μ θ x`, and μ_θ = `lineM (mC μ) θ` is the restriction of μ to
the height θ.  `lowP m ϑ` is the measure m in the coordinates (x, y), θ = ϑ + y with -π < y ≤ π; its lines are those of m
(`lowP_line`).

* `strip_plane`: if V(x+i(ϑ₁+y)) - V(x+i(ϑ₂+y)) is almost everywhere for |y| < r ≤ π a function with a kink of size 2πh at y = 0,
  then μ_{ϑ₁} = μ_{ϑ₂} + h dx and μ_{ϑ₁+y} = μ_{ϑ₂+y} for 0 < |y| < r.
* `strip_single`: the same for one height, V(x+i(ϑ+y)) = f + c: μ_ϑ = h dx and μ_{ϑ+y} = 0 for 0 < |y| < r.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Lim Ang LogQuad
open scoped LogQuad

/-! ### Angles -/

/-- The representative in (-π, π] of an angle. -/
def ang (θ : Circ) : ℝ := (AddCircle.equivIoc (2*π) (-π) θ : ℝ)

theorem ang_coe (θ : Circ) : ((ang θ : ℝ) : Circ) = θ := AddCircle.coe_equivIoc

theorem ang_mem (θ : Circ) : -π < ang θ ∧ ang θ ≤ π := by
  have h := (AddCircle.equivIoc (2*π) (-π) θ).2
  exact ⟨h.1, h.2.trans (by linarith)⟩

theorem ang_meas : Measurable ang := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2*π) (-π)).measurable

theorem ang_eq {y : ℝ} (h1 : -π < y) (h2 : y ≤ π) : ang (y : Circ) = y :=
  AddCircle.equivIoc_coe_of_mem (p := 2*π) (a := -π) (y := y) ⟨h1, by linarith⟩

/-- A function with support in (-π, π) and its periodization. -/
theorem periodize_ang {η : ℝ → ℝ} {ρ : ℝ} (hρ : ρ < π) (h : ∀ y, ρ < |y| → η y = 0) (θ : Circ) : periodize η θ = η (ang θ) := by
  conv_lhs => rw [← ang_coe θ]
  rw [periodize_coe]
  obtain ⟨h1, h2⟩ := ang_mem θ
  have e : η (ang θ) = η (ang θ + ((0:ℤ):ℝ) * (2 * π)) := by simp
  rw [e]
  refine tsum_eq_single 0 fun k hk => h _ ?_
  have h3 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h4 : |(k:ℝ) * (2 * π)| = |(k:ℝ)| * (2 * π) := by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have h5 := abs_sub_abs_le_abs_sub ((k:ℝ) * (2 * π)) (-ang θ)
  rw [sub_neg_eq_add, abs_neg, h4, add_comm] at h5
  have h6 : |ang θ| ≤ π := abs_le.2 ⟨h1.le, h2⟩
  nlinarith [Real.pi_pos]

/-! ### The coordinates near a height -/

/-- A measure on the cylinder in the coordinates x and y = θ - ϑ, -π < y ≤ π. -/
def lowP (m : Measure (Circ × ℝ)) (ϑ : ℝ) : Measure (ℝ × ℝ) := m.map fun p => (p.2, ang (p.1 - (ϑ : Circ)))

theorem lowP_meas (ϑ : ℝ) : Measurable fun p : Circ × ℝ => (p.2, ang (p.1 - (ϑ : Circ))) :=
  measurable_snd.prodMk (ang_meas.comp (measurable_fst.sub_const _))

instance (m : Measure (Circ × ℝ)) [IsFiniteMeasure m] (ϑ : ℝ) : IsFiniteMeasure (lowP m ϑ) := by unfold lowP; infer_instance

theorem lowP_line (m : Measure (Circ × ℝ)) (ϑ : ℝ) {y : ℝ} (h1 : -π < y) (h2 : y ≤ π) :
    lineX (lowP m ϑ) y = lineM m ((ϑ + y : ℝ) : Circ) := by
  ext A hA
  rw [lineX_apply _ _ hA, lowP, Measure.map_apply (lowP_meas ϑ) ((measurable_fst hA).inter (meas_height y)), lineM,
    Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
  congr 1; ext p
  have : ang (p.1 - (ϑ : Circ)) = y ↔ p.1 = ((ϑ + y : ℝ) : Circ) := by
    constructor
    · intro h
      rw [AddCircle.coe_add, ← h, ang_coe]; abel
    · intro h
      rw [h, AddCircle.coe_add, add_sub_cancel_left, ang_eq h1 h2]
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, this]

/-! ### The potential -/

/-- The Laplacian is invariant under the exchange of the coordinates. -/
theorem lap_swap (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : lap (fun q : ℝ × ℝ => g (q.2, q.1)) q = lap g (q.2, q.1) := by
  have h : ∀ (f : ℝ × ℝ → ℝ) (q v : ℝ × ℝ),
      fderiv ℝ (fun q : ℝ × ℝ => f (q.2, q.1)) q v = fderiv ℝ f (q.2, q.1) (v.2, v.1) := fun f q v =>
    congrArg (fun L => L v) ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).comp_right_fderiv (f := f) (x := q))
  have k1 := h (fun p => fderiv ℝ g p (0, 1)) q (1, 0)
  have k2 := h (fun p => fderiv ℝ g p (1, 0)) q (0, 1)
  unfold lap
  simp only [h g]
  rw [k1, k2, add_comm]

/-- ΔV = 2πμ for V(x+iθ), x on the line and θ on the covering line of the circle. -/
theorem source_plane (μ : Measure Cyl) [IsFiniteMeasure μ] : Source (fun q => VC μ (q.2 : Circ) q.1)
    fun g => ∫ c : Cyl, Sum.elim (pz fun q => g (q.2, q.1)) (fun _ => 0) c ∂μ where
  int := fun φ hφ hc => by
    have h1 := (Grad.unif_kC.cover.fubini (hφ.comp continuous_swap) (hc.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)) μ).1
    exact h1.swap
  lap := fun g hg hc => by
    have hs : ContDiff ℝ 2 fun q : ℝ × ℝ => g (q.2, q.1) := hg.comp (contDiff_snd.prodMk contDiff_fst)
    rw [← (lap_circ μ hs (hc.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))).2]
    have h1 := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      fun q : ℝ × ℝ => VC μ (q.1 : Circ) q.2 * lap (fun q : ℝ × ℝ => g (q.2, q.1)) q
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_)) h1
    show VC μ (q.2 : Circ) q.1 * lap g q = VC μ (q.2 : Circ) q.1 * lap (fun q : ℝ × ℝ => g (q.2, q.1)) (q.2, q.1)
    rw [lap_swap]

/-- The strip lemma for two measures on the cylinder. -/
theorem strip_two (μ₁ μ₂ : Measure Cyl) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {ϑ₁ ϑ₂ r : ℝ} (hr : 0 < r) (hπ : r ≤ π)
    {f : ℂ → ℝ} {h : ℝ → ℝ} (K : Kink r f h) (hh : Integrable h) (h0 : ∀ᵐ x, 0 ≤ h x)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → VC μ₁ ((ϑ₁ + q.2 : ℝ) : Circ) q.1 - VC μ₂ ((ϑ₂ + q.2 : ℝ) : Circ) q.1 = f (pt q.1 q.2)) :
    (lowP (mC μ₁) ϑ₁).restrict (univ ×ˢ Ioo (-r) r) = (lowP (mC μ₂) ϑ₂).restrict (univ ×ˢ Ioo (-r) r) +
      (volume.withDensity fun x => ENNReal.ofReal (h x)).map fun x => (x, (0:ℝ)) := by
  refine lines_of_tests tests_bdd (fun α β _ _ hab => ext_line fun a ha hac => hab a ⟨ha, hac⟩) hh h0 hr
    fun a ha η hη _ hs => ?_
  have key := strip_core (source_plane μ₁) (source_plane μ₂) hr K hV ha.1 ha.2 hη hs
  obtain ⟨ρ, hρr, hρ⟩ := hs
  have e : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ] (ϑ : ℝ), ∫ p, a p.1 * η p.2 ∂(lowP (mC μ) ϑ) =
      ∫ c : Cyl, Sum.elim (pz fun q => a q.2 * η (q.1 - ϑ)) (fun _ => 0) c ∂μ := fun μ _ ϑ => by
    have c1 : Continuous fun p : ℝ × ℝ => a p.1 * η p.2 :=
      (ha.1.continuous.comp continuous_fst).mul (hη.continuous.comp continuous_snd)
    have sη : ContDiff ℝ 2 fun u => η (u - ϑ) := hη.comp (contDiff_id.sub contDiff_const)
    have cη : HasCompactSupport fun u => η (u - ϑ) := (supp_of_far hρ).comp_homeomorph (Homeomorph.subRight ϑ)
    have sg : ContDiff ℝ 2 fun q : ℝ × ℝ => a q.2 * η (q.1 - ϑ) := (ha.1.comp contDiff_snd).mul (sη.comp contDiff_fst)
    have cg : HasCompactSupport fun q : ℝ × ℝ => a q.2 * η (q.1 - ϑ) :=
      (prod_supp ha.2 cη).comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
    have hi := (lap_circ μ sg cg).1
    have hp : ∀ p : Circ × ℝ, pz (fun q => a q.2 * η (q.1 - ϑ)) p = a p.2 * η (ang (p.1 - (ϑ : Circ))) := fun p => by
      obtain ⟨θ, x⟩ := p
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      show pz (fun q => a q.2 * η (q.1 - ϑ)) ((t : Circ), x) = a x * η (ang ((t : Circ) - (ϑ : Circ)))
      rw [← periodize_ang (hρr.trans_le hπ) hρ, ← AddCircle.coe_sub, pz_coe, periodize_coe, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      show a x * η (t + k * (2 * π) - ϑ) = a x * η (t - ϑ + k * (2 * π))
      congr 2; ring
    have hj : Integrable (fun p : Circ × ℝ => Sum.elim (pz fun q => a q.2 * η (q.1 - ϑ)) (fun _ => 0) (Sum.inl p : Cyl))
        (mC μ) := by
      refine (inl_emb.integrable_map_iff (f := Sum.inl) (g := Sum.elim (pz fun q => a q.2 * η (q.1 - ϑ)) fun _ => 0)).1 ?_
      refine hi.mono_measure ?_
      rw [mC, inl_emb.map_comap]
      exact Measure.restrict_le_self
    rw [(cyl_integral hj).2]
    simp only [Sum.elim_inr, mul_zero, add_zero, Sum.elim_inl]
    rw [lowP, integral_map (lowP_meas ϑ).aemeasurable c1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => (hp p).symm)
  rw [e, e]
  simpa [mul_comm] using key

/-- **Δ < 1**: the line measures from the distributional Laplacian of V(x+i(ϑ₁+y)) - V(x+i(ϑ₂+y)). -/
theorem strip_plane (μ : Measure Cyl) [IsFiniteMeasure μ] {ϑ₁ ϑ₂ r : ℝ} (hr : 0 < r) (hπ : r ≤ π) {f : ℂ → ℝ} {h : ℝ → ℝ}
    (K : Kink r f h) (hh : Integrable h) (h0 : ∀ᵐ x, 0 ≤ h x)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → VC μ ((ϑ₁ + q.2 : ℝ) : Circ) q.1 - VC μ ((ϑ₂ + q.2 : ℝ) : Circ) q.1 = f (pt q.1 q.2)) :
    lineM (mC μ) (ϑ₁ : Circ) = lineM (mC μ) (ϑ₂ : Circ) + Plane.dens h ∧
      ∀ y, |y| < r → y ≠ 0 → lineM (mC μ) ((ϑ₁ + y : ℝ) : Circ) = lineM (mC μ) ((ϑ₂ + y : ℝ) : Circ) := by
  obtain ⟨h1, h2⟩ := lines_of_strip hr (strip_two μ μ hr hπ K hh h0 hV)
  have hp := Real.pi_pos
  rw [lowP_line _ _ (by linarith) hp.le, lowP_line _ _ (by linarith) hp.le, add_zero, add_zero] at h1
  refine ⟨h1, fun y hy hy0 => ?_⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  have := h2 y hy hy0
  rwa [lowP_line _ _ (by linarith) (by linarith), lowP_line _ _ (by linarith) (by linarith)] at this

/-- **Δ < 1**, one height: V(x+i(ϑ+y)) is a function with a kink at y = 0. -/
theorem strip_single (μ : Measure Cyl) [IsFiniteMeasure μ] {ϑ r : ℝ} (hr : 0 < r) (hπ : r ≤ π) {f : ℂ → ℝ} {h : ℝ → ℝ}
    (K : Kink r f h) (hh : Integrable h) (h0 : ∀ᵐ x, 0 ≤ h x)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → VC μ ((ϑ + q.2 : ℝ) : Circ) q.1 = f (pt q.1 q.2)) :
    lineM (mC μ) (ϑ : Circ) = Plane.dens h ∧ ∀ y, |y| < r → y ≠ 0 → lineM (mC μ) ((ϑ + y : ℝ) : Circ) = 0 := by
  have hV0 : ∀ (θ : Circ) (x : ℝ), VC (0 : Measure Cyl) θ x = 0 := fun θ x => by unfold VC; simp
  have hm0 : ∀ θ : Circ, lineM (mC (0 : Measure Cyl)) θ = 0 := fun θ => by simp [lineM, mC]
  obtain ⟨h1, h2⟩ := lines_of_strip hr (strip_two μ 0 (ϑ₂ := 0) hr hπ K hh h0 (by simpa only [hV0, sub_zero] using hV))
  have hp := Real.pi_pos
  rw [lowP_line _ _ (by linarith) hp.le, lowP_line _ _ (by linarith) hp.le, add_zero, hm0, zero_add] at h1
  refine ⟨h1, fun y hy hy0 => ?_⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  have := h2 y hy hy0
  rwa [lowP_line _ _ (by linarith) (by linarith), lowP_line _ _ (by linarith) (by linarith), hm0] at this

#print axioms strip_plane
#print axioms strip_single

end XXZ.AnnalsGibbs.TBA.Original
