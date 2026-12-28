import Original56.Strip
import Original56.Lines
import AnnalsGibbs.ClaudeTBATargetL
import AnnalsGibbs.ClaudeTBATargetC
import AnnalsGibbs.ClaudeTBAGapC3

/-!
Line measures from the distributional Laplacian for Δ = 1 and Δ > 1 (10_axisroots.tex:143-161).

V is the potential of a finite measure μ, on the plane with the point ∞ for Δ = 1 (`strip_line`) and on the cylinder with its two
ends for Δ > 1 (`strip_circ`).  If V(x+i(v₁+y)) - V(x+i(v₂+y)) is almost everywhere for |y| < r a function with a kink of size
2πh at y = 0, then the translates of μ by -v₁ and -v₂ differ on |y| < r by the measure h dx on the line y = 0.
`line_of_strip`: in particular the restrictions μ_v of μ to the horizontal lines satisfy μ_{v₁} = μ_{v₂} + h dx, and
μ_{v₁+y} = μ_{v₂+y} for 0 < |y| < r.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis Lim LogQuad
open scoped LogQuad

/-- The translate of a measure on X × ℝ by -v. -/
def low {X : Type*} [MeasurableSpace X] (m : Measure (X × ℝ)) (v : ℝ) : Measure (X × ℝ) := m.map fun p => (p.1, p.2 - v)

theorem low_meas {X : Type*} [MeasurableSpace X] (v : ℝ) : Measurable fun p : X × ℝ => (p.1, p.2 - v) := by fun_prop

instance {X : Type*} [MeasurableSpace X] (m : Measure (X × ℝ)) [IsFiniteMeasure m] (v : ℝ) : IsFiniteMeasure (low m v) := by
  unfold low; infer_instance

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem low_line (m : Measure (X × ℝ)) (v y : ℝ) : lineX (low m v) y = lineX m (v + y) := by
  ext A hA
  rw [lineX_apply _ _ hA, lineX_apply _ _ hA, low, Measure.map_apply (low_meas v) ((measurable_fst hA).inter (meas_height y))]
  congr 1; ext p
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, sub_eq_iff_eq_add']

/-- An identity on a strip, read on its horizontal lines. -/
theorem lines_of_strip {m₁ m₂ : Measure (X × ℝ)} {r : ℝ} (hr : 0 < r) {ω : Measure X}
    (h : m₁.restrict (univ ×ˢ Ioo (-r) r) = m₂.restrict (univ ×ˢ Ioo (-r) r) + ω.map fun x => (x, (0:ℝ))) :
    lineX m₁ 0 = lineX m₂ 0 + ω ∧ ∀ y, |y| < r → y ≠ 0 → lineX m₁ y = lineX m₂ y := by
  classical
  have hm : Measurable fun x : X => (x, (0:ℝ)) := by fun_prop
  have key : ∀ y, |y| < r → ∀ A, MeasurableSet A → lineX m₁ y A = lineX m₂ y A + if y = 0 then ω A else 0 := by
    intro y hy A hA
    have e := congrArg (fun γ => γ (Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = y})) h
    have hs : MeasurableSet (Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = y}) := (measurable_fst hA).inter (meas_height y)
    have hsub : (Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = y}) ∩ univ ×ˢ Ioo (-r) r = Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = y} := by
      refine inter_eq_left.2 fun p hp => ⟨mem_univ _, ?_⟩
      have : p.2 = y := hp.2
      rw [this]; exact abs_lt.1 hy
    simp only [add_apply, Measure.restrict_apply hs, hsub, Measure.map_apply hm hs] at e
    rw [lineX_apply _ _ hA, lineX_apply _ _ hA, e]
    congr 1
    split_ifs with h0
    · congr 1; ext x; simp [h0]
    · have : (fun x : X => (x, (0:ℝ))) ⁻¹' (Prod.fst ⁻¹' A ∩ {p : X × ℝ | p.2 = y}) = ∅ := by
        ext x; simp [Ne.symm h0]
      rw [this, measure_empty]
  constructor
  · ext A hA
    have := key 0 (by simpa using hr) A hA
    simpa using this
  · intro y hy h0
    ext A hA
    have := key y hy A hA
    simpa [h0] using this

/-- The restrictions μ_v of μ to the horizontal lines: μ_{v₁} = μ_{v₂} + ω and μ_{v₁+y} = μ_{v₂+y} for 0 < |y| < r. -/
theorem line_of_strip {m : Measure (X × ℝ)} {v₁ v₂ r : ℝ} (hr : 0 < r) {ω : Measure X}
    (h : (low m v₁).restrict (univ ×ˢ Ioo (-r) r) = (low m v₂).restrict (univ ×ˢ Ioo (-r) r) + ω.map fun x => (x, (0:ℝ))) :
    lineX m v₁ = lineX m v₂ + ω ∧ ∀ y, |y| < r → y ≠ 0 → lineX m (v₁ + y) = lineX m (v₂ + y) := by
  obtain ⟨h1, h2⟩ := lines_of_strip hr h
  simp only [low_line, add_zero] at h1 h2
  exact ⟨h1, h2⟩

end

/-- The C² functions with compact support. -/
def tests : Set (ℝ → ℝ) := {a | ContDiff ℝ 2 a ∧ HasCompactSupport a}

theorem tests_bdd : ∀ a ∈ tests, Measurable a ∧ ∃ C, ∀ x, |a x| ≤ C := fun _ ha =>
  ⟨ha.1.continuous.measurable, ha.2.exists_bound_of_continuous ha.1.continuous⟩

/-- **Δ = 1**: the line measures from the distributional Laplacian of V(x+i(v₁+y)) - V(x+i(v₂+y)). -/
theorem strip_line (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] {v₁ v₂ r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {h : ℝ → ℝ}
    (K : Kink r f h) (hh : Integrable h) (h0 : ∀ x, 0 ≤ h x)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → VL μ q.1 (v₁ + q.2) - VL μ q.1 (v₂ + q.2) = f (pt q.1 q.2)) :
    (low (mL μ) v₁).restrict (univ ×ˢ Ioo (-r) r) = (low (mL μ) v₂).restrict (univ ×ˢ Ioo (-r) r) +
      (volume.withDensity fun x => ENNReal.ofReal (h x)).map fun x => (x, (0:ℝ)) := by
  refine lines_of_tests tests_bdd (fun α β _ _ hab => ext_line fun a ha hac => hab a ⟨ha, hac⟩) hh (ae_of_all _ h0) hr
    fun a ha η hη _ hs => ?_
  have S : Source (fun q => VL μ q.1 q.2) fun g => ∫ p : OnePoint ℂ, p.elim 0 (fun w => g (w.re, w.im)) ∂μ :=
    ⟨fun φ hφ hc => (Grad.unif_log.fubini hφ hc μ).1, fun g hg hc => lap_line μ hg hc⟩
  have key := strip_core S S hr K hV ha.1 ha.2 hη hs
  obtain ⟨A, hA⟩ := ha.2.exists_bound_of_continuous ha.1.continuous
  obtain ⟨ρ, _, hρ⟩ := hs
  obtain ⟨B, hB⟩ := (supp_of_far hρ).exists_bound_of_continuous hη.continuous
  have e : ∀ v, ∫ p, a p.1 * η p.2 ∂(low (mL μ) v) = ∫ p : OnePoint ℂ, p.elim 0 (fun w => a w.re * η (w.im - v)) ∂μ := fun v => by
    have c1 : Continuous fun p : ℝ × ℝ => a p.1 * η p.2 :=
      (ha.1.continuous.comp continuous_fst).mul (hη.continuous.comp continuous_snd)
    have c2 : Continuous fun w : ℂ => a w.re * η (w.im - v) :=
      (ha.1.continuous.comp Complex.continuous_re).mul (hη.continuous.comp (Complex.continuous_im.sub continuous_const))
    set G : OnePoint ℂ → ℝ := fun p => p.elim 0 fun w => a w.re * η (w.im - v) with hG
    have hi : Integrable (fun w : ℂ => G w) (fin μ) :=
      Integrable.of_bound c2.aestronglyMeasurable (A * B) (ae_of_all _ fun w => by
        show ‖a w.re * η (w.im - v)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0)))
    have c3 : Continuous fun p : ℝ × ℝ => a (p.1, p.2 - v).1 * η (p.1, p.2 - v).2 :=
      (ha.1.continuous.comp continuous_fst).mul (hη.continuous.comp (continuous_snd.sub continuous_const))
    rw [integral_split hi, show G OnePoint.infty = 0 from rfl, mul_zero, add_zero, low, integral_map (low_meas v).aemeasurable
      c1.aestronglyMeasurable, mL, integral_map meas_reim.aemeasurable c3.aestronglyMeasurable]
    rfl
  rw [e, e]
  simpa [mul_comm] using key

/-- The periodization of a continuous function with compact support is continuous. -/
theorem periodize_cont {a : ℝ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) : Continuous (periodize a) := by
  have c : Continuous fun x => a x / sLine 1 x := ha.div (continuous_sLine 1) fun x => (sLine_pos one_pos x).ne'
  have hs : HasCompactSupport fun x => a x / sLine 1 x := by
    have := hac.mul_right (f' := fun x => (sLine 1 x)⁻¹)
    exact this
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous c
  refine continuous_periodize one_pos ha (C := C) fun x => ?_
  have := hC x
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sLine_pos one_pos x), div_le_iff₀ (sLine_pos one_pos x)] at this
  exact this

/-- **Δ > 1**: the line measures from the distributional Laplacian of V(x+i(v₁+y)) - V(x+i(v₂+y)).  The function f is given on the
covering plane, H is the density on the circle.  Fourier coefficients occur only in `ext_circ`: test functions determine a measure
on the circle. -/
theorem strip_circ (μ : Measure Cyl) [IsFiniteMeasure μ] {v₁ v₂ r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} {H : Circ → ℝ}
    (K : Kink r f fun x => H (x : Circ)) (hH : BM H) (h0 : ∀ x, 0 ≤ H x)
    (hV : ∀ᵐ q : ℝ × ℝ, |q.2| < r → VC μ (q.1 : Circ) (v₁ + q.2) - VC μ (q.1 : Circ) (v₂ + q.2) = f (pt q.1 q.2)) :
    (low (mC μ) v₁).restrict (univ ×ˢ Ioo (-r) r) = (low (mC μ) v₂).restrict (univ ×ˢ Ioo (-r) r) +
      (volume.withDensity fun x => ENNReal.ofReal (H x)).map fun x => (x, (0:ℝ)) := by
  have h𝒜 : ∀ a ∈ periodize '' tests, Measurable a ∧ ∃ C, ∀ x, |a x| ≤ C := by
    rintro _ ⟨a, ha, rfl⟩
    have c := periodize_cont ha.1.continuous ha.2
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact ⟨c.measurable, C, fun x => hC x (mem_univ x)⟩
  obtain ⟨M, hM⟩ := hH.bdd
  refine lines_of_tests h𝒜 (fun α β _ _ hab => ext_circ fun a ha hac => hab _ ⟨a, ⟨ha, hac⟩, rfl⟩)
    (Integrable.of_bound hH.meas.aestronglyMeasurable M (ae_of_all _ hM)) (ae_of_all _ h0) hr fun a' ha' η hη _ hs => ?_
  obtain ⟨a, ha, rfl⟩ := ha'
  have S : Source (fun q => VC μ (q.1 : Circ) q.2) fun g => ∫ c : Cyl, Sum.elim (pz g) (fun _ => 0) c ∂μ :=
    ⟨fun φ hφ hc => (Grad.unif_kC.cover.fubini hφ hc μ).1, fun g hg hc => (lap_circ μ hg hc).2⟩
  have key := strip_core S S hr K hV ha.1 ha.2 hη hs
  have cp := periodize_cont ha.1.continuous ha.2
  have hu := integral_periodize (ha.1.continuous.integrable_of_hasCompactSupport ha.2) cp.measurable hH
  obtain ⟨ρ, _, hρ⟩ := hs
  have e : ∀ v, ∫ p, periodize a p.1 * η p.2 ∂(low (mC μ) v) =
      ∫ c : Cyl, Sum.elim (pz fun q => a q.1 * η (q.2 - v)) (fun _ => 0) c ∂μ := fun v => by
    have c1 : Continuous fun p : Circ × ℝ => periodize a p.1 * η p.2 :=
      (cp.comp continuous_fst).mul (hη.continuous.comp continuous_snd)
    have sη : ContDiff ℝ 2 fun u => η (u - v) := hη.comp (contDiff_id.sub contDiff_const)
    have cη : HasCompactSupport fun u => η (u - v) := (supp_of_far hρ).comp_homeomorph (Homeomorph.subRight v)
    have sg : ContDiff ℝ 2 fun q : ℝ × ℝ => a q.1 * η (q.2 - v) := (ha.1.comp contDiff_fst).mul (sη.comp contDiff_snd)
    have hi := (lap_circ μ sg (prod_supp ha.2 cη)).1
    have hp : ∀ p : Circ × ℝ, pz (fun q => a q.1 * η (q.2 - v)) p = periodize a p.1 * η (p.2 - v) := fun p => by
      obtain ⟨θ, u⟩ := p
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      show pz (fun q => a q.1 * η (q.2 - v)) ((x : Circ), u) = periodize a (x : Circ) * η (u - v)
      rw [pz_coe, periodize_coe, ← tsum_mul_right]
    have hj : Integrable (fun p : Circ × ℝ => Sum.elim (pz fun q => a q.1 * η (q.2 - v)) (fun _ => 0) (Sum.inl p : Cyl))
        (mC μ) := by
      refine (inl_emb.integrable_map_iff (f := Sum.inl) (g := Sum.elim (pz fun q => a q.1 * η (q.2 - v)) fun _ => 0)).1 ?_
      refine hi.mono_measure ?_
      rw [mC, inl_emb.map_comap]
      exact Measure.restrict_le_self
    rw [(cyl_integral hj).2]
    simp only [Sum.elim_inr, mul_zero, add_zero, Sum.elim_inl]
    rw [low, integral_map (low_meas v).aemeasurable c1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => (hp p).symm)
  rw [e, e, show (∫ x, periodize a x * H x) = ∫ x : ℝ, H (x : Circ) * a x by rw [← hu]; simp only [mul_comm]]
  exact key

#print axioms strip_line
#print axioms strip_circ

end XXZ.AnnalsGibbs.TBA.Original
