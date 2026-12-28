import AnnalsGibbs.ClaudeTBAGradD
import AnnalsGibbs.ClaudeTBAEdgeP

/-!
Potentials on the cylinder along lines (used for (5.27) of 12_endpoints.tex).

On almost every line parallel to one of the axes the potential of a finite measure is the integral of the corresponding component
of its gradient (`Lim.Grad.line₁`, `Lim.Grad.line₂`).  So a potential whose gradient agrees almost everywhere in a strip with the
gradient of a function that is differentiable in each variable equals this function up to one constant (`Lim.VC_of_grad`).

If N⁻¹ Q'/Q converges almost everywhere, both components of the gradient of the potential of the limit measure are given by the
limit (`Ang.grad_of_lim`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Interval

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad
open Axis

namespace Grad

/-! ### Kernels on lines -/

section Lines
variable {Y : Type*} [MeasurableSpace Y]

/-- A kernel bounded in L¹ on squares uniformly in the source is integrable for the product of a segment and the source measure,
on almost every line parallel to the first axis. -/
theorem Unif.line₁ {k : ℝ × ℝ → Y → ℝ} (hk : Unif box k) (μ : Measure Y) [IsFiniteMeasure μ] :
    ∀ᵐ v : ℝ, ∀ a b : ℝ, Integrable (fun s : ℝ × Y => k (s.1, v) s.2) (((volume : Measure ℝ).restrict (Ι a b)).prod μ) := by
  have h1 : ∀ n : ℕ, ∀ᵐ v ∂((volume : Measure ℝ).restrict (Icc (-(n:ℝ)) n)),
      Integrable (fun s : ℝ × Y => k (s.1, v) s.2) (((volume : Measure ℝ).restrict (Icc (-(n:ℝ)) n)).prod μ) := fun n => by
    set ν := (volume : Measure ℝ).restrict (Icc (-(n:ℝ)) n) with hν
    obtain ⟨M, hM, hM'⟩ := hk.unif 1 le_rfl one_lt_two n
    have hF : Measurable fun s : (ℝ × ℝ) × Y => ‖k s.1 s.2‖ₑ := hk.meas.eNorm
    have hq : Measurable fun q : ℝ × ℝ => ∫⁻ y, ‖k q y‖ₑ ∂μ := hF.lintegral_prod_right'
    have hv : ∀ v : ℝ, ∫⁻ s : ℝ × Y, ‖k (s.1, v) s.2‖ₑ ∂(ν.prod μ) = ∫⁻ x, ∫⁻ y, ‖k (x, v) y‖ₑ ∂μ ∂ν := fun v => by
      have h2 : Measurable fun s : ℝ × Y => ‖k (s.1, v) s.2‖ₑ :=
        hF.comp (by fun_prop : Measurable fun s : ℝ × Y => ((s.1, v), s.2))
      rw [lintegral_prod _ h2.aemeasurable]
    have h3 : ∫⁻ v, ∫⁻ s : ℝ × Y, ‖k (s.1, v) s.2‖ₑ ∂(ν.prod μ) ∂ν ≤ M * μ univ := by
      calc ∫⁻ v, ∫⁻ s : ℝ × Y, ‖k (s.1, v) s.2‖ₑ ∂(ν.prod μ) ∂ν = ∫⁻ v, ∫⁻ x, ∫⁻ y, ‖k (x, v) y‖ₑ ∂μ ∂ν ∂ν :=
            lintegral_congr hv
        _ = ∫⁻ q, ∫⁻ y, ‖k q y‖ₑ ∂μ ∂(ν.prod ν) := (lintegral_prod_symm' _ hq).symm
        _ = ∫⁻ y, ∫⁻ q, ‖k q y‖ₑ ∂(ν.prod ν) ∂μ := lintegral_lintegral_swap hF.aemeasurable
        _ ≤ ∫⁻ _ : Y, M ∂μ := lintegral_mono fun y => by
            refine (lintegral_congr fun q => ?_).trans_le (hM' y)
            rw [ENNReal.rpow_one, ← Real.eNorm_eq_ofReal_abs]
        _ = M * μ univ := lintegral_const M
    have hm : Measurable fun v : ℝ => ∫⁻ s : ℝ × Y, ‖k (s.1, v) s.2‖ₑ ∂(ν.prod μ) := by
      simp only [hv]
      exact hq.lintegral_prod_left'
    filter_upwards [ae_lt_top hm (h3.trans_lt (ENNReal.mul_lt_top hM.lt_top (measure_lt_top _ _))).ne] with v h4
    exact ⟨(hk.meas.comp (by fun_prop : Measurable fun s : ℝ × Y => ((s.1, v), s.2))).aestronglyMeasurable, h4⟩
  have h2 : ∀ n : ℕ, ∀ᵐ v : ℝ, v ∈ Icc (-(n:ℝ)) n →
      Integrable (fun s : ℝ × Y => k (s.1, v) s.2) (((volume : Measure ℝ).restrict (Icc (-(n:ℝ)) n)).prod μ) := fun n =>
    (ae_restrict_iff' measurableSet_Icc).1 (h1 n)
  filter_upwards [ae_all_iff.2 h2] with v hv a b
  obtain ⟨n, hn⟩ := exists_nat_ge (|v| + |a| + |b|)
  have a1 := abs_nonneg v
  have a2 := abs_nonneg a
  have a3 := abs_nonneg b
  refine (hv n (abs_le.1 (by linarith))).mono_measure (Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl)
  intro x hx
  have h3 := uIoc_subset_uIcc hx
  have h4 : uIcc a b ⊆ Icc (-(n:ℝ)) n := uIcc_subset_Icc (abs_le.1 (by linarith)) (abs_le.1 (by linarith))
  exact h4 h3

theorem Unif.swap {k : ℝ × ℝ → Y → ℝ} (hk : Unif box k) : Unif box fun q => k q.swap := by
  refine ⟨hk.meas.comp (by fun_prop : Measurable fun s : (ℝ × ℝ) × Y => (s.1.swap, s.2)), fun p hp hp2 R => ?_⟩
  obtain ⟨M, hM, hM'⟩ := hk.unif p hp hp2 R
  refine ⟨M, hM, fun y => ?_⟩
  have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |k q y| ^ p := meas_pow (hk.meas.comp measurable_prodMk_right)
  have h2 := lintegral_map (μ := box R) h1 measurable_swap
  rw [show (box R).map Prod.swap = box R from Measure.prod_swap] at h2
  exact h2.symm.trans_le (hM' y)

/-- The fundamental theorem of calculus for an integral over the sources. -/
theorem ftc_src {f f' : ℝ → Y → ℝ} {μ : Measure Y} [IsFiniteMeasure μ] {a b : ℝ}
    (hd : ∀ᵐ y ∂μ, (∀ t, HasDerivAt (fun t => f t y) (f' t y) t) ∧ Continuous fun t => f' t y)
    (hi : Integrable (fun s : ℝ × Y => f' s.1 s.2) (((volume : Measure ℝ).restrict (Ι a b)).prod μ))
    (ha : Integrable (f a) μ) (hb : Integrable (f b) μ) :
    IntervalIntegrable (fun t => ∫ y, f' t y ∂μ) volume a b ∧ ∫ t in a..b, ∫ y, f' t y ∂μ = ∫ y, f b y ∂μ - ∫ y, f a y ∂μ := by
  refine ⟨intervalIntegrable_iff.2 hi.integral_prod_left, ?_⟩
  rw [intervalIntegral_integral_swap (f := f') hi, ← integral_sub hb ha]
  refine integral_congr_ae ?_
  filter_upwards [hd] with y hy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hy.1 t) (hy.2.intervalIntegrable _ _)

end Lines

/-! ### The kernel on the cylinder -/

theorem ker_line₁ {u : ℝ} {c : Cyl} (h : Sum.elim (fun p : Circ × ℝ => p.2 ≠ u) (fun _ => True) c) :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => kerCyl (x : Circ) u c) (dC₁ (x : Circ) u c) x) ∧
      Continuous fun x : ℝ => dC₁ (x : Circ) u c := by
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x'
    have hu : u ≠ v := fun h1 => h h1.symm
    have h1 : ∀ x : ℝ, 0 < Real.cosh (u - v) - Real.cos (x - t) := fun x => by
      have := Real.one_lt_cosh.2 (sub_ne_zero.2 hu)
      linarith [Real.cos_le_one (x - t)]
    change (∀ x : ℝ, HasDerivAt (fun x : ℝ => kerCyl (x : Circ) u (.inl ((t : Circ), v)))
      (dC₁ (x : Circ) u (.inl ((t : Circ), v))) x) ∧ Continuous fun x : ℝ => dC₁ (x : Circ) u (.inl ((t : Circ), v))
    simp only [ker_inl, dC₁_inl]
    constructor
    · intro x
      have h2 : HasDerivAt (fun x : ℝ => (Real.cosh (u - v) - Real.cos (x - t)) / 2) (Real.sin (x - t) / 2) x := by
        have h3 := ((((hasDerivAt_id x).sub_const t).cos).const_sub (Real.cosh (u - v))).div_const 2
        refine h3.congr_deriv ?_
        simp
      refine (((h2.log (div_pos (h1 x) two_pos).ne').div_const 2).sub_const _).congr_deriv ?_
      have := (h1 x).ne'
      field_simp
    · have h2 : Continuous fun x : ℝ => Real.sin (x - t) := by fun_prop
      have h3 : Continuous fun x : ℝ => 2 * (Real.cosh (u - v) - Real.cos (x - t)) := by fun_prop
      exact h2.div h3 fun x => (mul_pos two_pos (h1 x)).ne'
  · cases b with
    | true => exact ⟨fun x => hasDerivAt_const x _, continuous_const⟩
    | false => exact ⟨fun x => hasDerivAt_const x _, continuous_const⟩

theorem ker_line₂ {x : ℝ} {c : Cyl} (h : Sum.elim (fun p : Circ × ℝ => p.1 ≠ (x : Circ)) (fun _ => True) c) :
    (∀ u : ℝ, HasDerivAt (fun u : ℝ => kerCyl (x : Circ) u c) (dC₂ (x : Circ) u c) u) ∧
      Continuous fun u : ℝ => dC₂ (x : Circ) u c := by
  rcases c with ⟨x', v⟩ | b
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x'
    have hx : Real.cos (x - t) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => h ?_
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
      change (t : Circ) = (x : Circ)
      refine (sub_eq_zero.1 ?_).symm
      rw [← AddCircle.coe_sub]
      exact (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨n, by rw [zsmul_eq_mul, hn]⟩
    have h1 : ∀ u : ℝ, 0 < Real.cosh (u - v) - Real.cos (x - t) := fun u => by linarith [Real.one_le_cosh (u - v)]
    change (∀ u : ℝ, HasDerivAt (fun u : ℝ => kerCyl (x : Circ) u (.inl ((t : Circ), v)))
      (dC₂ (x : Circ) u (.inl ((t : Circ), v))) u) ∧ Continuous fun u : ℝ => dC₂ (x : Circ) u (.inl ((t : Circ), v))
    simp only [ker_inl, dC₂_inl]
    constructor
    · intro u
      have h2 : HasDerivAt (fun u : ℝ => (Real.cosh (u - v) - Real.cos (x - t)) / 2) (Real.sinh (u - v) / 2) u := by
        have h3 := ((((hasDerivAt_id u).sub_const v).cosh).sub_const (Real.cos (x - t))).div_const 2
        refine h3.congr_deriv ?_
        simp
      refine (((h2.log (div_pos (h1 u) two_pos).ne').div_const 2).sub_const _).congr_deriv ?_
      have := (h1 u).ne'
      field_simp
    · have h2 : Continuous fun u : ℝ => Real.sinh (u - v) := by fun_prop
      have h3 : Continuous fun u : ℝ => 2 * (Real.cosh (u - v) - Real.cos (x - t)) := by fun_prop
      exact h2.div h3 fun u => (mul_pos two_pos (h1 u)).ne'
  · cases b with
    | true => exact ⟨fun u => (hasDerivAt_neg u).div_const 2, continuous_const⟩
    | false => exact ⟨fun u => (hasDerivAt_id u).div_const 2, continuous_const⟩

/-- Almost every line around the cylinder carries no mass. -/
theorem off_line₁ (μ : Measure Cyl) [IsFiniteMeasure μ] :
    ∀ᵐ u : ℝ, ∀ᵐ c ∂μ, Sum.elim (fun p : Circ × ℝ => p.2 ≠ u) (fun _ => True) c := by
  have hm : MeasurableSet {s : ℝ × Cyl | (Sum.elim (fun p : Circ × ℝ => p.2 ≠ s.1) (fun _ => True) s.2 : Prop)} := by
    have h0 : MeasurableSet {s : (Circ × ℝ) × (Circ × ℝ) | s.2.2 = s.1.2} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst)
    have h1 := Ang.KVl.ext_meas (f := fun q p : Circ × ℝ => if p.2 = q.2 then (1:ℝ) else 0)
      (Measurable.ite h0 measurable_const measurable_const)
    have h2 : Measurable fun s : ℝ × Cyl => (((0 : Circ), s.1), s.2) := by fun_prop
    convert (h1.comp h2) (measurableSet_singleton (0:ℝ)) using 1
    ext ⟨u, c⟩
    rcases c with p | b
    · by_cases h : p.2 = u <;> simp [h]
    · simp
  refine (Measure.ae_ae_comm hm).2 (ae_of_all _ fun c => ?_)
  rcases c with p | b
  · filter_upwards [Measure.ae_ne volume p.2] with u hu
    exact fun h => hu h.symm
  · exact ae_of_all _ fun _ => trivial

/-- Almost every line along the cylinder carries no mass. -/
theorem off_line₂ (μ : Measure Cyl) [IsFiniteMeasure μ] :
    ∀ᵐ x : ℝ, ∀ᵐ c ∂μ, Sum.elim (fun p : Circ × ℝ => p.1 ≠ (x : Circ)) (fun _ => True) c := by
  have hm : MeasurableSet {s : ℝ × Cyl | (Sum.elim (fun p : Circ × ℝ => p.1 ≠ (s.1 : Circ)) (fun _ => True) s.2 : Prop)} := by
    have h0 : MeasurableSet {s : (Circ × ℝ) × (Circ × ℝ) | s.2.1 = s.1.1} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
    have h1 := Ang.KVl.ext_meas (f := fun q p : Circ × ℝ => if p.1 = q.1 then (1:ℝ) else 0)
      (Measurable.ite h0 measurable_const measurable_const)
    have h2 : Measurable fun s : ℝ × Cyl => (((s.1 : Circ), (0:ℝ)), s.2) :=
      (((AddCircle.continuous_mk' (2*π)).measurable.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    convert (h1.comp h2) (measurableSet_singleton (0:ℝ)) using 1
    ext ⟨u, c⟩
    rcases c with p | b
    · by_cases h : p.1 = (u : Circ) <;> simp [h]
    · simp
  refine (Measure.ae_ae_comm hm).2 (ae_of_all _ fun c => ?_)
  rcases c with p | b
  · obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective p.1
    filter_upwards [ae_cos t] with x hx
    intro h
    have h1 : ((x - t : ℝ) : Circ) = 0 := by
      rw [AddCircle.coe_sub, ← h, ← ht]; exact sub_self _
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h1
    rw [zsmul_eq_mul] at hn
    exact hx.ne ((Real.cos_eq_one_iff _).2 ⟨n, hn⟩)
  · exact ae_of_all _ fun _ => trivial

/-! ### The potential on lines -/

/-- On almost every line around the cylinder the potential is the integral of its derivative in the angle. -/
theorem line₁ (μ : Measure Cyl) [IsFiniteMeasure μ] : ∀ᵐ u : ℝ, ∀ a b : ℝ, Integrable (kerCyl (a : Circ) u) μ →
    Integrable (kerCyl (b : Circ) u) μ → IntervalIntegrable (fun x : ℝ => gC₁ μ (x : Circ) u) volume a b ∧
      ∫ x in a..b, gC₁ μ (x : Circ) u = VC μ (b : Circ) u - VC μ (a : Circ) u := by
  filter_upwards [unif_dC₁.cover.line₁ μ, off_line₁ μ] with u h1 h2 a b ha hb
  exact ftc_src (f := fun (x : ℝ) c => kerCyl (x : Circ) u c) (f' := fun (x : ℝ) c => dC₁ (x : Circ) u c)
    (h2.mono fun c hc => ker_line₁ hc) (h1 a b) ha hb

/-- On almost every line along the cylinder the potential is the integral of its derivative in the axial variable. -/
theorem line₂ (μ : Measure Cyl) [IsFiniteMeasure μ] : ∀ᵐ x : ℝ, ∀ a b : ℝ, Integrable (kerCyl (x : Circ) a) μ →
    Integrable (kerCyl (x : Circ) b) μ → IntervalIntegrable (fun u : ℝ => gC₂ μ (x : Circ) u) volume a b ∧
      ∫ u in a..b, gC₂ μ (x : Circ) u = VC μ (x : Circ) b - VC μ (x : Circ) a := by
  filter_upwards [unif_dC₂.cover.swap.line₁ μ, off_line₂ μ] with x h1 h2 a b ha hb
  exact ftc_src (f := fun (u : ℝ) c => kerCyl (x : Circ) u c) (f' := fun (u : ℝ) c => dC₂ (x : Circ) u c)
    (h2.mono fun c hc => ker_line₂ hc) (h1 a b) ha hb

end Grad

open Grad

/-- **A potential is determined by its gradient up to a constant.**  Let D be an interval and let R(x,u) be differentiable in
each of its variables for x ∈ D.  If the gradient of the potential of a finite measure on the cylinder with its two ends equals
the gradient of R at almost every point with x ∈ D, then V - R is almost everywhere equal to one constant on D × ℝ. -/
theorem VC_of_grad (μ : Measure Cyl) [IsFiniteMeasure μ] {D : Set ℝ} (hD : D.OrdConnected) {R R₁ R₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ x ∈ D, ∀ u, HasDerivAt (fun x => R x u) (R₁ x u) x) (h₂ : ∀ x ∈ D, ∀ u, HasDerivAt (fun u => R x u) (R₂ x u) u)
    (hg : ∀ᵐ q : ℝ × ℝ, q.1 ∈ D → gC₁ μ (q.1 : Circ) q.2 = R₁ q.1 q.2 ∧ gC₂ μ (q.1 : Circ) q.2 = R₂ q.1 q.2) :
    ∃ c : ℝ, ∀ᵐ q : ℝ × ℝ, q.1 ∈ D → VC μ (q.1 : Circ) q.2 = R q.1 q.2 + c := by
  have hk : ∀ᵐ q : ℝ × ℝ, Integrable (kerCyl (q.1 : Circ) q.2) μ := ae_of_box fun n => unif_kC.cover.int_box μ n
  rw [Measure.volume_eq_prod] at hk hg ⊢
  by_cases h0 : ∀ᵐ x : ℝ, x ∉ D
  · exact ⟨0, (Measure.quasiMeasurePreserving_fst.ae h0).mono fun q h3 h4 => absurd h4 h3⟩
  -- a line along the cylinder on which everything holds
  have h3 : ∃ᵐ x : ℝ, x ∈ D := fun h => h0 h
  obtain ⟨x₀, hx₀, ⟨h4, h5⟩, h6⟩ := (h3.and_eventually ((Measure.ae_ae_of_ae_prod hk).and (line₂ μ) |>.and
    (Measure.ae_ae_of_ae_prod hg))).exists
  -- the difference is constant on this line
  obtain ⟨u₀, hu₀⟩ := h4.exists
  have h7 : ∀ u, Integrable (kerCyl (x₀ : Circ) u) μ →
      VC μ (x₀ : Circ) u = R x₀ u + (VC μ (x₀ : Circ) u₀ - R x₀ u₀) := fun u hu => by
    obtain ⟨a1, a2⟩ := h5 u₀ u hu₀ hu
    have a3 : ∀ᵐ t : ℝ, t ∈ Ι u₀ u → gC₂ μ (x₀ : Circ) t = R₂ x₀ t := h6.mono fun t ht _ => (ht hx₀).2
    have a4 : IntervalIntegrable (fun t => R₂ x₀ t) volume u₀ u := a1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 a3)
    rw [intervalIntegral.integral_congr_ae a3, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h₂ x₀ hx₀ t) a4] at a2
    linarith
  refine ⟨VC μ (x₀ : Circ) u₀ - R x₀ u₀, ?_⟩
  have h8 : ∀ᵐ u : ℝ, ∀ᵐ x : ℝ, x ∈ D → gC₁ μ (x : Circ) u = R₁ x u := by
    have h9 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hg
    exact (Measure.ae_ae_of_ae_prod h9).mono fun u hu => hu.mono fun x hx hxD => (hx hxD).1
  filter_upwards [hk, Measure.quasiMeasurePreserving_snd.ae ((line₁ μ).and (h8.and h4))] with q hq ⟨b1, b2, b3⟩ hqD
  obtain ⟨a1, a2⟩ := b1 x₀ q.1 b3 hq
  have hs : uIcc x₀ q.1 ⊆ D := hD.uIcc_subset hx₀ hqD
  have a3 : ∀ᵐ t : ℝ, t ∈ Ι x₀ q.1 → gC₁ μ (t : Circ) q.2 = R₁ t q.2 := b2.mono fun t ht h => ht (hs (uIoc_subset_uIcc h))
  have a4 : IntervalIntegrable (fun t => R₁ t q.2) volume x₀ q.1 := a1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 a3)
  rw [intervalIntegral.integral_congr_ae a3, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h₁ t (hs ht) q.2) a4,
    h7 q.2 b3] at a2
  linarith

end XXZ.AnnalsGibbs.TBA.Lim

namespace XXZ.AnnalsGibbs.TBA.Ang
open scoped LogQuad
open Axis Lim Lim.Grad

/-! ### The gradient of the limit potential from the logarithmic derivatives -/

/-- ½ coth((a+ib)/2) has the real part sinh a/(2(cosh a - cos b)). -/
theorem coth_re {a b : ℝ} (ha : a ≠ 0) :
    (Complex.cosh ((a + b * Complex.I) / 2) * (1/2) / Complex.sinh ((a + b * Complex.I) / 2)).re = kH (b : Circ) a := by
  set A := a / 2 with hA
  set B := b / 2 with hB
  have e : ((a:ℂ) + b * Complex.I) / 2 = (A:ℂ) + (B:ℂ) * Complex.I := by rw [hA, hB]; push_cast; ring
  have hs : Complex.sinh ((a + b * Complex.I) / 2) =
      ((Real.sinh A * Real.cos B : ℝ) : ℂ) + ((Real.cosh A * Real.sin B : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have hc : Complex.cosh ((a + b * Complex.I) / 2) * (1/2) =
      ((Real.cosh A * Real.cos B / 2 : ℝ) : ℂ) + ((Real.sinh A * Real.sin B / 2 : ℝ) : ℂ) * Complex.I := by
    rw [e, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have h1 := Real.cosh_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have h3 : Real.cosh a = 2 * Real.sinh A ^ 2 + 1 := by
    rw [show a = 2 * A by rw [hA]; ring, Real.cosh_two_mul]; linarith
  have h4 : Real.cos b = 1 - 2 * Real.sin B ^ 2 := by
    rw [show b = 2 * B by rw [hB]; ring, Real.cos_two_mul]; linarith
  have h5 : Real.sinh a = 2 * Real.sinh A * Real.cosh A := by rw [show a = 2 * A by rw [hA]; ring, Real.sinh_two_mul]
  have h6 : 0 < Real.sinh A ^ 2 := by
    have : Real.sinh A ≠ 0 := Real.sinh_ne_zero.2 (by rw [hA]; exact div_ne_zero ha two_ne_zero)
    positivity
  have h7 : 0 < Real.sinh A ^ 2 + Real.sin B ^ 2 := by positivity
  rw [hs, hc, Complex.div_re, Complex.normSq_add_mul_I, kH_coe, h3, h4, h5]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have h8 : (Real.sinh A * Real.cos B) ^ 2 + (Real.cosh A * Real.sin B) ^ 2 = Real.sinh A ^ 2 + Real.sin B ^ 2 := by
    rw [mul_pow, mul_pow, h1]; linear_combination Real.sinh A ^ 2 * h2
  rw [h8, show 2 * (2 * Real.sinh A ^ 2 + 1 - (1 - 2 * Real.sin B ^ 2)) = 4 * (Real.sinh A ^ 2 + Real.sin B ^ 2) by ring,
    ← add_div, div_eq_div_iff h7.ne' (by positivity)]
  linear_combination (2 * Real.sinh A * Real.cosh A * (Real.sinh A ^ 2 + Real.sin B ^ 2)) * h2

/-- The real part of the logarithmic derivative of one factor of the Baxter polynomial; at the two ends it is ∓1/2. -/
theorem facP_dlog_re {x u : ℝ} {c : ℂ ⊕ Bool} (h : x ≠ Sum.elim Complex.re (fun _ => x + 1) c) :
    (logDeriv (fun w => facP w c) (wL (x, u))).re = dC₂ (u : Circ) x (cylP c) := by
  rcases c with w' | b
  · have h1 : HasDerivAt (fun w : ℂ => (w - w') / 2) (1 / 2) (wL (x, u)) := ((hasDerivAt_id _).sub_const w').div_const 2
    have h2 := h1.csinh
    have h3 : (wL (x, u) - w') / 2 = (((x - w'.re : ℝ) : ℂ) + ((u - w'.im : ℝ) : ℂ) * Complex.I) / 2 := by
      congr 1
      unfold wL
      apply Complex.ext <;> simp
    change (deriv (fun w : ℂ => Complex.sinh ((w - w') / 2)) (wL (x, u)) / Complex.sinh ((wL (x, u) - w') / 2)).re = _
    have h4 : x - w'.re ≠ 0 := sub_ne_zero.2 h
    rw [h2.deriv, h3, coth_re h4, AddCircle.coe_sub]
    rfl
  · have h1 : HasDerivAt (fun w : ℂ => cond b (-1) 1 * (w / 2)) (cond b (-1) 1 * (1 / 2)) (wL (x, u)) :=
      ((hasDerivAt_id _).div_const 2).const_mul _
    have h2 := h1.cexp
    change (deriv (fun w : ℂ => Complex.exp (cond b (-1) 1 * (w / 2))) (wL (x, u)) /
      Complex.exp (cond b (-1) 1 * (wL (x, u) / 2))).re = _
    rw [h2.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    cases b
    · change ((1:ℂ) * (1/2)).re = 1/2
      norm_num
    · change ((-1:ℂ) * (1/2)).re = -1/2
      norm_num

/-- The angular component of the gradient is the function KV. -/
theorem gC₁_eq (μ : Measure Cyl) (θ : Circ) (x : ℝ) : gC₁ μ θ x = KV μ θ x := by
  rw [KVl.KV_eq]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  rcases c with p | b
  · change kV (θ - p.1) (x - p.2) = KVl.ke 0 (θ - p.1) (x - p.2)
    rw [KVl.ke_zero]
  · rfl

/-- Off the lines Re w = Re w_i the real part of N⁻¹ Q'/Q is the axial derivative of the potential of the root measure
N⁻¹ Σ_i δ_{w_i}; the roots at the two ends are included. -/
theorem Qplane_dlog_re (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {x u : ℝ} (h : ∀ i, x ≠ Sum.elim Complex.re (fun _ => x+1) (r i)) :
    (((N:ℂ))⁻¹ * logDeriv (Qplane r) (wL (x,u))).re = gC₂ (rootM N (cylP ∘ r)) (u : Circ) x := by
  have h2 : logDeriv (Qplane r) (wL (x, u)) = ∑ i, logDeriv (fun w => facP w (r i)) (wL (x, u)) :=
    logDeriv_fun_prod (fun i _ => (facP_log (u := u) (h i)).1) fun i _ => (KVl.facP_dlog (u := u) (h i)).1
  have h3 : ((N:ℂ))⁻¹ = (((N:ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have h4 : Measurable fun c : Cyl => dC₂ (u : Circ) x c := unif_dC₂.meas.comp (measurable_prodMk_left (x := ((u : Circ), x)))
  unfold gC₂
  rw [h2, h3, Complex.re_ofReal_mul, Complex.re_sum, integral_rootM N (cylP ∘ r) h4]
  congr 1
  exact Finset.sum_congr rfl fun i _ => facP_dlog_re (h i)

/-- Along a subsequence the axial derivatives converge almost everywhere. -/
theorem gC₂_subseq {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (m k)) atTop (𝓝 (sph m₀))) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => gC₂ (m (φ k)) ((p.2 : ℝ) : Circ) p.1) atTop (𝓝 (gC₂ m₀ ((p.2 : ℝ) : Circ) p.1)) := by
  obtain ⟨φ, hφ, h1⟩ := ae_subseq (lam := fun i : ℕ => boxC i) (g := fun k (q : Circ × ℝ) => gC₂ (m k) q.1 q.2)
    (g₀ := fun q : Circ × ℝ => gC₂ m₀ q.1 q.2) (fun k => unif_dC₂.pot_meas _) (unif_dC₂.pot_meas _) fun i => by
      refine (dC₂_tendsto (p := 1) le_rfl one_lt_two h (i:ℝ)).congr fun k => lintegral_congr fun q => ?_
      rw [ENNReal.rpow_one]
  exact ⟨φ, hφ, KVl.ae_cover (P := fun q => Tendsto (fun k => gC₂ (m (φ k)) q.1 q.2) atTop (𝓝 (gC₂ m₀ q.1 q.2))) (ae_of_boxC h1)⟩

/-- **∂V = lim N⁻¹ Q'/Q.**  If the root measures converge weakly on the cylinder with its two ends and N⁻¹ Q'/Q → F almost
everywhere on D, then almost everywhere on D the gradient of the potential V of the limit measure satisfies ∂V = F,
∂ = ∂_x - i∂_u. -/
theorem grad_of_lim {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℂ}
    (hF : ∀ᵐ p : ℝ × ℝ, p ∈ D → Tendsto (fun k => ((N k : ℂ))⁻¹ * logDeriv (Qplane (r k)) (wL p)) atTop (𝓝 (F p))) :
    ∀ᵐ p : ℝ × ℝ, p ∈ D → gC₁ m₀ ((p.2 : ℝ) : Circ) p.1 = -(F p).im ∧ gC₂ m₀ ((p.2 : ℝ) : Circ) p.1 = (F p).re := by
  obtain ⟨φ, hφ, h1⟩ := gC₂_subseq h
  filter_upwards [hF, h1, KV_of_lim r h hF, ae_all_iff.2 fun k => ae_not_rootP (r k)] with p h2 h3 h4 h5 hp
  refine ⟨(gC₁_eq _ _ _).trans (h4 hp), ?_⟩
  have h6 := (Complex.continuous_re.tendsto _).comp ((h2 hp).comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique h3 (h6.congr fun k => Qplane_dlog_re (N (φ k)) (r (φ k)) (u := p.2) (h5 (φ k)))

#print axioms Lim.VC_of_grad
#print axioms grad_of_lim

end XXZ.AnnalsGibbs.TBA.Ang
end
