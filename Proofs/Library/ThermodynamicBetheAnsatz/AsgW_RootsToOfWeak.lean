import AnnalsGibbs.ClaudeTBAAsgP
import AnnalsGibbs.ClaudeTBAExtr
import AnnalsGibbs.ClaudeTBAPlC

/-!
Theorem A(ii), "Assignment of individual roots" (13_matching.tex, end): the open-set lower bounds follow from Theorem A(i).

Theorem A(i) gives weak convergence in probability on the sphere, that is, for continuous functions of w (Δ = 1) or of e^{iw}
(Δ > 1) or e^{w} (Δ < 1).  The strip or cylinder of the finite positions is an open subset of the sphere.  An open set of
positions contains a compact set with almost the same mass, and a continuous function between the two indicators gives the bound.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw Axis Lim

section Weak
variable {X Z Y : Type*} [MetricSpace X] [SecondCountableTopology X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Z] [SecondCountableTopology Z] [SigmaCompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace Y] [T2Space Y] [NormalSpace Y]
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℕ} {n : ∀ L, Ω L → ℕ}

/-- **The hypothesis on the roots from weak convergence.**  Let j be a continuous, open and injective map of the positions into a
space Y, and let the roots p_i ∈ Y with p_i = j(q) have the position q.  If N_L⁻¹ Σ_i f(p_i) → ∫ f(j(q)) dμ(q) in probability for
every continuous f on Y, the roots satisfy the open-set lower bounds and the convergence of the total number. -/
theorem rootsTo_of_weak {j : X × Z → Y} (hj : Continuous j) (hjo : IsOpenMap j) (μ : Measure (X × Z)) [IsFiniteMeasure μ]
    {p : ∀ L ω, Fin (n L ω) → Y} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} (hp : ∀ L ω i q, p L ω i = j q → w L ω i = some q)
    (h : ∀ (f : C(Y, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |((N L : ℕ) : ℝ)⁻¹ * ∑ i, f (p L ω i) - ∫ q, f (j q) ∂μ|}) atTop (𝓝 0)) : RootsTo P N w μ := by
  classical
  constructor
  · intro U hU ε hε
    obtain ⟨K, hKU, hK, h1⟩ : ∃ K ⊆ U, IsCompact K ∧ μ.real U - ε/2 ≤ μ.real K := by
      by_cases h0 : μ.real U - ε/2 < 0
      · exact ⟨∅, empty_subset _, isCompact_empty, by rw [measureReal_empty]; exact h0.le⟩
      · obtain ⟨K, h1, h2, h3⟩ := hU.exists_lt_isCompact (μ := μ) (r := ENNReal.ofReal (μ.real U - ε/2)) (by
          rw [← ofReal_measureReal (μ := μ) (s := U)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.1 h0)).2 (by linarith))
        refine ⟨K, h1, h2, ?_⟩
        have h4 := ENNReal.toReal_mono (measure_ne_top μ K) h3.le
        rwa [ENNReal.toReal_ofReal (not_lt.1 h0)] at h4
    obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed (hjo U hU).isClosed_compl (hK.image hj).isClosed
      (disjoint_compl_left_iff_subset.2 (image_mono hKU))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h f (half_pos hε)) (fun L => zero_le)
      fun L => measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω ⊢
    have h2 : μ.real K ≤ ∫ q, f (j q) ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1:ℝ)).indicator hK.measurableSet)
        (Integrable.of_bound (f.continuous.comp hj).aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)) fun q => ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]; exact (hf _).2
      · by_cases hq : q ∈ K
        · rw [indicator_of_mem hq, hf1 (mem_image_of_mem j hq)]; rfl
        · rw [indicator_of_notMem hq]; exact (hf _).1
    have h3 : ∑ i, f (p L ω i) ≤ (hits (w L ω) U : ℝ) := by
      have h4 : ∀ i, f (p L ω i) ≤ if p L ω i ∈ j '' U then (1:ℝ) else 0 := fun i => by
        split_ifs with h5
        · exact (hf _).2
        · exact (hf0 h5).le
      refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
      rw [Finset.sum_boole]
      unfold hits
      rw [Set.ncard_eq_toFinset_card']
      refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
      obtain ⟨q, hq, e⟩ := (Finset.mem_filter.1 hi).2
      rw [Set.mem_toFinset]
      exact ⟨q, hq, hp L ω i q e.symm⟩
    have h5 : ((N L : ℕ) : ℝ)⁻¹ * ∑ i, f (p L ω i) ≤ (hits (w L ω) U : ℝ) / N L := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · intro ε hε
    refine (h 1 hε).congr fun L => ?_
    congr 1
    ext ω
    simp [div_eq_inv_mul]

end Weak

/-! ### The positions of the roots -/

/-- Δ = 1: the position (Re w, Im w) of a root on the sphere; a root at infinity has no position. -/
def posR (p : OnePoint ℂ) : Option (ℝ × ℝ) := p.elim none fun w => some (w.re, w.im)

/-- Δ > 1: the position (Re w mod 2π, Im w) of a root on the cylinder; a root at an end has no position. -/
def posC : ℂ ⊕ Bool → Option (Circ × ℝ) := Sum.elim (fun w => some (((w.re : ℝ) : Circ), w.im)) fun _ => none

/-- 0 ≤ Δ < 1: the position (Re w, Im w mod 2π) of a root on the cylinder; a root at an end has no position. -/
def posP : ℂ ⊕ Bool → Option (ℝ × Circ) := Sum.elim (fun w => some (w.re, ((w.im : ℝ) : Circ))) fun _ => none

/-- The finite positions as points of the sphere, Δ = 1. -/
def sphR (q : ℝ × ℝ) : OnePoint ℂ := ((q.1 + q.2 * Complex.I : ℂ) : OnePoint ℂ)

/-- The finite positions as points of the sphere, coordinates (angle, height). -/
def sphC (q : Circ × ℝ) : OnePoint ℂ := (zC q.1 q.2 : OnePoint ℂ)

theorem sphR_cont : Continuous sphR := OnePoint.continuous_coe.comp (by fun_prop)

theorem sphR_open : IsOpenMap sphR := by
  have h1 : IsOpenMap fun q : ℝ × ℝ => (q.1 + q.2 * Complex.I : ℂ) := by
    have h2 := Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap
    convert h2 using 1
    funext q
    exact (Complex.equivRealProd_symm_apply q).symm
  exact OnePoint.isOpenMap_coe.comp h1

theorem posR_sph {p : OnePoint ℂ} {q : ℝ × ℝ} (h : p = sphR q) : posR p = some q := by
  subst h
  change some ((q.1 + q.2 * Complex.I : ℂ).re, (q.1 + q.2 * Complex.I : ℂ).im) = some q
  simp

theorem sphC_cont : Continuous sphC := OnePoint.continuous_coe.comp zC_cont

theorem sphC_open : IsOpenMap sphC := by
  refine OnePoint.isOpenMap_coe.comp fun U hU => ?_
  let g : ℂ → Circ × ℝ := fun w => (((Complex.arg w : ℝ) : Circ), -Real.log ‖w‖)
  have hg : ContinuousOn g {w | w ≠ 0} := fun w hw => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
    · exact Complex.continuousAt_arg_coe_angle hw
    · exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hw)).neg
  have h1 : ∀ q : Circ × ℝ, g (zC q.1 q.2) = q := fun q => by
    have h2 := zinv_zeta (.inl q)
    have h3 : zinv (zeta (.inl q)) = .inl (g (zC q.1 q.2)) := by
      change zinv ((zC q.1 q.2 : ℂ) : OnePoint ℂ) = _
      simp [zinv, zC_ne, g]
    exact Sum.inl_injective (h3.symm.trans h2)
  have h4 : ∀ w : ℂ, w ≠ 0 → zC (g w).1 (g w).2 = w := fun w hw => by
    have h2 := zeta_zinv (w : OnePoint ℂ)
    have h3 : zinv (w : OnePoint ℂ) = .inl (g w) := by simp [zinv, hw, g]
    rw [h3] at h2
    exact OnePoint.coe_injective h2
  have h5 : (fun q : Circ × ℝ => zC q.1 q.2) '' U = {w | w ≠ 0} ∩ g ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨zC_ne _ _, by rw [mem_preimage, h1]; exact hq⟩
    · rintro ⟨h6, h7⟩
      exact ⟨g w, h7, h4 w h6⟩
  rw [h5]
  exact hg.isOpen_inter_preimage isOpen_ne hU

theorem zeta_inl {c : Cyl} {q : Circ × ℝ} (h : zeta c = sphC q) : c = .inl q := by
  have h1 : zeta c = zeta (.inl q) := h
  rw [← zinv_zeta c, h1, zinv_zeta]

theorem posC_sph {c : ℂ ⊕ Bool} {q : Circ × ℝ} (h : zeta (cyl c) = sphC q) : posC c = some q := by
  have h1 := zeta_inl h
  rcases c with w | b
  · exact congrArg some (Sum.inl_injective h1)
  · cases h1

theorem posP_sph {c : ℂ ⊕ Bool} {q : ℝ × Circ} (h : zeta (cylP c) = sphC q.swap) : posP c = some q := by
  have h1 := zeta_inl h
  rcases c with w | b
  · have h2 : (((w.im : ℝ) : Circ), w.re) = q.swap := Sum.inl_injective h1
    have h3 : (w.re, ((w.im : ℝ) : Circ)) = q := Prod.swap_injective h2
    exact congrArg some h3
  · cases h1

/-! ### The three geometries -/

section Three
open scoped LogQuad
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℕ} {n : ∀ L, Ω L → ℕ}

/-- Δ = 1: weak convergence in probability on the sphere gives the hypothesis on the roots. -/
theorem rootsTo_R (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {r : ∀ L ω, Fin (n L ω) → OnePoint ℂ}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ p, f p ∂(rootM (N L) (r L ω)) - ∫ p, f p ∂(μ.map sphR)|}) atTop (𝓝 0)) :
    RootsTo P N (fun L ω i => posR (r L ω i)) μ := by
  refine rootsTo_of_weak sphR_cont sphR_open μ (fun L ω i q hq => posR_sph hq) fun f ε hε => (h f hε).congr fun L => ?_
  simp only [integral_rootM _ _ f.continuous.measurable,
    integral_map sphR_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]

/-- Δ > 1: the same for the images e^{iw} of the points of the cylinder. -/
theorem rootsTo_C (μ : Measure (Circ × ℝ)) [IsFiniteMeasure μ] {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N L) (cyl ∘ r L ω)) - ∫ q, f (zeta q) ∂(μ.map fun q => (Sum.inl q : Cyl))|}) atTop (𝓝 0)) :
    RootsTo P N (fun L ω i => posC (r L ω i)) μ := by
  refine rootsTo_of_weak sphC_cont sphC_open μ (p := fun L ω i => zeta (cyl (r L ω i))) (fun L ω i q hq => posC_sph hq)
    fun f ε hε => (h f hε).congr fun L => ?_
  have hm : Measurable fun q => f (zeta q) := f.continuous.measurable.comp zeta_meas
  simp only [integral_rootM _ _ hm, integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- 0 ≤ Δ < 1: the same with the coordinates (Re w, Im w mod 2π). -/
theorem rootsTo_P (μ : Measure (ℝ × Circ)) [IsFiniteMeasure μ] {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N L) (cylP ∘ r L ω)) - ∫ q, f (zeta q) ∂(μ.map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0)) : RootsTo P N (fun L ω i => posP (r L ω i)) μ := by
  refine rootsTo_of_weak (j := fun q => sphC q.swap) (sphC_cont.comp continuous_swap)
    (sphC_open.comp (Homeomorph.prodComm ℝ Circ).isOpenMap) μ (p := fun L ω i => zeta (cylP (r L ω i)))
    (fun L ω i q hq => posP_sph hq) fun f ε hε => (h f hε).congr fun L => ?_
  have hm : Measurable fun q => f (zeta q) := f.continuous.measurable.comp zeta_meas
  have hi : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  simp only [integral_rootM _ _ hm, integral_map hi.aemeasurable hm.aestronglyMeasurable]
  rfl

end Three

#print axioms rootsTo_of_weak
#print axioms rootsTo_R
#print axioms rootsTo_C
#print axioms rootsTo_P

end XXZ.AnnalsGibbs.TBA.Asg
end
