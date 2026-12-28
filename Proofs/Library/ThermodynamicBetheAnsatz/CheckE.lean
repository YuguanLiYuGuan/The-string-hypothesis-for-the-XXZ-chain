import AnnalsGibbs.ClaudeTBABareE
import AnnalsGibbs.ClaudeTBAAsgW
import AnnalsGibbs.ClaudeTBAThmA
import AnnalsGibbs.ClaudeTBAThmR
import AnnalsGibbs.ClaudeTBALarge

/-!
The energy from the rapidities (14_limits.tex, end of Section 7.1) for the measures μ_L = (rL)⁻¹ Σ_i δ_{w_i} of (1.3).  The
roots at infinity, or at the two ends of the cylinder, belong to μ_L, and the bare energy (7.1) has the value zero there.  The
inputs are those of Theorem A(i) and the convergence of E_ψ/L to e = -P_b in probability, where E_ψ is the eigenvalue of 𝐇.

Theorem A(i) concerns continuous functions on the sphere, while `CutEnergy.in_probability` uses the weak topology of the finite
measures on the space of the finite rapidities.  The limiting measure has no mass at infinity or at the two ends.  Therefore the
first convergence implies the second for the restrictions of μ_L to the finite rapidities.

For Δ = cos πα with 1/2 < α < 1 the roots are the translates by iπ of the roots at 1-α, as in Definition 1.1, and the statement
follows from the one at 1-α.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Topology BoundedContinuousFunction Real

namespace XXZ.AnnalsGibbs.TBA.Raw
open Lim Asg
open Axis (Cyl conjCyl)
open scoped LogQuad

/-! ### Restriction to an open subset of a compact space -/

section Likely
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- The sets of pairs (L,ω) whose sections have P_L-probability tending to one. -/
def likely (P : ∀ L, Measure (Ω L)) : Filter (Σ L, Ω L) where
  sets := {S | Tendsto (fun L => P L {ω | (⟨L, ω⟩ : Σ L, Ω L) ∉ S}) atTop (𝓝 0)}
  univ_sets := by
    have h : ∀ L, {ω : Ω L | (⟨L, ω⟩ : Σ L, Ω L) ∉ (univ : Set (Σ L, Ω L))} = ∅ := fun L => by ext; simp
    simp only [mem_ofPred_eq, h, measure_empty]
    exact tendsto_const_nhds
  sets_of_superset := fun {S T} hS hT =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le) fun L =>
      measure_mono fun ω h h' => h (hT h')
  inter_sets := fun {S T} hS hT => by
    have h1 := Tendsto.add hS hT
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L => ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω h
    by_contra hc
    rw [mem_union, not_or] at hc
    exact h ⟨not_not.1 hc.1, not_not.1 hc.2⟩

/-- Convergence of real functions along this filter is convergence in probability. -/
theorem tendsto_likely (P : ∀ L, Measure (Ω L)) {X : ∀ L, Ω L → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |X L ω - a|}) atTop (𝓝 0)) :
    Tendsto (fun p : Σ L, Ω L => X p.1 p.2) (likely P) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  change Tendsto _ _ _
  refine (h ε hε).congr fun L => ?_
  congr 1
  ext ω
  simp [Real.dist_eq]

end Likely

section Open
variable {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {j : Y → Z}

/-- The extension by zero of a continuous function with compact support is continuous. -/
theorem extend_cont [T2Space Z] (hj : IsOpenEmbedding j) {u : Y → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Continuous (Function.extend j u 0) :=
  continuous_of_tsupport fun x h => by
    obtain ⟨y, -, rfl⟩ := hc.tsupport_extend_zero_subset hj.continuous h
    rw [← hj.continuousAt_iff, Function.extend_comp hj.injective]
    exact hu.continuousAt

/-- The integral of the extension by zero is the integral against the restriction of the measure. -/
theorem integral_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hj : IsOpenEmbedding j) (M : Measure Z)
    (u : Y → E) : ∫ q, Function.extend j u 0 q ∂M = ∫ y, u y ∂(M.comap j) := by
  have he := hj.measurableEmbedding
  have h1 : ∫ y, u y ∂(M.comap j) = ∫ y, (Function.extend j u 0) (j y) ∂(M.comap j) := by
    simp only [hj.injective.extend_apply]
  rw [h1, ← he.integral_map, he.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx ⟨y, hy⟩

/-- The restriction of a finite measure on Z to the open subset Y. -/
def openPart (hj : IsOpenEmbedding j) (M : Measure Z) [IsFiniteMeasure M] : FiniteMeasure Y :=
  ⟨M.comap j, ⟨by rw [hj.measurableEmbedding.comap_apply]; exact measure_lt_top _ _⟩⟩

theorem openPart_coe (hj : IsOpenEmbedding j) (M : Measure Z) [IsFiniteMeasure M] :
    (openPart hj M : Measure Y) = M.comap j := rfl

/-- A bounded continuous function g on Y differs from the restriction of a continuous function F on the compact space Z by at most
‖g‖V, where V ≥ 0 is continuous on Z and has a small integral. -/
theorem exists_cutoff [T2Space Y] [LocallyCompactSpace Y] [CompactSpace Z] [T2Space Z] (hj : IsOpenEmbedding j) (ν : Measure Y)
    [IsFiniteMeasure ν] [ν.Regular] (g : Y →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ F V : C(Z, ℝ), ∫ y, V (j y) ∂ν < η ∧
      (∀ μ : Measure Y, IsFiniteMeasure μ → |(∫ y, g y ∂μ) - ∫ y, F (j y) ∂μ| ≤ ‖g‖ * ∫ y, V (j y) ∂μ) ∧
      ∀ M : Measure Z, IsFiniteMeasure M →
        ∫ y, F (j y) ∂(M.comap j) = ∫ q, F q ∂M ∧ ∫ y, V (j y) ∂(M.comap j) ≤ ∫ q, V q ∂M := by
  obtain ⟨K, -, hK, hKη⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨χ, hχ1, -, hχc, hχ⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hF := extend_cont hj (u := fun y => g y * χ y) (g.continuous.mul χ.continuous) hχc.mul_left
  have hX := extend_cont hj (u := fun y => χ y) χ.continuous hχc
  let F : C(Z, ℝ) := ⟨_, hF⟩
  let V : C(Z, ℝ) := ⟨fun q => 1 - Function.extend j (fun y => χ y) 0 q, continuous_const.sub hX⟩
  have hFj : ∀ y, F (j y) = g y * χ y := fun y => hj.injective.extend_apply (fun y => g y * χ y) 0 y
  have hVj : ∀ y, V (j y) = 1 - χ y := fun y => congrArg (1 - ·) (hj.injective.extend_apply (fun y => χ y) 0 y)
  have hV0 : ∀ q, 0 ≤ V q := fun q => by
    by_cases hq : ∃ y, j y = q
    · obtain ⟨y, rfl⟩ := hq
      rw [hVj]; linarith [(hχ y).2]
    · change 0 ≤ 1 - Function.extend j (fun y => χ y) 0 q
      rw [Function.extend_apply' _ _ _ hq]; simp
  have hV1 : ∀ y, V (j y) ≤ 1 := fun y => by rw [hVj]; linarith [(hχ y).1]
  have iV : ∀ (μ : Measure Y) [IsFiniteMeasure μ], Integrable (fun y => V (j y)) μ := fun μ _ =>
    Integrable.of_bound (V.continuous.comp hj.continuous).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hV0 _)]; exact hV1 y)
  refine ⟨F, V, ?_, fun μ _ => ?_, fun M _ => ⟨?_, ?_⟩⟩
  · have hs : MeasurableSet (univ \ K) := MeasurableSet.univ.diff hK.measurableSet
    have h2 : ∫ y, V (j y) ∂ν ≤ ν.real (univ \ K) := by
      rw [← integral_indicator_one hs]
      refine integral_mono (iV ν) ((integrable_const (1:ℝ)).indicator hs) fun y => ?_
      beta_reduce
      by_cases hy : y ∈ K
      · rw [indicator_of_notMem (show y ∉ univ \ K from fun h => h.2 hy), hVj, hχ1 hy]; simp
      · rw [indicator_of_mem (show y ∈ univ \ K from ⟨mem_univ _, hy⟩)]; exact hV1 y
    refine h2.trans_lt ?_
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hKη
  · have i1 : Integrable (fun y => g y) μ := g.integrable μ
    have i2 : Integrable (fun y => F (j y)) μ := by
      refine Integrable.of_bound (F.continuous.comp hj.continuous).aestronglyMeasurable ‖g‖ (ae_of_all _ fun y => ?_)
      rw [hFj, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (g.norm_coe_le_norm y)
      rw [Real.norm_of_nonneg (hχ y).1]; exact (hχ y).2
    rw [← integral_sub i1 i2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iV μ).const_mul _) (ae_of_all _ fun y => ?_)
    have h1 : 0 ≤ 1 - χ y := by linarith [(hχ y).2]
    rw [hFj, hVj, show g y - g y * χ y = g y * (1 - χ y) by ring, norm_mul, Real.norm_of_nonneg h1]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm y) h1
  · have h1 := integral_extend hj M (fun y => g y * χ y)
    simp only [hFj]
    exact h1.symm
  · rw [← hj.measurableEmbedding.integral_map (g := fun q => V q), hj.measurableEmbedding.map_comap]
    exact setIntegral_le_integral (Integrable.of_bound V.continuous.aestronglyMeasurable ‖V‖
      (ae_of_all _ fun q => V.norm_coe_le_norm q)) (ae_of_all _ hV0)

/-- Let j be an open embedding of Y into a compact space Z and let ν be a finite measure on Y.  If ∫ f dM_L → ∫ f(j(y)) dν in
probability for every continuous f on Z, then the restrictions of M_L to Y converge to ν weakly on Y, in probability. -/
theorem weak_openPart [T2Space Y] [LocallyCompactSpace Y] [CompactSpace Z] [T2Space Z] {Ω : ℕ → Type*}
    [∀ L, MeasurableSpace (Ω L)] (hj : IsOpenEmbedding j) (P : ∀ L, Measure (Ω L)) (ν : FiniteMeasure Y) [(ν : Measure Y).Regular]
    (M : ∀ L, Ω L → Measure Z) [∀ L ω, IsFiniteMeasure (M L ω)]
    (h : ∀ (f : C(Z, ℝ)) {ε : ℝ}, 0 < ε →
      Tendsto (fun L => P L {ω | ε ≤ |∫ q, f q ∂(M L ω) - ∫ y, f (j y) ∂(ν : Measure Y)|}) atTop (𝓝 0)) :
    ∀ O ∈ 𝓝 ν, Tendsto (fun L => P L {ω | openPart hj (M L ω) ∉ O}) atTop (𝓝 0) := by
  have key : Tendsto (fun p : Σ L, Ω L => openPart hj (M p.1 p.2)) (likely P) (𝓝 ν) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg : 0 < ‖g‖ + 1 := by positivity
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ‖g‖ * (3 * η) ≤ ε / 2 := by
      refine ⟨ε / (6 * (‖g‖ + 1)), by positivity, ?_⟩
      rw [show ‖g‖ * (3 * (ε / (6 * (‖g‖ + 1)))) = (‖g‖ / (‖g‖ + 1)) * (ε / 2) by field_simp; ring]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hg).2 (by linarith))
    obtain ⟨F, V, hV, b1, b2⟩ := exists_cutoff hj (ν : Measure Y) g hη
    have c1 := tendsto_likely P (X := fun L ω => ∫ q, F q ∂(M L ω)) fun ε hε => h F hε
    have c2 := tendsto_likely P (X := fun L ω => ∫ q, V q ∂(M L ω)) fun ε hε => h V hε
    filter_upwards [(Metric.tendsto_nhds.1 c1) (ε/2) (by positivity), (Metric.tendsto_nhds.1 c2) η hη] with p h2 h3
    rw [Real.dist_eq] at h2 h3 ⊢
    rw [openPart_coe]
    have b3 := b1 _ (openPart hj (M p.1 p.2)).2
    have b4 := b1 (ν : Measure Y) inferInstance
    obtain ⟨b5, b6⟩ := b2 (M p.1 p.2) inferInstance
    change |(∫ y, g y ∂((M p.1 p.2).comap j)) - ∫ y, F (j y) ∂((M p.1 p.2).comap j)| ≤
      ‖g‖ * ∫ y, V (j y) ∂((M p.1 p.2).comap j) at b3
    rw [b5] at b3
    have b7 : ‖g‖ * ∫ y, V (j y) ∂((M p.1 p.2).comap j) ≤ ‖g‖ * (2 * η) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 h3).2]) (norm_nonneg _)
    have b8 : ‖g‖ * ∫ y, V (j y) ∂(ν : Measure Y) ≤ ‖g‖ * η := mul_le_mul_of_nonneg_left hV.le (norm_nonneg _)
    have a1 := abs_le.1 b3
    have a2 := abs_le.1 b4
    have a3 := abs_lt.1 h2
    have a4 : ‖g‖ * (2 * η) + ‖g‖ * η ≤ ε / 2 := by linarith
    refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  intro O hO
  exact key hO

end Open

/-! ### The bare energy with value zero at infinity and at the two ends -/

/-- (7.1) restricted to |Re w| ≥ δ, on the sphere, with the value zero at infinity; Δ = 1. -/
def cutR (δ : ℝ) (p : OnePoint ℂ) : ℂ := p.elim 0 (cut (bare phiR 1 1) (fun w => |w.re|) δ)

/-- (7.1) restricted to dist(Re w, 2πℤ) ≥ δ, on the cylinder, with the value zero at the two ends; Δ > 1, t = arcosh Δ. -/
def cutC (t δ : ℝ) : Cyl → ℂ := Sum.elim (cut (bareC t) (fun p => ‖p.1‖) δ) fun _ => 0

/-- (7.1) restricted to |Re w| ≥ δ, on the cylinder, with the value zero at the two ends; Δ = cos t. -/
def cutP (t δ : ℝ) : Cyl → ℂ := Sum.elim (fun q => cut (bareP t) (fun p => |p.1|) δ q.swap) fun _ => 0

theorem cutR_root (δ : ℝ) (w : ℂ) : cutR δ (w : OnePoint ℂ) = if δ ≤ |w.re| then bare phiR 1 1 w else 0 := rfl

theorem cutR_infty (δ : ℝ) : cutR δ OnePoint.infty = 0 := rfl

theorem cutC_root (t δ : ℝ) (w : ℂ) :
    cutC t δ (cyl (.inl w)) = if δ ≤ ‖((w.re : ℝ) : Circ)‖ then bare phiT (Real.sinh t) t w else 0 := by
  change (if δ ≤ ‖((w.re : ℝ) : Circ)‖ then bareC t (((w.re : ℝ) : Circ), w.im) else 0) = _
  rw [bareC_coe, Complex.re_add_im]

theorem cutC_end (t δ : ℝ) (i : Bool) : cutC t δ (cyl (.inr i)) = 0 := rfl

theorem cutP_root (t δ : ℝ) (w : ℂ) :
    cutP t δ (cylP (.inl w)) = if δ ≤ |w.re| then bare phiH (Real.sin t) t w else 0 := by
  change (if δ ≤ |w.re| then bareP t (w.re, ((w.im : ℝ) : Circ)) else 0) = _
  rw [bareP_coe, Complex.re_add_im]

theorem cutP_end (t δ : ℝ) (i : Bool) : cutP t δ (cylP (.inr i)) = 0 := rfl

theorem cutR_extend (u : ℂ → ℂ) (p : OnePoint ℂ) : Function.extend ((↑) : ℂ → OnePoint ℂ) u 0 p = p.elim 0 u := by
  induction p using OnePoint.rec with
  | infty => rw [Function.extend_apply' _ _ _ (by rintro ⟨w, hw⟩; exact OnePoint.coe_ne_infty _ hw)]; rfl
  | coe w => rw [OnePoint.coe_injective.extend_apply]; rfl

theorem cutR_meas {δ : ℝ} (hδ : 0 < δ) : Measurable (cutR δ) := by
  have h1 : Measurable (cut (bare phiR 1 1) (fun w => |w.re|) δ) := cut_meas (by fun_prop) bareR_cont hδ
  have h2 := OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurable_extend h1 (measurable_const (a := (0:ℂ)))
  convert h2 using 1
  funext p
  exact (cutR_extend _ p).symm

theorem cutC_meas (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : Measurable (cutC t δ) :=
  Measurable.sumElim (cut_meas (by fun_prop) (bareC_cont t) hδ) measurable_const

theorem cutP_meas (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : Measurable (cutP t δ) := by
  have h1 : Measurable (cut (bareP t) (fun p => |p.1|) δ) := cut_meas (by fun_prop) (bareP_cont t) hδ
  exact Measurable.sumElim (h1.comp measurable_swap) measurable_const

/-- The integral of a complex function against (rL)⁻¹ Σ_i δ_{w_i}. -/
theorem integral_rootMc {E : Type*} [MeasurableSpace E] {n : ℕ} (N : ℕ) (r : Fin n → E) {f : E → ℂ} (hf : Measurable f) :
    ∫ p, f p ∂(rootM N r) = (N:ℂ)⁻¹ * ∑ i, f (r i) := by
  unfold rootM
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure fun i _ => integrable_dirac' hf.stronglyMeasurable (by simp)]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable]
  rw [NNReal.smul_def, Complex.real_smul]
  push_cast
  rfl

/-- For δ > 0 the integral of (7.1) over |Re w| ≥ δ is (rL)⁻¹ times the sum over the roots, Δ = 1. -/
theorem integral_cutR {n : ℕ} (N : ℕ) (r : Fin n → OnePoint ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ p, cutR δ p ∂(rootM N r) = (N:ℂ)⁻¹ * ∑ i, cutR δ (r i) := integral_rootMc N r (cutR_meas hδ)

/-- For δ > 0 the integral of (7.1) over dist(Re w, 2πℤ) ≥ δ is (rL)⁻¹ times the sum over the roots, Δ > 1. -/
theorem integral_cutC {n : ℕ} (N : ℕ) (r : Fin n → ℂ ⊕ Bool) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ c, cutC t δ c ∂(rootM N (cyl ∘ r)) = (N:ℂ)⁻¹ * ∑ i, cutC t δ (cyl (r i)) := integral_rootMc N _ (cutC_meas t hδ)

/-- For δ > 0 the integral of (7.1) over |Re w| ≥ δ is (rL)⁻¹ times the sum over the roots, Δ < 1. -/
theorem integral_cutP {n : ℕ} (N : ℕ) (r : Fin n → ℂ ⊕ Bool) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ c, cutP t δ c ∂(rootM N (cylP ∘ r)) = (N:ℂ)⁻¹ * ∑ i, cutP t δ (cylP (r i)) := integral_rootMc N _ (cutP_meas t hδ)

/-! ### The sphere and the cylinder -/

theorem sphC_openEmbedding : IsOpenEmbedding sphC :=
  .of_continuous_injective_isOpenMap sphC_cont (fun q _ h => Sum.inl_injective (zeta_inl (c := .inl q) h)) sphC_open

theorem zeta_embedding : MeasurableEmbedding zeta :=
  (MeasurableEquiv.mk ⟨zeta, zinv, zinv_zeta, zeta_zinv⟩ zeta_meas zinv_meas).measurableEmbedding

theorem sphP_openEmbedding : IsOpenEmbedding fun q : ℝ × Circ => sphC q.swap :=
  sphC_openEmbedding.comp (Homeomorph.prodComm ℝ Circ).isOpenEmbedding

theorem integral_openPart_R (M : Measure (OnePoint ℂ)) [IsFiniteMeasure M] (δ : ℝ) :
    ∫ w, cut (bare phiR 1 1) (fun w => |w.re|) δ w ∂(openPart OnePoint.isOpenEmbedding_coe M : Measure ℂ) =
      ∫ p, cutR δ p ∂M := by
  rw [openPart_coe, ← integral_extend OnePoint.isOpenEmbedding_coe]
  simp only [cutR_extend]
  rfl

theorem integral_openPart_C (M : Measure Cyl) [IsFiniteMeasure M] (t δ : ℝ) :
    ∫ q, cut (bareC t) (fun p => ‖p.1‖) δ q ∂(openPart sphC_openEmbedding (M.map zeta) : Measure (Circ × ℝ)) =
      ∫ c, cutC t δ c ∂M := by
  rw [openPart_coe, ← integral_extend sphC_openEmbedding, zeta_embedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  rcases c with q | i
  · exact sphC_openEmbedding.injective.extend_apply _ 0 q
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨q, hq⟩; cases zeta_inl hq.symm)]; rfl

theorem integral_openPart_P (M : Measure Cyl) [IsFiniteMeasure M] (t δ : ℝ) :
    ∫ q, cut (bareP t) (fun p => |p.1|) δ q ∂(openPart sphP_openEmbedding (M.map zeta) : Measure (ℝ × Circ)) =
      ∫ c, cutP t δ c ∂M := by
  rw [openPart_coe, ← integral_extend sphP_openEmbedding, zeta_embedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  rcases c with q | i
  · exact sphP_openEmbedding.injective.extend_apply _ 0 q.swap
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨q, hq⟩; cases zeta_inl hq.symm)]; rfl

/-! ### The energy from the weak convergence (1.6) -/

section Weak
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) {N : ℕ → ℕ} {n : ∀ L, Ω L → ℕ}

/-- Δ = 1: the energy from the rapidities follows from (1.6) on the sphere and the convergence of the energy per site. -/
theorem energy_weak_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ) (e : ∀ L, Ω L → ℝ)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (N L) (r L ω)) -
      ∫ p, f p ∂(Axis.target volume 1 (fun j x => T j x - holes l T j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => P L {ω | ε <
      |e L ω - energyTBA volume (fun j x => j / (π * (x^2 + (j:ℝ)^2))) 1 (holes l T) T|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖(e L ω : ℂ) - ∫ p, cutR δ p ∂(rootM (N L) (r L ω))‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes l T) T :=
    Axis.equilibrium_competitor lineModel (by rw [hs]; exact hl) (by rw [hs]; exact hT)
  set ρ : ℕ → ℝ → ℝ := fun j x => T j x - holes l T j x with hρ
  have hp : ∀ (j k : ℕ), Measurable fun x : ℝ => (x:ℂ) + (((2*(k:ℝ) - j - 1) * 1 : ℝ):ℂ) * Complex.I := fun j k => by fun_prop
  have hf : IsFiniteMeasure (Axis.target volume 1 ρ fun x v => (x:ℂ) + v * Complex.I) :=
    strT_finite (n := fun j : ℕ => j) (Dn.of_competitor C) hp
  obtain ⟨ν, hν⟩ : ∃ ν : FiniteMeasure ℂ, (ν : Measure ℂ) = Axis.target volume 1 ρ fun x v => (x:ℂ) + v * Complex.I :=
    ⟨⟨_, hf⟩, rfl⟩
  have hc : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  have hmap : Axis.target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) = (ν : Measure ℂ).map (↑) := by
    have a1 := Axis.strM_map (μ := (volume : Measure ℝ)) (1:ℝ) ρ (pt := fun x v : ℝ => (x:ℂ) + v * Complex.I) (by fun_prop)
    have a2 := Axis.strM_map (μ := (volume : Measure ℝ)) (1:ℝ) ρ (pt := fun x v : ℝ => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))
      (hc.continuous.measurable.comp (by fun_prop))
    rw [hν, ← a1, ← a2, Measure.map_map hc.continuous.measurable (by fun_prop)]
    rfl
  have h1 := weak_openPart hc P ν (fun L ω => rootM (N L) (r L ω)) fun f ε hε => by
    have h := hA f hε
    rwa [hmap, integral_map hc.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable] at h
  have h2 := energy_check_isotropic hl hT hν P _ e h1 he hε
  simpa only [integral_openPart_R] using h2

/-- Δ > 1: the energy from the rapidities follows from (1.6) on the cylinder with its two ends and the convergence of the energy
per site. -/
theorem energy_weak_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) (e : ∀ L, Ω L → ℝ)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N L) (cyl ∘ r L ω)) - ∫ q, f (zeta q) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => P L {ω | ε < |e L ω -
      energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (holes l T) T|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖(e L ω : ℂ) -
      ∫ c, cutC (Real.arcosh Δ) δ c ∂(rootM (N L) (cyl ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T := Axis.equilibrium_competitor (circleModel Δ hΔ) hl hT
  set ρ : ℕ → Circ → ℝ := fun j x => T j x - holes l T j x with hρ
  set t := Real.arcosh Δ with ht
  have hp : ∀ (j k : ℕ), Measurable fun x : Circ => (x, (2*(k:ℝ) - j - 1) * t) := fun j k => measurable_id.prodMk measurable_const
  have hf : IsFiniteMeasure (Axis.target volume t ρ fun x v => (x, v)) :=
    strT_finite (n := fun j : ℕ => j) (Dn.of_competitor C) hp
  obtain ⟨ν, hν⟩ : ∃ ν : FiniteMeasure (Circ × ℝ), (ν : Measure (Circ × ℝ)) = Axis.target volume t ρ fun x v => (x, v) :=
    ⟨⟨_, hf⟩, rfl⟩
  have hmap : Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)) = (ν : Measure (Circ × ℝ)).map Sum.inl := by
    rw [hν, ← Axis.strM_map (pt := fun x v => (x, v)) _ _ (by fun_prop),
      ← Axis.strM_map (pt := fun x v => (Sum.inl (x, v) : Cyl)) _ _ measurable_inl, Measure.map_map measurable_inl (by fun_prop)]
    rfl
  have h1 := weak_openPart sphC_openEmbedding P ν (fun L ω => (rootM (N L) (cyl ∘ r L ω)).map zeta) fun f ε hε => by
    have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    have h := hA f hε
    rw [hmap, integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable] at h
    simp only [zeta_embedding.integral_map]
    exact h
  have h2 := energy_check_easyAxis hΔ hl hT hν P _ e h1 he hε
  simpa only [integral_openPart_C] using h2

open Plane in
/-- Δ = cos πα, 0 < α ≤ 1/2: the energy from the rapidities follows from (1.6) on the cylinder with its two ends and the
convergence of the energy per site; N is the number of rows of the table. -/
theorem energy_weak_easyPlane {α : ℝ} {K : ℕ∞} (hL : IsLen α K) (b z : ℝ) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) (e : ∀ L, Ω L → ℝ)
    (hA : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (N L) (cylP ∘ r L ω)) - ∫ q, f (zeta q) ∂((Plane.target α K (rhoE K α b z) (tauE K α b z)).map
        fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => P L {ω | ε < |e L ω - enE K α b z|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖(e L ω : ℂ) - ∫ c, cutP (π*α) δ c ∂(rootM (N L) (cylP ∘ r L ω))‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have hf : IsFiniteMeasure (Plane.target α K (rhoE K α b z) (tauE K α b z)) :=
    strT_finite (Dn_of_competitor hL (eqComp hL b z)) fun i r => measurable_id.prodMk measurable_const
  obtain ⟨ν, hν⟩ : ∃ ν : FiniteMeasure (ℝ × Circ), (ν : Measure (ℝ × Circ)) = Plane.target α K (rhoE K α b z) (tauE K α b z) :=
    ⟨⟨_, hf⟩, rfl⟩
  have hi : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have h1 := weak_openPart sphP_openEmbedding P ν (fun L ω => (rootM (N L) (cylP ∘ r L ω)).map zeta) fun f ε hε => by
    have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    have h := hA f hε
    rw [← hν, integral_map hi.aemeasurable hm.aestronglyMeasurable] at h
    simp only [zeta_embedding.integral_map]
    exact h
  obtain rfl := hL.eq_len
  have h2 := energy_check_easyPlane hL.pos hL.le_half b z hν P _ e h1 he hε
  simpa only [integral_openPart_P] using h2

end Weak

/-! ### The energy from the inputs of Theorem A(i) -/

section Energy
open Plane Ang Smooth Seg
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ}

/-- The two forms of convergence in probability. -/
theorem prob_lt {X : ∀ L, Ω L → ℝ} (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |X L ω|}) atTop (𝓝 0)) (ε : ℝ)
    (hε : 0 < ε) : Tendsto (fun L => P L {ω | ε < |X L ω|}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le) fun L =>
    measure_mono fun ω (hω : ε < |X L ω|) => hω.le

/-- **The energy from the rapidities at Δ = 1** (14_limits.tex, after (7.1)): under the hypotheses of `thmA_isotropic`, if the
eigenvalues E_ψ of 𝐇 satisfy E_ψ/L → e = -P_b(b,z) in probability, then for every ε > 0
lim_{δ↓0} limsup_L P(|E_ψ/L - ∫_{|Re w| ≥ δ} 𝓔(w) dμ_L| > ε) = 0, where 𝓔 is (7.1) with the value zero at infinity. -/
theorem energy_roots_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν e₀ : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    (hb : HasDerivAt (fun b => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (-e₀) b)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : Axis.lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB Axis.lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1)
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) - ∫ p, cutR δ p ∂(rootM (e.r * L) (r L ω))‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  have e1 := neg_injective (((prop_4_3_isotropic hl hT).deriv_b z b).unique hb)
  exact energy_weak_isotropic P (hl z b) (hT z b) r (fun L ω => E L ω / L)
    (thmA_isotropic hl hT hz hd hI e P r hr hν h315).2.2.2 (by rw [e1]; exact prob_lt P hE) hε

/-- **The energy from the rapidities at Δ > 1** (14_limits.tex, after (7.1)): the statement of `energy_roots_isotropic` under the
hypotheses of `thmA_easyAxis`, with the distance of Re w from 0 on the circle ℝ/2πℤ in the cut and the value zero at the two ends
of the cylinder. -/
theorem energy_roots_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν e₀ : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    (hb : HasDerivAt (fun b => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (-e₀) b)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (Axis.circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (Axis.circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutC (Real.arcosh Δ) δ c ∂(rootM (e.r * L) (cyl ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have e1 := neg_injective (((prop_4_3_easyAxis hΔ hl hT).deriv_b z b).unique hb)
  exact energy_weak_easyAxis P hΔ (hl z b) (hT z b) r (fun L ω => E L ω / L)
    (thmA_easyAxis hΔ hl hT hz hd hI e P r hr hν h315).2.2.2 (by rw [e1]; exact prob_lt P hE) hε

/-- **The energy from the rapidities at Δ = cos πα, 0 < α < 1/2 irrational** (14_limits.tex, after (7.1)): the statement of
`energy_roots_isotropic` under the hypotheses of `thmA_irrational`, with the cut |Re w| ≥ δ on the cylinder ℂ/2πiℤ and the value
zero at its two ends. -/
theorem energy_roots_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν e₀ : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (hb : HasDerivAt (fun b => Pr α b z) (-e₀) b) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (e.r * L) (cylP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hL := inf_of_irrational h0 h hi
  have e1 := neg_injective ((hasDerivAt_Pr_b hL b z fun _ => hz).unique hb)
  exact energy_weak_easyPlane P hL b z r (fun L ω => E L ω / L)
    (thmA_irrational P h0 h hi hz hd hI hI0 hId e r hr hν h315).2.2.2 (by rw [e1]; exact prob_lt P hE) hε

/-- **The energy from the rapidities at Δ = cos πα, 0 < α ≤ 1/2 rational** (14_limits.tex, after (7.1)): the statement of
`energy_roots_irrational` under the hypotheses of `thmA_rational`. -/
theorem energy_roots_rational {α : ℝ} {J : ℕ} (hJ : Complete α J) {b z ν e₀ : ℝ}
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (hb : HasDerivAt (fun b => Pr α b z) (-e₀) b) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0)
    (e : Ends) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J)
      fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (e.r * L) (cylP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have e1 := neg_injective ((hasDerivAt_Pr_b hJ.isLen b z (by simp)).unique hb)
  exact energy_weak_easyPlane P hJ.isLen b z r (fun L ω => E L ω / L)
    (thmA_rational P hJ hd hI hI0 hId e r hr hν h315 h523).2.2.2 (by rw [e1]; exact prob_lt P hE) hε

/-! ### Angles 1/2 < α < 1 -/

theorem dlog_H_per (v : ℂ) : logDeriv phiH (v + 2 * π * Complex.I) = logDeriv phiH v := by
  have e1 : Complex.cosh (v/2 + π * Complex.I) = - Complex.cosh (v/2) := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  have e2 : Complex.sinh (v/2 + π * Complex.I) = - Complex.sinh (v/2) := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring
  rw [dlog_H, dlog_H, show (v + 2 * π * Complex.I)/2 = v/2 + π * Complex.I by ring, e1, e2, mul_neg, neg_div_neg_eq]

/-- The function (7.1) for η = it at w + iπ is minus the function (7.1) for η = i(π-t) at w. -/
theorem bare_shift (t : ℝ) (w : ℂ) :
    bare phiH (Real.sin t) t (w + (π:ℝ) * Complex.I) = -bare phiH (Real.sin (π - t)) (π - t) w := by
  unfold bare
  rw [Real.sin_pi_sub, show w + (π:ℝ) * Complex.I + t * Complex.I =
      (w - ((π - t : ℝ) : ℂ) * Complex.I) + 2 * π * Complex.I by push_cast; ring, dlog_H_per,
    show w + (π:ℝ) * Complex.I - t * Complex.I = w + ((π - t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  ring

theorem cutP_shift (t δ : ℝ) (p : ℂ ⊕ Bool) : cutP t δ (cylP (shiftP p)) = -cutP (π - t) δ (cylP p) := by
  rcases p with w | i
  · have h : (w + (π:ℝ) * Complex.I).re = w.re := by simp
    change cutP t δ (cylP (.inl (w + (π:ℝ) * Complex.I))) = _
    rw [cutP_root, cutP_root, h, bare_shift]
    split_ifs
    · rfl
    · exact neg_zero.symm
  · exact neg_zero.symm

/-- The rule of Definition 1.1 for α > 1/2: conjugation by ∏_{2|j} σ_j^z changes 𝐇 at Δ = cos πα to -𝐇 at -Δ = cos π(1-α), so that
-E is the eigenvalue at 1-α for the roots w_i, and the statement at 1-α gives the statement at α for the roots w_i + iπ. -/
theorem energy_large {α : ℝ} {M : ℕ → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) (E : ∀ L, Ω L → ℝ) {ε : ℝ}
    (h : Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((-E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*(1-α)) δ c ∂(rootM (M L) (cylP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (M L) (cylP ∘ shiftP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  have e1 : ∀ L ω, ‖((E L ω / L : ℝ) : ℂ) - ∫ c, cutP (π*α) δ c ∂(rootM (M L) (cylP ∘ shiftP ∘ r L ω))‖ =
      ‖((-E L ω / L : ℝ) : ℂ) - ∫ c, cutP (π*(1-α)) δ c ∂(rootM (M L) (cylP ∘ r L ω))‖ := fun L ω => by
    have e2 := integral_cutP (M L) (shiftP ∘ r L ω) (π*α) hδ'
    have e3 := integral_cutP (M L) (r L ω) (π*(1-α)) hδ'
    have e4 : ∀ i, cutP (π*α) δ (cylP ((shiftP ∘ r L ω) i)) = -cutP (π*(1-α)) δ (cylP (r L ω i)) := fun i => by
      rw [show π*(1-α) = π - π*α by ring]; exact cutP_shift _ _ _
    simp only [e4, Finset.sum_neg_distrib, mul_neg] at e2
    rw [e2, e3, ← norm_neg]
    congr 1
    push_cast
    ring
  simp only [e1]

theorem deriv_neg_b {f : ℝ → ℝ} {e₀ b : ℝ} (hb : HasDerivAt (fun b => f (-b)) (-e₀) b) : HasDerivAt f (-(-e₀)) (-b) := by
  have h1 : HasDerivAt (fun b => f (-b)) (-e₀) (-(-b)) := by rwa [neg_neg]
  have h2 := h1.comp (-b) (hasDerivAt_neg (-b))
  simpa [Function.comp_def] using h2

theorem prob_neg {E : ∀ L, Ω L → ℝ} {e₀ : ℝ}
    (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |-E L ω / L - -e₀|}) atTop (𝓝 0) := by
  have h1 : ∀ L ω, |-E L ω / L - -e₀| = |E L ω / L - e₀| := fun L ω => by
    rw [← abs_neg]; congr 1; ring
  simpa only [h1] using hE ε hε

/-- **The energy from the rapidities at Δ = cos πα, 1/2 < α < 1 irrational**, by the rule of Definition 1.1: the hypotheses of
`thmA_irrational` concern the transformed parameters (1-α, -b, z) and roots w_i, while E_ψ is the eigenvalue of 𝐇 at Δ,
e = -∂_b P_{1-α}(-b,z), and μ_L is the measure of the roots w_i + iπ at α. -/
theorem energy_roots_irrational_large {α : ℝ} (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) {b z ν e₀ : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (hb : HasDerivAt (fun b => Pr (1-α) (-b) z) (-e₀) b)
    {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row (1-α) j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ (1-α) I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)))
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hi' : Irrational (1-α) := by simpa using hi.ratCast_sub 1
  exact energy_large P r E (energy_roots_irrational P (by linarith) (by linarith) hi' hz hd (deriv_neg_b hb) hI hI0 hId e r hr
    hν h315 (fun L ω => -E L ω) (prob_neg P hE) hε)

/-- **The energy from the rapidities at Δ = cos πα, 1/2 < α < 1 rational**: the statement of `energy_roots_irrational_large` under
the hypotheses of `thmA_rational` for the parameters (1-α, -b, z). -/
theorem energy_roots_rational_large {α : ℝ} {J : ℕ} (hJ : Complete (1-α) J) {b z ν e₀ : ℝ}
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (hb : HasDerivAt (fun b => Pr (1-α) (-b) z) (-e₀) b)
    {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row (1-α) j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x,
      HasDerivAt (I j x) (π * XDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j x) 0)
    (e : Ends) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J (1-α) I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)))
    (h523 : LimitDp (1-α) (π * (row (1-α) J).c) (calP ((row (1-α) J).u + (row (1-α) J).v : ℕ) (I J)
      fun x => TE (1-α) (-b) z J x - rhoE J (1-α) (-b) z J x - tauE J (1-α) (-b) z x) P (fun L => ((e.r * L : ℕ) : ℝ))
        fun L ω => Qplane (r L ω))
    (E : ∀ L, Ω L → ℝ) (hE : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |E L ω / L - e₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => P L {ω | ε < ‖((E L ω / L : ℝ) : ℂ) -
      ∫ c, cutP (π*α) δ c ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω))‖}) atTop) (𝓝[>] 0) (𝓝 0) :=
  energy_large P r E (energy_roots_rational P hJ hd (deriv_neg_b hb) hI hI0 hId e r hr hν h315 h523
    (fun L ω => -E L ω) (prob_neg P hE) hε)

end Energy

#print axioms energy_roots_isotropic
#print axioms energy_roots_easyAxis
#print axioms energy_roots_irrational
#print axioms energy_roots_rational
#print axioms energy_roots_irrational_large
#print axioms energy_roots_rational_large
end XXZ.AnnalsGibbs.TBA.Raw
end
