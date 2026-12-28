import AnnalsGibbs.ClaudeTBAAsgW
import AnnalsGibbs.ClaudeTBAThmA
import AnnalsGibbs.ClaudeTBAThmR
import AnnalsGibbs.ClaudeTBALarge

/-!
Theorem A(ii) of 01_statement.tex for Δ ≥ 1 and 0 ≤ Δ < 1, from Theorem A(i).

For periodic ends the strings use all roots.  For open ends (r = 2) every root has the two lifts w and -w; the strings use the
lifts with Re w > 0 (0 < Re w < π on the circle), and the centre measures per site converge to 2ρ_j dx there
(`CoveredBy.cen_open`, `CoveredBy.cen_openC`).  For 1/2 < α < 1 see `assigned_large`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw Axis Lim

/-! ### The centres of the physical roots -/

/-- The centres on ℝ: all x for periodic ends, x > 0 for open ends. -/
def halfR : Ends → Set ℝ
  | .per _ _ => univ
  | .op _ _ => Ioi 0

/-- The centres on ℝ/2πℤ: all x for periodic ends, 0 < x < π for open ends. -/
def halfC : Ends → Set Circ
  | .per _ _ => univ
  | .op _ _ => (fun x : ℝ => (x : Circ)) '' Ioo 0 π

theorem halfR_open (e : Ends) : IsOpen (halfR e) := by
  cases e with
  | per _ _ => exact isOpen_univ
  | op _ _ => exact isOpen_Ioi

theorem halfR_null (e : Ends) : volume (frontier (halfR e)) = 0 := by
  cases e with
  | per _ _ => change volume (frontier univ) = 0; rw [frontier_univ, measure_empty]
  | op _ _ => change volume (frontier (Ioi 0)) = 0; rw [frontier_Ioi, measure_singleton]

theorem halfC_open (e : Ends) : IsOpen (halfC e) := by
  cases e with
  | per _ _ => exact isOpen_univ
  | op _ _ => exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem halfC_null (e : Ends) : volume (frontier (halfC e)) = 0 := by
  cases e with
  | per _ _ => change volume (frontier univ) = 0; rw [frontier_univ, measure_empty]
  | op gm gp =>
    have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
    have h1 : closure (halfC (.op gm gp)) ⊆ (fun x : ℝ => (x : Circ)) '' Icc 0 π :=
      closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hc).isClosed
    have h2 : frontier (halfC (.op gm gp)) ⊆ (fun x : ℝ => (x : Circ)) '' {0, π} := by
      rw [(halfC_open _).frontier_eq]
      rintro y ⟨hy, hn⟩
      obtain ⟨x, hx, rfl⟩ := h1 hy
      refine ⟨x, ?_, rfl⟩
      by_contra h3
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
      exact hn ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm h3.1), lt_of_le_of_ne hx.2 h3.2⟩, rfl⟩
    exact measure_mono_null h2 (((toFinite _).image _).measure_zero _)

/-- The integral over the half circle is the integral over 0 < x < π. -/
theorem halfC_integral (gm gp : ℝ) (g : Circ → ℝ) : ∫ x in halfC (.op gm gp), g x = ∫ x in Ioo 0 π, g (x : Circ) := by
  have hc : Measurable fun x : ℝ => (x : Circ) := (AddCircle.continuous_mk' _).measurable
  have h2 : MeasurableSet (halfC (.op gm gp)) := (halfC_open _).measurableSet
  have hpi := Real.pi_pos
  have h3 : Ioc 0 (0 + 2*π) ∩ (fun x : ℝ => (x : Circ)) ⁻¹' halfC (.op gm gp) = Ioo 0 π := by
    ext x
    constructor
    · rintro ⟨hx, ⟨y, hy, e⟩⟩
      have h4 : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2*π) (a := 0) ⟨hy.1, by linarith [hy.2]⟩ hx).1 e
      exact h4 ▸ hy
    · intro hx
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, ⟨x, hx, rfl⟩⟩
  rw [← integral_indicator h2, ← AddCircle.integral_preimage (2*π) 0, ← h3, ← setIntegral_indicator (hc h2)]
  rfl

/-! ### The string measure as a measure on the positions -/

section Map
variable {ι X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']

theorem strT_map (μ : Measure X) (n : ι → ℕ) {pt : ι → ℕ → X → Y} (ρ : ι → X → ℝ) (hp : ∀ i k, Measurable (pt i k)) {g : Y → Y'}
    (hg : Measurable g) : (strT μ n pt ρ).map g = strT μ n (fun i k x => g (pt i k x)) ρ := by
  unfold strT
  rw [Measure.map_sum hg.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_finset_sum hg.aemeasurable]
  exact Finset.sum_congr rfl fun k _ => Measure.map_map hg (hp i k)

end Map

/-- The heights θ_{j,k} = (2k-j-1)t of the strings for Δ ≥ 1. -/
def axisH (t : ℝ) (j k : ℕ) : ℝ := (2 * (k:ℝ) - j - 1) * t

theorem target_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (t : ℝ) (ρ : ℕ → X → ℝ)
    {g : X × ℝ → Y} (hg : Measurable g) :
    Axis.target μ t ρ (fun x v => g (x, v)) = (strP μ (fun j : ℕ => j) (axisH t) ρ).map g :=
  (strT_map μ (fun j : ℕ => j) ρ (fun _ _ => measurable_id.prodMk measurable_const) hg).symm

/-! ### Theorem A(ii) from the weak convergence -/

section Assign
open scoped LogQuad
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}

/-- Δ = 1: strings with the properties of Theorem A(ii) from the weak convergence (1.6) in probability. -/
theorem assigned_R (e : Ends) (t : ℝ) {ρ : ℕ → ℝ → ℝ} (hD : Dn volume (fun j : ℕ => j) ρ)
    {r : ∀ L ω, Fin (n L ω) → OnePoint ℂ}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(Axis.target volume t ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun j : ℕ => j) (axisH t) ρ (halfR e) fun L ω i => posR (r L ω i) := by
  have : IsFiniteMeasure (strP volume (fun j : ℕ => j) (axisH t) ρ) := strT_finite hD fun _ _ => strP_meas _ _
  refine assigned e.r_pos (rootsTo_R _ ?_) hD (halfR_open e) (halfR_null e)
  rw [← target_map volume t ρ sphR_cont.measurable]
  exact h

/-- Δ > 1: the same on the cylinder ℂ/2πℤ. -/
theorem assigned_C (e : Ends) (t : ℝ) {ρ : ℕ → Circ → ℝ} (hD : Dn volume (fun j : ℕ => j) ρ)
    {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
        ∫ q, f (zeta q) ∂(Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun j : ℕ => j) (axisH t) ρ (halfC e) fun L ω i => posC (r L ω i) := by
  have : IsFiniteMeasure (strP volume (fun j : ℕ => j) (axisH t) ρ) := strT_finite hD fun _ _ => strP_meas _ _
  refine assigned e.r_pos (rootsTo_C _ ?_) hD (halfC_open e) (halfC_null e)
  rw [← target_map volume t ρ measurable_inl]
  exact h

/-- 0 ≤ Δ < 1: the same on the cylinder ℂ/2πiℤ, for all species of the table. -/
theorem assigned_P (e : Ends) {α : ℝ} {K : ℕ∞} {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hD : Dn volume (fun i : Plane.Sp K => i.1.len α) fun i => Plane.spd ρ τ i.1) {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((Plane.target α K ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun i : Plane.Sp K => i.1.len α) (fun i k => ((Plane.angle α i.1 k : ℝ) : Circ))
      (fun i => Plane.spd ρ τ i.1) (halfR e) fun L ω i => posP (r L ω i) := by
  have : IsFiniteMeasure (strP volume (fun i : Plane.Sp K => i.1.len α) (fun i k => ((Plane.angle α i.1 k : ℝ) : Circ))
      fun i => Plane.spd ρ τ i.1) := strT_finite hD fun _ _ => measurable_id.prodMk measurable_const
  exact assigned e.r_pos (rootsTo_P _ h) hD (halfR_open e) (halfR_null e)

/-- 1/2 < α < 1: if (1.6) holds at 1 - α in the variable w, the points w + iπ form strings with the lengths and angles of
Definition 1.1 at α, and the densities are those at 1 - α. -/
theorem assigned_large (e : Ends) {α : ℝ} (hα : 1/2 < α) {K : ℕ∞} {ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hD : Dn volume (fun i : Plane.Sp K => i.1.len (1-α)) fun i => Plane.spd ρ τ i.1) {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((Plane.target (1-α) K ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun i : Plane.Sp K => Ang.lenR α i.1) (fun i k => ((Ang.angleR α i.1 k : ℝ) : Circ))
      (fun i => Plane.spd ρ τ i.1) (halfR e) fun L ω i => posP (Ang.shiftP (r L ω i)) := by
  have e1 : (fun i : Plane.Sp K => Ang.lenR α i.1) = fun i => i.1.len (1-α) :=
    funext fun i => ite_eq_right (not_le.2 hα)
  have hD' : Dn volume (fun i : Plane.Sp K => Ang.lenR α i.1) fun i => Plane.spd ρ τ i.1 := by rw [e1]; exact hD
  have : IsFiniteMeasure (strP volume (fun i : Plane.Sp K => Ang.lenR α i.1) (fun i k => ((Ang.angleR α i.1 k : ℝ) : Circ))
      fun i => Plane.spd ρ τ i.1) := strT_finite hD' fun _ _ => measurable_id.prodMk measurable_const
  exact assigned e.r_pos (rootsTo_P _ fun f ε hε => Ang.strings_large P hα (fun L => e.r * L) r h f hε) hD' (halfR_open e)
    (halfR_null e)

end Assign

/-! ### The limits of the centre measures for the two kinds of ends -/

section Centres
variable {Z ι : Type*} [MetricSpace Z] {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
  {n : ∀ L, Ω L → ℕ} {len : ι → ℕ} {hgt : ι → ℕ → Z}

/-- Periodic ends: L⁻¹ Σ_s f(c_s) → ∫ f ρ_i dx in probability, the sum over the strings s of type i. -/
theorem CoveredBy.cen_per {tw : ℂ} {h0 : tw ≠ 0} {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)}
    {S : ∀ L ω, Strings len ℝ (n L ω)} (h : CoveredBy P (Ends.per tw h0).r volume len hgt ρ (halfR (.per tw h0)) w S)
    {i : ι} (hi : 1 ≤ len i) (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(S L ω).sum i f / L - ∫ x, f x * ρ i x|}) atTop (𝓝 0) := by
  have h1 := h.cen i hi f ε hε
  simpa only [Ends.r, halfR, Nat.cast_one, one_mul, setIntegral_univ] using h1

/-- Open ends: L⁻¹ Σ_s f(c_s) → 2 ∫_{x>0} f ρ_i dx in probability, the sum over the strings s of type i. -/
theorem CoveredBy.cen_open {gm gp : ℝ} {ρ : ι → ℝ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)}
    {S : ∀ L ω, Strings len ℝ (n L ω)} (h : CoveredBy P (Ends.op gm gp).r volume len hgt ρ (halfR (.op gm gp)) w S)
    {i : ι} (hi : 1 ≤ len i) (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(S L ω).sum i f / L - 2 * ∫ x in Ioi 0, f x * ρ i x|}) atTop (𝓝 0) := by
  have h1 := h.cen i hi f ε hε
  simpa only [Ends.r, halfR, Nat.cast_ofNat] using h1

/-- Periodic ends on the circle. -/
theorem CoveredBy.cen_perC {tw : ℂ} {h0 : tw ≠ 0} {ρ : ι → Circ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)}
    {S : ∀ L ω, Strings len Circ (n L ω)} (h : CoveredBy P (Ends.per tw h0).r volume len hgt ρ (halfC (.per tw h0)) w S)
    {i : ι} (hi : 1 ≤ len i) (f : Circ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(S L ω).sum i f / L - ∫ x, f x * ρ i x|}) atTop (𝓝 0) := by
  have h1 := h.cen i hi f ε hε
  simpa only [Ends.r, halfC, Nat.cast_one, one_mul, setIntegral_univ] using h1

/-- Open ends on the circle: L⁻¹ Σ_s f(c_s) → 2 ∫_{0<x<π} f ρ_i dx in probability. -/
theorem CoveredBy.cen_openC {gm gp : ℝ} {ρ : ι → Circ → ℝ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)}
    {S : ∀ L ω, Strings len Circ (n L ω)} (h : CoveredBy P (Ends.op gm gp).r volume len hgt ρ (halfC (.op gm gp)) w S)
    {i : ι} (hi : 1 ≤ len i) (f : Circ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |(S L ω).sum i f / L - 2 * ∫ x in Ioo 0 π, f (x : Circ) * ρ i (x : Circ)|}) atTop (𝓝 0) := by
  have h1 := h.cen i hi f ε hε
  simpa only [halfC_integral gm gp fun x => f x * ρ i x, Ends.r, Nat.cast_ofNat] using h1

end Centres

/-! ### Δ ≥ 1 -/

section Axial
open Seg
open scoped LogQuad

/-- **Theorem A(ii) at Δ = 1, from (3.15).**  The hypotheses are those of `thmA_isotropic`.  In probability, disjoint strings
contain all but o(L) physical roots, the largest deviation from the ideal positions c + i(2k-j-1) tends to zero, and the
centre measures per site of the j-strings converge weakly to ρ_j dx on ℝ, or to 2ρ_j dx on x > 0 for open ends. -/
theorem thmAii_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)]
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) :
    Assigned P e.r volume (fun j : ℕ => j) (axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e)
      fun L ω i => posR (r L ω i) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b)
  exact assigned_R e 1 (Dn.of_competitor (M := lineModel) C) (thmA_isotropic hl hT hz hd hI e P r hr hν h315).2.2.2

/-- **Theorem A(ii) for Δ > 1, from (3.15).**  The hypotheses are those of `thmA_easyAxis`; t = arcosh Δ.  As
`thmAii_isotropic`, with the ideal positions c + i(2k-j-1)t, centres c ∈ ℝ/2πℤ, and 0 < x < π for open ends. -/
theorem thmAii_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)]
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)) :
    Assigned P e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (halfC e) fun L ω i => posC (r L ω i) :=
  assigned_C e (Real.arcosh Δ)
    (Dn.of_competitor (M := circleModel Δ hΔ) (equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b)))
    (thmA_easyAxis hΔ hl hT hz hd hI e P r hr hν h315).2.2.2

end Axial

/-! ### 0 ≤ Δ < 1 -/

section Planar
open Ang Plane Seg
open scoped LogQuad
variable {α : ℝ} {J : ℕ}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- **Theorem A(ii) at irrational angles, from (3.15).**  The hypotheses are those of `thmA_irrational`.  In probability, disjoint
strings of the types of Definition 1.1 contain all but o(L) physical roots, the largest deviation from the ideal positions
c + iθ_{j,k} tends to zero, and the centre measures per site of every type converge weakly to ρ_j dx on ℝ, or to 2ρ_j dx on
x > 0 for open ends. -/
theorem thmAii_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)) :
    Assigned P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) fun L ω i => posP (r L ω i) :=
  have hL := inf_of_irrational h0 h hi
  assigned_P e (Dn_of_competitor hL (eqComp hL b z)) (thmA_irrational P h0 h hi hz hd hI hI0 hId e r hr hν h315).2.2.2

/-- **Theorem A(ii) at rational angles, from (3.15) and (5.23).**  The hypotheses are those of `thmA_rational`.  As
`thmAii_irrational`, both species of the terminal row included. -/
theorem thmAii_rational (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x =>
      TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    Assigned P e.r volume (fun i : Sp J => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (halfR e) fun L ω i => posP (r L ω i) :=
  have hL := hJ.isLen
  assigned_P e (Dn_of_competitor hL (eqComp hL b z)) (thmA_rational P hJ hd hI hI0 hId e r hr hν h315 h523).2.2.2

end Planar

#print axioms halfC_null
#print axioms halfC_integral
#print axioms assigned_R
#print axioms assigned_C
#print axioms assigned_P
#print axioms assigned_large
#print axioms CoveredBy.cen_per
#print axioms CoveredBy.cen_open
#print axioms CoveredBy.cen_perC
#print axioms CoveredBy.cen_openC
#print axioms thmAii_isotropic
#print axioms thmAii_easyAxis
#print axioms thmAii_irrational
#print axioms thmAii_rational

end XXZ.AnnalsGibbs.TBA.Asg
end
