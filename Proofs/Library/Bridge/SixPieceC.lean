import AnnalsGibbs.ClaudeTBASplitC6
import Bridge.SixAxis

/-!
Strings over one interval of centres for Δ > 1, 13b_precision.tex:205-327, t = arcosh Δ.

The premises are those of `Inv.thmA_easyAxis_of_est`, the inputs of Theorem A for Δ > 1; ρ_j = T_j - H_j are the equilibrium
densities.  Let h_L → ∞, h_L = o(L), and let [x₁,x₂] be a compact interval in (0,2π) without the point π.

* `roots_easyAxis`: Theorem A(i) as a statement about the positions of the roots in ℝ/2πℤ × ℝ.
* `data_easyAxis`: the data `DataA` near [x₁,x₂] for the rows j ≤ N.
* `piece_easyAxis`: for every finite set of lengths and every δ > 0, with probability tending to one, there are disjoint strings
  of these lengths over the image of (x₁,x₂) in ℝ/2πℤ whose deviations from the ideal positions are at most e^{-h_L}, whose
  centres are available positions, different for strings of one length, and whose numbers are N∫ρ_j + O(δN), N = L for periodic
  and N = 2L for open chains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Seg
open Inv (CRect HolExt SecEst UnitTwist)

/-- An available position on ℝ/2πℤ: the image of a point x in (0,2π) with Ψ(x) = -|Ψ(x)|. -/
def PosC (Ψ : ℂ → ℂ) (c : Circ) : Prop := ∃ x ∈ Ioo 0 (2 * π), (x : Circ) = c ∧ Pos Ψ x

/-- The boundary of the image of an interval in ℝ/2πℤ is finite. -/
theorem circ_frontier (x₁ x₂ : ℝ) : volume (frontier ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂)) = 0 := by
  have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
  have ho : IsOpen ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h1 : closure ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) ⊆ (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ :=
    closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hc).isClosed
  have h2 : frontier ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) ⊆ (fun x : ℝ => (x : Circ)) '' {x₁, x₂} := by
    rw [ho.frontier_eq]
    rintro y ⟨hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := h1 hy
    refine ⟨x, ?_, rfl⟩
    by_contra h3
    exact hn ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => h3 (.inl h.symm), lt_of_le_of_ne hx.2 fun h => h3 (.inr h)⟩, rfl⟩
  exact measure_mono_null h2 (((toFinite {x₁, x₂}).image _).measure_zero _)

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {b z ν : ℝ} (hz : z ≤ 0)
  (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
    (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
    {x | Real.sin x = 0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
    (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
    (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D))
include hl hT hz hd he hr hν hF h32

/-- **Theorem A(i) for Δ > 1** for the positions of the roots in ℝ/2πℤ × ℝ: they converge weakly in probability to the measure of
the strings with the densities ρ_j = T_j - H_j. -/
theorem roots_easyAxis : Dn volume (fun j : ℕ => j) (fun j x => T z b j x - holes (l z b) (T z b) j x) ∧
    RootsTo ℙ (fun L => e.r * L) (fun L ω i => posC (r L ω i))
      (strP volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) fun j x => T z b j x - holes (l z b) (T z b) j x) := by
  have hD := Dn.of_competitor (M := circleModel Δ hΔ) (equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b))
  have : IsFiniteMeasure (strP volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
      fun j x => T z b j x - holes (l z b) (T z b) j x) := strT_finite hD fun _ _ => strP_meas _ _
  refine ⟨hD, rootsTo_C _ ?_⟩
  rw [← target_map volume (Real.arcosh Δ) _ measurable_inl]
  exact (Inv.thmA_easyAxis_of_est ℙ hΔ hl hT hz hd e he r hr hν hF h32).2.2.2

variable {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂)
  (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2 * π ∧ x ≠ π)
include hh hh' h12 hx

/-- **The data near one interval of centres for Δ > 1** for the rows j ≤ N (13b_precision.tex:45-87, 205-292). -/
theorem data_easyAxis (N : ℕ) :
    ∃ (γ τ b₀ M : ℝ) (k k' : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (p' : ∀ a, Fin (k' a) → ℂ),
      DataA (Real.arcosh Δ) ℙ (fun x : ℝ => (x : Circ)) (fun L ω i => posC (r L ω i)) x₁ x₂ h e.r N
        (fun a => Sum.elim (p₀ a) (p' a))
        (fun a ε η w => ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (Qcirc (r a.1 a.2))
          (F a.1 a.2) (Real.arcosh Δ) j 1 ε η (w + rowSh (Real.arcosh Δ) j))
        (fun j a => psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) a.1) (F a.1 a.2) (Real.arcosh Δ) j)
        γ τ b₀ M := by
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ₀, hτ₀, -, hS₁⟩ := Inv.exists_margin hU h12 hx one_pos
  have hS₀ : ∀ u ∈ CRect x₁ x₂ 0 τ₀, 0 < u.re ∧ u.re < 2*π ∧ u.re ≠ π := fun u hu => hS₁ (mem_CRect_iff.1 hu).1
  obtain ⟨τ₁, k, k', p₀, p', γ, hτ₁, hγ, -, hmul, hlist, hcon⟩ :=
    local_easyAxis_of_est ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' h12 hx N
  obtain ⟨τ, b₀, M, H⟩ := data_axis (P := ℙ) (φ := fun x : ℝ => (x : Circ)) (w := fun L ω i => posC (r L ω i))
    (Q := fun L ω => Qcirc (r L ω)) e he Complex.differentiable_sin Complex.differentiable_cos (Real.arcosh_pos hΔ) rfl
    (by rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]; simp) (fun L ω => Qcirc_diff _)
    (fun L ω => Inv.geo_circ (Real.arcosh Δ) (hr L ω)) hF hτ₀
    (fun x hx' => Har.sin_ne (hS₁ hx').1 (hS₁ hx').2.1 (hS₁ hx').2.2) hh hh'
    (fun L ω D b l hDc hDs hb h => cntQ_circ hDc hb (fun u hu u' hu' => by
      have h2 := hS₀ u (hDs hu)
      have h3 := hS₀ u' (hDs hu')
      rw [abs_lt]; constructor <;> linarith) (r L ω) l h)
    (fun j hj => phaseOn_easyAxis ℙ hΔ (hl z b) (hT z b) e he r hr hν hF h32 h12 hx (Finset.mem_Icc.1 hj).1) hτ₁ hγ
    (fun a u hu => mul_circ (fun σ hσ => shifts_re hσ)
      (hmul a u ⟨(hS₀ u hu).1.le, by rw [zero_add]; exact (hS₀ u hu).2.1⟩)) hlist hcon
  exact ⟨γ, τ, b₀, M, k, k', p₀, p', H⟩

/-- **Theorem 6.1, first part, for one interval of centres, Δ > 1** (13b_precision.tex:205-327). -/
theorem piece_easyAxis (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ℙ L {ω | ¬ ∃ S : Strings (fun j : ℕ => j) Circ (n L ω),
      OnPiece volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T z b j x - holes (l z b) (T z b) j x) J
        ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (e.r * L) (fun i => posC (r L ω i)) (Real.exp (-h L)) δ S ∧
        (∀ i, PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) (S.t i)) (S.c i)) ∧
        Sep S}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := roots_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32
  obtain ⟨γ, τ, b₀, M, k, k', p₀, p', H⟩ := data_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' h12 hx (J.sup id)
  have h1 := piece_axis (lam := volume) coord_circ (Real.arcosh_pos hΔ) e.r_pos hw hD
    (fun j hj => Finset.mem_Icc.2 ⟨hJ j hj, Finset.le_sup (f := id) hj⟩) h12
    (fun x hx1 y hy h => circ_inj h (by
      have h2 := hx x (Ioo_subset_Icc_self hx1)
      have h3 := hx y (Ioo_subset_Icc_self hy)
      rw [abs_lt]; constructor <;> linarith)) (circ_frontier x₁ x₂) hh H hδ
  refine likely_imp h1 fun L ω ⟨S, h2, h3, h4⟩ => ⟨S, h2, fun i => ?_, h4⟩
  obtain ⟨x, h5, h6, h7⟩ := h3 i
  have h8 := hx x (Ioo_subset_Icc_self h5)
  exact ⟨x, ⟨h8.1, h8.2.1⟩, h6.symm, h7⟩

#print axioms roots_easyAxis
#print axioms data_easyAxis
#print axioms piece_easyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Six
