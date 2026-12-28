import AFOSixAxisRows
import Bridge.SixFixedC

/-! Section 6.3. From the same weak limit and common contours to disjoint
strings. The counting and diagonal steps are those of Bridge.SixPieceC
and Bridge.SixFixedC. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Asg Raw Trunc Axis Lim Seg
open Inv (CRect HolExt SecEst UnitTwist)
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  {b z ν : ℝ} (e : Ends) (he : UnitTwist e)
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
    {x | Real.sin x = 0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
    (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
    (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D))
  (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cyl ∘ r L ω)) - ∫ y, f (zeta y) ∂(Axis.target volume (Real.arcosh Δ)
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0))
include hΔ hl hT he hr hν hF h32 hμ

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
  exact hμ

variable {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂)
  (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2 * π ∧ x ≠ π)
include hh hh' h12 hx

/-- **The data near one interval of centres for Δ > 1** for the rows j ≤ N (13b_precision.tex 205-292). -/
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
    Trunc.AF.local_easyAxis_unif (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ h12 hx N
  specialize hcon h hh hh'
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

/-- **Theorem 6.1, first part, for one interval of centres, Δ > 1** (13b_precision.tex). -/
theorem piece_easyAxis (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => ℙ L {ω | ¬ ∃ S : Strings (fun j : ℕ => j) Circ (n L ω),
      OnPiece volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T z b j x - holes (l z b) (T z b) j x) J
        ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (e.r * L) (fun i => posC (r L ω i)) (Real.exp (-h L)) δ S ∧
        (∀ i, PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) (S.t i)) (S.c i)) ∧
        Sep S}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := AF.roots_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ
  obtain ⟨γ, τ, b₀, M, k, k', p₀, p', H⟩ := AF.data_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ hh hh' h12 hx (J.sup id)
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

omit hh hh' h12 hx in
theorem strong_easyAxis {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings (fun j : ℕ => j) Circ (n L ω), Strong ℙ e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC e) (fun L ω i => posC (r L ω i))
      (fun L ω j => PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j)) h S := by
  obtain ⟨hD, hw⟩ := AF.roots_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ
  exact strong_circle e e.r_pos hw hD hh fun _ _ h12 h0 _ J hJ _ hδ =>
    AF.piece_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ hh hh' h12.le (fun _ hx => half_mem h0 hx) J hJ hδ


#print axioms AF.roots_easyAxis
#print axioms AF.data_easyAxis
#print axioms AF.piece_easyAxis
#print axioms AF.strong_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
