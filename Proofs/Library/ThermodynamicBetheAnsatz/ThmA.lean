import AnnalsGibbs.ClaudeTBAEdge

/-!
Theorem A(i) for Δ ≥ 1, with the function P of the TBA equations in place of the pressure p, and with (3.15) as the only
input about the finite chains.

For 0 < ν ≤ 1/2 the field is the unique z ≤ 0 with P_z(b,z) = ν - 1/2 (`field_isotropic`, `field_easyAxis`).  A chain has
periodic ends with a twist 𝔱 ≠ 0, r = 1, or open ends with fields g_±, r = 2, and the edge factors (eq:edge).  The
samples ω of the law P_L at length L are the joint eigenlines, r_L(ω) are the rM roots of the projective Baxter polynomial,
both lifts for open chains and including the losses of degree at infinity or at the two ends.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-- The ends of the chain: a twist 𝔱 ≠ 0, or two real fields. -/
inductive Ends where
  | per (tw : ℂ) (h : tw ≠ 0) : Ends
  | op (gm gp : ℝ) : Ends

namespace Ends

/-- r = 1 for periodic chains and r = 2 for open chains. -/
def r : Ends → ℕ
  | per _ _ => 1
  | op _ _ => 2

/-- The edge factors h_j(w) at length L, (eq:edge). -/
def h (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) : Ends → ℕ → ℂ → ℂ
  | per tw _ => hPer s η tw L
  | op gm gp => hOpen s c η gm gp L

/-- The part of h_j that does not depend on the length. -/
def c₀ (s c : ℂ → ℂ) (η : ℂ) : Ends → ℕ → ℂ → ℂ
  | per tw _ => fun j _ => (tw ^ j)⁻¹
  | op gm gp => cOpen s c η gm gp

theorem h_eq (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L j : ℕ) (w : ℂ) : e.h s c η L j w = e.c₀ s c η j w * s (w/2 + j*η) ^ (e.r * L) := by
  cases e with
  | per tw h => change (tw ^ j)⁻¹ * _ = (tw ^ j)⁻¹ * s (w/2 + j*η) ^ (1 * L); rw [one_mul]
  | op gm gp => exact hOpen_eq s c η gm gp L j w

theorem c₀_ae (e : Ends) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0)
    (hs1 : ∃ v, s v ≠ 0) (j : ℕ) : ∀ᵐ p : ℝ × ℝ, e.c₀ s c η j (wL p) ≠ 0 := by
  cases e with
  | per tw h => exact ae_of_all _ fun p => inv_ne_zero (pow_ne_zero _ h)
  | op gm gp => exact cOpen_ae η gm gp hs hc hs0 hc0 hs1 j

theorem r_pos (e : Ends) : 0 < e.r := by cases e <;> simp [r]

theorem tendsto_rL (e : Ends) : Tendsto (fun L : ℕ => e.r * L) atTop atTop :=
  tendsto_id.const_mul_atTop' e.r_pos

end Ends

/-! ### The limit measure -/
section Target
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {H T : ℕ → X → ℝ}

/-- The string measure has mass Σ_j j∫ρ_j. -/
theorem target_mass {Y : Type*} [MeasurableSpace Y] (C : Competitor μ M.S.s H T) (t : ℝ) {pt : X → ℝ → Y}
    (hp : Measurable fun p : X × ℝ => pt p.1 p.2) :
    (target μ t (fun j x => T j x - H j x) pt).real univ = densityTBA μ H T ∧
      densityTBA μ H T = ∑' j : ℕ, (j:ℝ) * ∫ x, (T j x - H j x) ∂μ := by
  have D := Densities.of_competitor C
  have e := (densityTBA_eq C).1
  refine ⟨?_, e⟩
  rw [e, ← strM_map t _ hp, measureReal_def, Measure.map_apply hp MeasurableSet.univ, preimage_univ, ← measureReal_def]
  exact strM_real D.intρ D.nonneg D.summ

/-- A set avoided by the strings is null. -/
theorem target_null {Y : Type*} [MeasurableSpace Y] (t : ℝ) (ρ : ℕ → X → ℝ) {pt : X → ℝ → Y}
    (hp : ∀ v, Measurable fun x : X => pt x v) {S : Set Y} (hS : MeasurableSet S) (h : ∀ x v, pt x v ∉ S) :
    target μ t ρ pt S = 0 := by
  unfold target
  rw [Measure.sum_apply _ hS]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rw [sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Measure.map_apply (hp _) hS]
  have : (fun x : X => pt x ((2*(k:ℝ) - j - 1) * t)) ⁻¹' S = ∅ := by
    ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact h x _
  rw [this, measure_empty]
end Target

/-! ### Δ = 1 -/

/-- **Theorem A(i) at Δ = 1, from (3.15).**  Let z ≤ 0 satisfy P_z(b,z) = ν - 1/2, let ρ_j = T_j - H_j be the equilibrium
densities at (b,z), and let I satisfy (4.14).  Let the rM roots be invariant under conjugation, let their number divided
by rL converge to ν in probability, and let (3.15) hold for the fused eigenvalues with the edge factors (eq:edge).
Then Σ_j j∫ρ_j = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the sphere to
Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = 2k-j-1; no mass escapes to infinity. -/
theorem thmA_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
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
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|})
        atTop (𝓝 0) := by
  have F := field_isotropic hl hT
  have hν' : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl z b) (by rw [hs]; exact hT z b)
  have hm : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  obtain ⟨m1, m2⟩ := target_mass (M := lineModel) C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hm
  refine ⟨m2.symm.trans hν', ?_, m1.trans hν', fun f ε hε => ?_⟩
  · exact target_null 1 _ (fun v => hm.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton _) fun x v h =>
      OnePoint.coe_ne_infty _ h
  · refine roots_isotropic (hl z b) (hT z b) hI P e.tendsto_rL r hr (by rw [hν']; exact hν)
      (c := fun _ => e.c₀ id (fun _ => 1) Complex.I)
      (fun k => edge_ae e.tendsto_rL (e.c₀_ae differentiable_id (differentiable_const _) rfl one_ne_zero ⟨1, one_ne_zero⟩) k) ?_ f hε
    have e1 : ∀ L, e.h id (fun _ => 1) Complex.I L = fun (l : ℕ) w => e.c₀ id (fun _ => 1) Complex.I l w * ((w + 2 * l * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [e.h_eq]
      congr 2
      change w/2 + l * Complex.I = _
      ring
    simp only [e1] at h315
    exact h315

/-! ### Δ > 1 -/

/-- **Theorem A(i) for Δ > 1, from (3.15).**  As `thmA_isotropic`, with t = arcosh Δ, φ(w) = sin(w/2), rapidities on the
circle ℝ/2πℤ and θ_{j,k} = (2k-j-1)t; weak convergence on the cylinder with its two ends, that is of the images under
w ↦ e^{iw} on the sphere. -/
theorem thmA_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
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
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x) (fun x v => (Sum.inl (x, v) : Cyl)))|})
        atTop (𝓝 0) := by
  have F := field_easyAxis hΔ hl hT
  have hν' : densityTBA volume (holes (l z b) (T z b)) (T z b) = ν := by
    have := (F.deriv_z z hz b).unique hd
    linarith
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor (circleModel Δ hΔ) (hl z b) (hT z b)
  have hm : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  obtain ⟨m1, m2⟩ := target_mass (M := circleModel Δ hΔ) C (Real.arcosh Δ) (pt := fun x v => (Sum.inl (x, v) : Cyl)) hm
  refine ⟨m2.symm.trans hν', fun i => ?_, m1.trans hν', fun f ε hε => ?_⟩
  · have hi : MeasurableSet ({Sum.inr i} : Set Cyl) := by
      rw [← image_singleton]; exact measurableSet_inr_image.2 (measurableSet_singleton _)
    refine target_null _ _ (fun v => hm.comp (measurable_id.prodMk measurable_const)) hi fun x v h => ?_
    cases h
  · have hc0 : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
    have hs1 : ∃ v, Complex.sin v ≠ 0 := ⟨((π/2 : ℝ) : ℂ), by rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp⟩
    refine roots_easyAxis hΔ (hl z b) (hT z b) hI P e.tendsto_rL r hr (by rw [hν']; exact hν)
      (c := fun _ => e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I))
      (fun k => edge_ae e.tendsto_rL (e.c₀_ae Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero hc0 hs1) k) ?_ f hε
    have e1 : ∀ L, e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L = fun (l : ℕ) w =>
        e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [e.h_eq]
      congr 3
      ring
    simp only [e1] at h315
    exact h315

#print axioms thmA_isotropic
#print axioms thmA_easyAxis

end XXZ.AnnalsGibbs.TBA.Lim
