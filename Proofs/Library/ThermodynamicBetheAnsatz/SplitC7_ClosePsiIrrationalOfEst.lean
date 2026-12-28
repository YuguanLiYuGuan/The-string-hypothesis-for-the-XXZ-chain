import AnnalsGibbs.ClaudeTBASplitC5
import AnnalsGibbs.ClaudeTBAPairs

/-!
Close positions of two types (13c_distinct.tex:10-11, 216-232), from the two estimates of Section 3.2.

The statements are those of `Pairs.close_psi_isotropic`, `Pairs.close_psi_easyAxis` and `Pairs.close_psi_irrational`.  The
premises of (6.1), that is (3.15) and the condition that the products F_ij of Ψ_U and Ψ_V are holomorphic and zero-free near the
interval, are replaced by (P1), (P2), (P3) (`SecEst`).  The interval [x₁,x₂] is any compact interval without excluded points.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {x₁ x₂ δ : ℝ} {ε : ℕ → ℝ}

/-- **Two types at Δ = 1, from the estimates of Section 3.2.**  Under the premises of `DPsi_isotropic_of_est`, for two types
j+1 ≠ k+1, an interval [x₁,x₂] without the point 0, and ε_L = o(1/L): for every δ > 0 the probability that Ψ_{j+1} and Ψ_{k+1}
have more than δrL pairs of positions in [x₁,x₂] at distance at most ε_L tends to zero. -/
theorem close_psi_isotropic_of_est {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) {j k : ℕ} (hjk : j ≠ k) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*1))
      (Pairs.PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (k+1) 1) x₁ x₂ ((k+3:ℕ)*1)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have hM := lineHeights.IM_momentum fun n => (line_holes hl hT n).2
  have hI := (dataLine_iff fun n => (line_holes hl hT n).2).2 hM
  obtain ⟨τ, h0, h1, h2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
  have hZ := fun j => zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qline (r L ω)) differentiable_id
    (differentiable_const (1:ℂ)) e (fun L ω => geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
    (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h34 D hD).p1) j h1 h2
  simp only [Complex.ofReal_one, one_mul] at hZ
  exact Pairs.close_psi_isotropic P hl hT hI.one hI.harm hI.zero hI.normal e r hν (limitAB_isotropic P e he r hr hF h34 hI) hjk h0
    (fun x hx' => h2 (Ioo_subset_Icc_self hx')) (hZ j) (hZ k) hε hδ

/-- **Two types for Δ > 1, from the estimates of Section 3.2.**  The statement of `close_psi_isotropic_of_est` under the premises
of `DPsi_easyAxis_of_est`, for an interval [x₁,x₂] in (0,2π) without the point π. -/
theorem close_psi_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D)) {j k : ℕ} (hjk : j ≠ k) (h12 : x₁ ≤ x₂)
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π)
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1) x₁ x₂
        ((j+3:ℕ)*Real.arcosh Δ))
      (Pairs.PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (k+1) 1) x₁ x₂
        ((k+3:ℕ)*Real.arcosh Δ)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have ht := Real.arcosh_pos hΔ
  have hH := circ_holes hΔ hl hT
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  have hI := (dataCirc_iff hΔ hH).2 hM
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  obtain ⟨τ, h0, h1, h2⟩ := exists_margin hU h12 hx ht
  have hZ := fun j => zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qcirc (r L ω)) Complex.differentiable_sin
    Complex.differentiable_cos e (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD => (h34 D hD).p1) j h1 fun x hx' => by
      obtain ⟨a1, a2, a3⟩ := h2 hx'
      exact Har.sin_ne a1 a2 a3
  exact Pairs.close_psi_easyAxis P hΔ hl hT hI.one hI.harm hI.zero hI.normal e r hν (limitAB_easyAxis P hΔ e he r hr hF h34 hI)
    hjk h0 (fun x hx' => h2 (Ioo_subset_Icc_self hx')) (hZ j) (hZ k) hε hδ

/-- **Two types at an irrational angle 0 < α < 1/2, from the estimates of Section 3.2.**  The statement of
`close_psi_isotropic_of_est` for two rows j, k of the infinite table under the premises of `DPsi_ordinary_of_est`, if T_j/T_k
takes each value finitely often on [x₁,x₂]. -/
theorem close_psi_irrational_of_est {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) (e : Ends)
    (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : ∀ c : ℝ, {x ∈ Icc x₁ x₂ | TE α b z j x = c * TE α b z k x}.Finite) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂
        (hgtO α j))
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α k).u (row α k).v) x₁ x₂
        (hgtO α k)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) := by
  have hL := inf_of_irrational hα hα' hi
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) => exists_I hL b z h1 le_top
  have hc := fun (i : ℕ) (h1 : 1 ≤ i) => mul_pos Real.pi_pos (hL.c_pos h1 le_top)
  obtain ⟨τ, h0, h1, h2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
    (lt_min (lt_min (hc j hj) (hc (j+1) (by omega))) (lt_min (hc k hk) (hc (k+1) (by omega))))
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lt_min_iff.1 h1 |>.imp lt_min_iff.1 lt_min_iff.1
  have hZ := fun (R : ℕ) (hR : 1 ≤ R) (g1 : τ < π * (row α R).c) (g2 : τ < π * (row α (R+1)).c) =>
    zeroFree_ordinary (P := P) e hr hF hL (fun j h1 _ => (h34 j h1).p1) hR le_top g1 g2 fun x hx' => h2 hx'
  exact Pairs.close_psi_irrational P hα hα' hi b z (fun j h1 => (hI j h1).1) (fun j h1 => (hI j h1).2.1)
    (fun j h1 => (hI j h1).2.2) e r hr hν
    (limitABp_of_est P hL b z e he r hr hF (fun j h1 _ => h34 j h1) fun j h1 _ =>
      ⟨(hI j h1).1, (hI j h1).2.1, (hI j h1).2.2⟩) hj hk hjk h0 (fun x hx' => h2 (Ioo_subset_Icc_self hx'))
    (hZ j hj a1 a2) (hZ k hk a3 a4) hε hδ

#print axioms close_psi_isotropic_of_est
#print axioms close_psi_easyAxis_of_est
#print axioms close_psi_irrational_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end
