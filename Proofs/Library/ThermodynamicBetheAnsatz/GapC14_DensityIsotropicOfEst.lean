import AnnalsGibbs.ClaudeTBASplitC5
import AnnalsGibbs.ClaudeTBAGapC2

/-!
The density of the available positions from the two estimates of Section 3.2 (13b_precision.tex:10-13, 60-79 and 87-88).
The zeros of 1 + Ψ_U, l. 78-80, are in `ClaudeTBAGapC29` (`pos_zeros`) and `ClaudeTBAGapC32`.

The statements are those of `density_isotropic`, `density_easyAxis`, `density_ordinary` and `density_terminal`.  As in the second
form of (6.1), the premise (3.15) and the condition that the products F_ij of Ψ_U are holomorphic without zeros near the interval
are replaced by (P1), (P2), (P3) for the dimensions D ≥ 2, respectively D = D_j (`Inv.SecEst`), and [x₁,x₂] is any compact
interval without excluded points.  Used in addition, as in `Inv.DPsi_*_of_est`: the roots are invariant under conjugation,
|𝔱| = 1 for periodic chains (`UnitTwist`), and F_ij are holomorphic extensions of the sums (2.8) (`HolExt`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Pairs
open Har Seg Lim Axis Inv
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {x₁ x₂ : ℝ}

theorem posPsi_empty {Ψ : ℂ → ℂ} {s : ℝ} (h : ¬ x₁ ≤ x₂) : PosPsi Ψ x₁ x₂ s = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => h (hx.1.1.trans hx.1.2)

theorem sep_empty (h : ¬ x₁ ≤ x₂) (Ψ : ℂ → ℂ) (s δ : ℝ) : Sep (PosPsi Ψ x₁ x₂ s) δ := by
  rw [posPsi_empty h]; exact fun x hx => absurd hx (notMem_empty x)

theorem dens_empty (h : ¬ x₁ ≤ x₂) (A : Set ℝ) (N ε : ℝ) (f : ℝ → ℝ) : HasDens A N ε f x₁ x₂ :=
  fun _ ha => absurd (ha.1.trans ha.2) h

/-- In an empty interval there is nothing to prove. -/
theorem empty_dens (h : ¬ x₁ ≤ x₂) (N : ℕ → ℝ) (Ψ : ∀ L, Ω L → ℂ → ℂ) (s : ℝ) (f : ℝ → ℝ) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (PosPsi (Ψ L ω) x₁ x₂ s) (c / N L)}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (PosPsi (Ψ L ω) x₁ x₂ s) (N L) ε f x₁ x₂}) atTop (𝓝 0) := by
  refine ⟨⟨1, one_pos, ?_⟩, fun ε _ => ?_⟩
  · simp only [sep_empty h, not_true_eq_false, ofPred_false, measure_empty, tendsto_const_nhds]
  · simp only [dens_empty h, not_true_eq_false, ofPred_false, measure_empty, tendsto_const_nhds]

/-- **The density of the available positions at Δ = 1, from the estimates of Section 3.2** (13b_precision.tex:10-13, 76-79,
87-88).  Under the premises of `Inv.DPsi_isotropic_of_est`, and for a compact interval [x₁,x₂] without the point 0, with
probability tending to one the positions of Ψ_{j+1} in [x₁,x₂] have distances at least c/(rL), and their number in every interval
[a,b] inside [x₁,x₂], divided by rL, differs from ∫_a^b T_{j+1} by at most ε. -/
theorem density_isotropic_of_est {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) (j : ℕ) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let A := fun L ω => PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*1)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (T (j+1)) x₁ x₂}) atTop (𝓝 0) := by
  by_cases h12 : x₁ ≤ x₂
  · have hM := lineHeights.IM_momentum fun n => (line_holes hl hT n).2
    have hI := (dataLine_iff fun n => (line_holes hl hT n).2).2 hM
    have h315 := limitAB_isotropic P e he r hr hF h34 hI
    obtain ⟨τ, h0, h1, h2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
    have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qline (r L ω)) differentiable_id (differentiable_const (1:ℂ)) e
      (fun L ω => geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
      (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h34 D hD).p1) j h1 h2
    simp only [Complex.ofReal_one, one_mul] at hZ
    exact density_isotropic P hl hT hI.one hI.harm hI.zero hI.normal e r hν h315 j h0
      (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ
  · exact empty_dens P h12 (fun L => ((e.r * L : ℕ) : ℝ)) _ _ _

/-- **The density of the available positions for Δ > 1, from the estimates of Section 3.2**: the statement of
`density_isotropic_of_est` under the premises of `Inv.DPsi_easyAxis_of_est`, for [x₁,x₂] in (0,2π) without the point π. -/
theorem density_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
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
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D)) (j : ℕ)
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) :
    let A := fun L ω =>
      PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (fun x => T (j+1) (x : Circ)) x₁ x₂})
        atTop (𝓝 0) := by
  by_cases h12 : x₁ ≤ x₂
  · have ht := Real.arcosh_pos hΔ
    have hH := circ_holes hΔ hl hT
    have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
    have hI := (dataCirc_iff hΔ hH).2 hM
    have h315 := limitAB_easyAxis P hΔ e he r hr hF h34 hI
    have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
    obtain ⟨τ, h0, h1, h2⟩ := exists_margin hU h12 hx ht
    have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qcirc (r L ω)) Complex.differentiable_sin
      Complex.differentiable_cos e (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD => (h34 D hD).p1) j h1 fun x hx' => by
        obtain ⟨a1, a2, a3⟩ := h2 hx'
        exact Har.sin_ne a1 a2 a3
    exact density_easyAxis P hΔ hl hT hI.one hI.harm hI.zero hI.normal e r hν h315 j h0
      (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ
  · exact empty_dens P h12 (fun L => ((e.r * L : ℕ) : ℝ)) _ _ _

section Plane
open Ang Plane
variable {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) (b z : ℝ) (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ}
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j))
include hL he hr hν hF h34

/-- **The density of the available positions for 0 ≤ Δ < 1, rows with a successor, from the estimates of Section 3.2**: the
statement of `density_isotropic_of_est` for a row R of a table of length Λ ≤ ∞, R + 1 ≤ Λ, under the premises of
`Inv.DPsi_ordinary_of_est`, for a compact interval [x₁,x₂] without the point 0. -/
theorem density_ordinary_of_est {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let A := fun L ω =>
      PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v) x₁ x₂ (hgtO α R)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (TE α b z R) x₁ x₂}) atTop (𝓝 0) := by
  by_cases h12 : x₁ ≤ x₂
  · have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) => exists_I hL b z h1 h2
    have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
    have hR : (R:ℕ∞) ≤ Λ := (by exact_mod_cast Nat.le_succ R : (R:ℕ∞) ≤ ((R+1:ℕ):ℕ∞)).trans h2
    have c1 := hL.c_pos h1 hR
    have c2 := hL.c_pos (show 1 ≤ R+1 by omega) h2
    obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
      (lt_min (mul_pos Real.pi_pos c1) (mul_pos Real.pi_pos c2))
    exact density_ordinary P hL b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
      (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 h1 h2 h3 (fun x hx' => h5 (Ioo_subset_Icc_self hx'))
      (zeroFree_ordinary e hr hF hL (fun j h1 h2 => (h34 j h1 h2).p1) h1 h2 (h4.trans_le (min_le_left _ _))
        (h4.trans_le (min_le_right _ _)) fun x hx' => h5 hx')
  · exact empty_dens P h12 (fun L => ((e.r * L : ℕ) : ℝ)) _ _ _

/-- **The density of the available positions of the two terminal types, α = p/s ≤ 1/2, from the estimates of Section 3.2**: the
statement of `density_terminal` under the premises of `Inv.DPsi_terminal_of_est`, with ς_L(ω)² = 1 in place of |ς_L(ω)| = 1 and
with the integer p = (u_J+v_J)α, for a compact interval [x₁,x₂] without the point 0.  ς_L(ω) may be any sign; that of the text is
given by `Har.omega_eq`. -/
theorem density_terminal_of_est {J : ℕ} (hΛ : Λ = J) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p)
    {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ς L ω * ς L ω = 1) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    let m := fun L => mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)
    let A := fun L ω => PosPsi (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v) x₁ x₂ (hgtT α J)
    let B := fun L ω => PosPsi (PsiV (ς L ω) (m L) (F L ω) (row α J).u (row α J).v) x₁ x₂ (hgtT α J)
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun L => P L {ω | ¬ (Sep (A L ω) (c / (e.r * L : ℕ)) ∧ Sep (B L ω) (c / (e.r * L : ℕ)))}) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ (HasDens (A L ω) (e.r * L : ℕ) ε (TE α b z J) x₁ x₂ ∧
      HasDens (B L ω) (e.r * L : ℕ) ε (TE α b z J) x₁ x₂)}) atTop (𝓝 0) := by
  subst hΛ
  by_cases h12 : x₁ ≤ x₂
  · have hJ := hL.complete
    have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ (J:ℕ∞)) => exists_I hL b z h1 h2
    have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
    obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
      (mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl))
    exact density_terminal P hJ b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
      (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 hp hς h3 (fun x hx' => h5 (Ioo_subset_Icc_self hx'))
      (zeroFree_terminal e hr hF hJ (fun j h1 h2 => (h34 j h1 h2).p1) h4 fun x hx' => h5 hx')
  · refine ⟨⟨1, one_pos, ?_⟩, fun ε _ => ?_⟩
    · simp only [sep_empty h12, and_self, not_true_eq_false, ofPred_false, measure_empty, tendsto_const_nhds]
    · simp only [dens_empty h12, and_self, not_true_eq_false, ofPred_false, measure_empty, tendsto_const_nhds]

end Plane

#print axioms density_isotropic_of_est
#print axioms density_easyAxis_of_est
#print axioms density_ordinary_of_est
#print axioms density_terminal_of_est
end XXZ.AnnalsGibbs.TBA.Pairs
end
