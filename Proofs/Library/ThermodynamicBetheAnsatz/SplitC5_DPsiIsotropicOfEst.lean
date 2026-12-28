import AnnalsGibbs.ClaudeTBASplitC4

/-!
(6.1) from the two estimates of Section 3.2 and the boundary values (4.14), (4.28).

The statements are those of `Har.DPsi_isotropic`, `Har.DPsi_easyAxis`, `Har.DPsi_ordinary` and `Har.DPsi_terminal`.  The premise
(3.15) and the condition that the products F_ij of Ψ_U are holomorphic and zero-free near the interval are replaced by (P1), (P2),
(P3) for the dimensions D ≥ 2, respectively D = D_j (`SecEst`).  The interval [x₁,x₂] is any compact interval without excluded
points.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- An event about points of an empty interval is empty. -/
theorem empty_interval {x₁ x₂ : ℝ} (h : ¬ x₁ ≤ x₂) (S : ∀ L, Ω L → ℝ → Prop) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, S L ω x}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun L => ?_
  rw [show {ω | ∃ x ∈ Icc x₁ x₂, S L ω x} = ∅ from eq_empty_of_forall_notMem fun ω ⟨x, hx, _⟩ => h (hx.1.trans hx.2),
    measure_empty]

/-- **(6.1), Δ = 1, from the estimates of Section 3.2**, for the solution l, T of (4.2)-(4.4) at (b,z): let the roots be
invariant under conjugation, let their number divided by rL converge in probability, and let the fields be real, |𝔱| = 1.  Let
F_ij be the fused eigenvalues, holomorphic for Re w ≠ 0 and given by the sums (2.8), and let (P1), (P2), (P3) hold for every D ≥ 2
on the strip |y| < 1 without the line x = 0.  If 0 ∉ [x₁,x₂], then for u = j+1, v = 1 the function 𝔇Ψ_U tends in probability to
-2a_{j+1} + X_{j+1} + X_{j+3} = -2T_{j+1}, uniformly on [x₁,x₂]. -/
theorem DPsi_isotropic_of_est {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) (j : ℕ) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    (∀ x, -2 * lineModel.a (j+1) x + lineModel.XAx (holes l T) (j+1) x + lineModel.XAx (holes l T) (j+3) x = -2 * T (j+1) x) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) ((x : ℂ) - ((j+3:ℕ)*1 : ℝ) * Complex.I) -
        (-2 * lineModel.a (j+1) x + lineModel.XAx (holes l T) (j+1) x + lineModel.XAx (holes l T) (j+3) x)|}) atTop (𝓝 0) := by
  have hM := lineHeights.IM_momentum fun n => (line_holes hl hT n).2
  have hI := (dataLine_iff fun n => (line_holes hl hT n).2).2 hM
  have h315 := limitAB_isotropic P e he r hr hF h34 hI
  refine ⟨fun x => ?_, ?_⟩
  · have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
    rw [← hs] at hl hT
    exact X_psi (comp_solution lineModel hl hT) j x
  by_cases h12 : x₁ ≤ x₂
  · obtain ⟨τ, h0, h1, h2⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx one_pos
    have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qline (r L ω)) differentiable_id (differentiable_const (1:ℂ)) e
      (fun L ω => geo_line (hr L ω)) (by simpa only [Complex.ofReal_one, one_mul] using hF)
      (fun D hD => by simpa only [Complex.ofReal_one, one_mul] using (h34 D hD).p1) j h1 h2
    simp only [Complex.ofReal_one, one_mul] at hZ
    exact (DPsi_isotropic hl hT hI.one hI.harm hI.zero hI.normal e P r hν h315 j h0
      (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ).2
  · exact fun ε _ => empty_interval P h12 _

/-- **(6.1), Δ > 1, from the estimates of Section 3.2**: the statement of `DPsi_isotropic_of_est` on the circle ℝ/2πℤ, with
t = arcosh Δ, φ(w) = sin(w/2), the strip |y| < t without the lines x ∈ πℤ, and [x₁,x₂] ⊂ (0,2π) without the point π. -/
theorem DPsi_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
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
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D)) (j : ℕ) {x₁ x₂ : ℝ}
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) :
    (∀ x : ℝ, -2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes l T) (j+1) (x : Circ) +
      (circleModel Δ hΔ).XAx (holes l T) (j+3) (x : Circ) = -2 * T (j+1) (x : Circ)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1)
        ((x : ℂ) - ((j+3:ℕ)*Real.arcosh Δ : ℝ) * Complex.I) -
        (-2 * (circleModel Δ hΔ).a (j+1) (x : Circ) + (circleModel Δ hΔ).XAx (holes l T) (j+1) (x : Circ) +
          (circleModel Δ hΔ).XAx (holes l T) (j+3) (x : Circ))|}) atTop (𝓝 0) := by
  have ht := Real.arcosh_pos hΔ
  have hH := circ_holes hΔ hl hT
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  have hI := (dataCirc_iff hΔ hH).2 hM
  have h315 := limitAB_easyAxis P hΔ e he r hr hF h34 hI
  have hU : IsOpen (Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) := isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)
  refine ⟨fun x => X_psi (comp_solution (circleModel Δ hΔ) hl hT) j _, ?_⟩
  by_cases h12 : x₁ ≤ x₂
  · obtain ⟨τ, h0, h1, h2⟩ := exists_margin hU h12 hx ht
    have hZ := zeroFree_axis (P := P) (F := F) (Q := fun L ω => Qcirc (r L ω)) Complex.differentiable_sin
      Complex.differentiable_cos e (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD => (h34 D hD).p1) j h1 fun x hx' => by
        obtain ⟨a1, a2, a3⟩ := h2 hx'
        exact sin_ne a1 a2 a3
    exact (DPsi_easyAxis hΔ hl hT hI.one hI.harm hI.zero hI.normal e P r hν h315 j h0
      (fun x hx' => h2 (Ioo_subset_Icc_self hx')) hZ).2
  · exact fun ε _ => empty_interval P h12 _

section Plane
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

/-- **(6.1), ordinary rows, 0 < α < 1/2, from the estimates of Section 3.2**: let the roots be invariant under conjugation, let
their number divided by rL converge in probability, and let the fields be real, |𝔱| = 1.  Let F_ij be the fused eigenvalues,
holomorphic for Re w ≠ 0 and given by the sums (2.8), and let (P1), (P2), (P3) hold for the lengths D_j of all rows on the strips
|y| < πc_j without the line x = 0.  If 0 ∉ [x₁,x₂], then 𝔇Ψ_U tends in probability to
-2σS_A + X_u + X_{D+v} - 2C_dX_v = -2σT_R, uniformly on [x₁,x₂]. -/
theorem DPsi_ordinary_of_est {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    (∀ x, rowO α (hE Λ α b z) R x = -(2 * (row α R).σ * TE α b z R x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
        (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v)
        ((x : ℂ) - hgtO α R * Complex.I) - rowO α (hE Λ α b z) R x|}) atTop (𝓝 0) := by
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) => exists_I hL b z h1 h2
  have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
  have c1 := hL.c_pos h1 (lt_of_succ h2).le
  have c2 := hL.c_pos (show 1 ≤ R+1 by omega) h2
  refine ⟨rowO_eq hL b z h1 h2, ?_⟩
  by_cases h12 : x₁ ≤ x₂
  · obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
      (lt_min (mul_pos Real.pi_pos c1) (mul_pos Real.pi_pos c2))
    exact (DPsi_ordinary P hL b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
      (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 h1 h2 h3 (fun x hx' => h5 (Ioo_subset_Icc_self hx'))
      (zeroFree_ordinary e hr hF hL (fun j h1 h2 => (h34 j h1 h2).p1) h1 h2 (h4.trans_le (min_le_left _ _))
        (h4.trans_le (min_le_right _ _)) fun x hx' => h5 hx')).2
  · exact fun ε _ => empty_interval P h12 _

/-- **(6.1), the terminal pair, α = p/s ≤ 1/2, from the estimates of Section 3.2**: under the premises of `DPsi_ordinary_of_est`
for the J rows, 𝔇Ψ_U of Ψ_U = ω_*F_{0,u}/F_{u,s}, |ω_*| = 1, tends in probability to -2σS_c + X_u - X_v = -2σT_J, uniformly on
[x₁,x₂] if 0 ∉ [x₁,x₂]. -/
theorem DPsi_terminal_of_est {J : ℕ} (hΛ : Λ = J) {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ‖ς L ω‖ = 1) {x₁ x₂ : ℝ}
    (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    (∀ x, rowT α (hE Λ α b z) J x = -(2 * (row α J).σ * TE α b z J x)) ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v)
        ((x : ℂ) - hgtT α J * Complex.I) - rowT α (hE Λ α b z) J x|}) atTop (𝓝 0) := by
  subst hΛ
  have hJ := hL.complete
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ (J:ℕ∞)) => exists_I hL b z h1 h2
  have h315 := limitABp_of_est P hL b z e he r hr hF h34 fun j h1 h2 => ⟨(hI j h1 h2).1, (hI j h1 h2).2.1, (hI j h1 h2).2.2⟩
  refine ⟨rowT_eq hJ b z, ?_⟩
  by_cases h12 : x₁ ≤ x₂
  · obtain ⟨τ, h3, h4, h5⟩ := exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
      (mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl))
    exact (DPsi_terminal P hL b z (fun j h1 h2 => (hI j h1 h2).1) (fun j h1 h2 => (hI j h1 h2).2.1)
      (fun j h1 h2 => (hI j h1 h2).2.2) e r hr hν h315 rfl hς h3 (fun x hx' => h5 (Ioo_subset_Icc_self hx'))
      (zeroFree_terminal e hr hF hJ (fun j h1 h2 => (h34 j h1 h2).p1) h4 fun x hx' => h5 hx')).2
  · exact fun ε _ => empty_interval P h12 _

end Plane

#print axioms DPsi_isotropic_of_est
#print axioms DPsi_easyAxis_of_est
#print axioms DPsi_ordinary_of_est
#print axioms DPsi_terminal_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end
