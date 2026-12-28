import Bridge.StepsNode
import AnnalsGibbs.ClaudeTBATruncN

/-!
The common contours near a compact interval for the finite chains with Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:28-43, 78-80,
205-250, 259-263, 268-286, 312-325, 335-350; the premises of Lemma B.1 on the boundary, appendices/fus_roots.tex:15-42, 66-71),
without a premise on the chain.  The numbers of zeros in 13b_precision.tex:278-280, 285-286 are not stated here; (6.2) is in
`StepsSeparate.lean`, (6.1) and the density of the positions are in `StepsPhase.lean` and `StepsPos.lean`.

The fused eigenvalues and the roots r are those of the joint eigenvector i of the sector N = m_L; the law is the Gibbs law e^{-bE}
on the eigenvectors, m_L/L → ν, 0 < ν ≤ 1/2, p_z(b,z) = ν - 1/2.  [x₁,x₂] is a compact interval without the point 0.  The
half-width τ, the margin γ > 0 and the zeros `p'` of the functions 1 + Ψ of the types considered in the rectangle of half-width 2τ
(`Trunc.ZeroList`) are chosen before the sequence h_L, and the estimates hold for every h_L → ∞ with h_L = o(L).  The other
points are the zeros `p₀` of the shifted Baxter polynomials with their multiplicities.  `Trunc.Contours` is the statement about
the common contours of both scales, and `Trunc.LocalO`, `Trunc.LocalT` are the estimates at a point of a contour: the end edges
dominate with the relative size ε, 1 + Ψ ≠ 0, and F_{0,u+1} = Q_0Q_{u+1}Y_u(1+Ψ)(1+O(η)).

* `contours_irrational`: all rows j ≤ N of the table at an irrational angle, every joint eigenbasis.
* `contours_rational`: all types of the table at α = p/s at the same time, for the prescribed bases of 02_spectrum.tex:197-211.
* `der_plane`: p_z(b,z) = ν - 1/2 for the function P of (4.27), from p = P.
* `Trunc.local_irrational_unif`, `Trunc.local_rational_unif`: the general statements with the inputs of Section 3.2 as hypotheses.
The statements for Δ ≥ 1 are in `StepsContourAxis.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw Ang Plane Smooth
open Har (Rect Rect_open)
open Inv (HolExt CRect CRect_compact SecEst UnitTwist dimR)

/-! ### One margin for all sequences h_L -/

section FromEst
variable {α : ℝ} {J : ℕ}
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {x₁ x₂ C₂ : ℝ} {n : ∀ L, Ω L → ℕ} {K : Set ℂ}
  {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)]

/-- The estimates off the discs for the rows j ≤ N < `len α`, with one margin γ for all sequences h. -/
theorem rowsN_unif {Λ : ℕ∞} (hα : 0 < α) (hα' : α ≤ 1/2) (hL : IsLen α Λ) (b z : ℝ) (e : Ends) {ν : ℝ}
    (hK : IsCompact K) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ)
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0)) {N : ℕ}
    (hN : ((N+1 : ℕ) : ℕ∞) ≤ Λ) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c)
    (hKd : Λ = ⊤ → z = 0 → ∀ w ∈ K, ∀ j, 1 ≤ j → j ≤ N → |w.im| ≠ π * (row α (j+1)).d) :
    ∃ γ > 0, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      PlaneContours ℙ h e (π*α) (rowsN α N) r K (-π) p' γ := by
  have : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := margin_rowsN hα hα' hL b z hN hK hK0 hKd
  exact ⟨e.r * γ, mul_pos (by exact_mod_cast e.r_pos) hγ, fun h hh hh' => common_plane_prob ℙ hh hh' (fun q hq => by
    obtain ⟨j, ⟨h2, h3⟩, h4⟩ := mem_rowsN.1 hq
    exact (rowArcs_spec (hL.adm (Nat.succ_pos N) hN) h2 (by omega) h4).2.1) hK (im_period hL (Nat.succ_pos N) hN hK0) p' hp' e r
      hν hμ g1 g2 g3 g4⟩

/-- The estimates off the discs for all types at a rational angle, with one margin γ for all sequences h. -/
theorem rowsJ_unif (hJ : Complete α J) (b z : ℝ) (e : Ends) {ν : ℝ}
    (hK : IsCompact K) (p' : ∀ a : Σ L, Ω L, ι' a → ℂ)
    (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0))
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α J).c) :
    ∃ γ > 0, ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      PlaneContours ℙ h e (π*α) (rowsJ α J) r K (-π) p' γ := by
  have hL := hJ.isLen
  have : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := margin_rowsJ hJ b z hK hK0
  exact ⟨e.r * γ, mul_pos (by exact_mod_cast e.r_pos) hγ, fun h hh hh' => common_plane_prob ℙ hh hh' (fun q hq => by
    rcases mem_rowsJ.1 hq with ⟨j, ⟨h2, h3⟩, h4⟩ | h4
    · exact (rowArcs_spec hJ.toAdm h2 h3.le h4).2.1
    · exact (lastArcs_spec hJ h4).2) hK (im_period hL hJ.one_le le_rfl hK0) p' hp' e r hν hμ g1 g2 g3 g4⟩

/-- `local_irrational_of_est` with τ, γ and p' chosen before h. -/
theorem local_irrational_unif (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) (N : ℕ) :
    ∃ (τ : ℝ) (k' : (Σ L, Ω L) → ℕ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (F a.1 a.2) α j)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
          (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
          (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
          Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
            ∀ j ∈ Icc 1 N, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2)
              (π*α) (row α j).u (row α j).v ε η (w + rowTau α j) := by
  have hL := inf_of_irrational h0 h1 hi
  have c1 := mul_pos Real.pi_pos (hL.c_pos (Nat.succ_pos N) le_top)
  obtain ⟨δ, d1, d2⟩ : ∃ δ : ℝ, (∀ j ∈ Finset.Icc 1 N, δ < π * (row α (j+1)).d) ∧ 0 < δ := by
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.Icc 1 N, δ < π * (row α (j+1)).d := (eventually_all_finset _).2 fun j _ =>
      eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (mul_pos Real.pi_pos (hL.d_pos (j+1) (by omega) (ENat.natCast_lt_top _))))
    exact (h2.and self_mem_nhdsWithin).exists
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx (lt_min c1 d2)
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (Finset.Icc 1 N) (σ := fun j => (row α j).σ)
    (fun j => Plane.sg_sq α j) e.r_pos (fun j hj => phaseOn_ordinary ℙ hL b z e he r hr hν hF (fun j h1 _ => h32 j h1) h12 hx
      (Finset.mem_Icc.1 hj).1 le_top) t0
  rw [Finset.coe_Icc] at g6 g7
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c ∧ |w.im| < δ := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith [min_le_left (π * (row α (N+1)).c) δ],
      by linarith [min_le_right (π * (row α (N+1)).c) δ]⟩
  obtain ⟨γ, hγ, H⟩ := rowsN_unif ℙ h0 h1 hL b z e (CRect_compact _ _ _ _) p' g4 r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (Inv.thmA_irrational_of_est ℙ h0 h1 hi hz hd e he r hr hν hF h32).2.2.2 f hε) (N := N) le_top
    (fun w hw => ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) fun _ _ w hw j j1 j2 =>
      ((hK0 w hw).2.2.trans (d1 j (Finset.mem_Icc.2 ⟨j1, j2⟩))).ne
  exact ⟨τ, k', p', γ, g1, hγ, g5, fun h hh hh' =>
    (H h hh hh').countN ℙ hh hh' hF hL le_top (fun w hw => ⟨(hK0 w hw).1, (hK0 w hw).2.1⟩) g6 g3 g7⟩

/-- `local_rational_of_est` with τ, γ and p' chosen before h. -/
theorem local_rational_unif (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends)
    (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) ℙ
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) :
    ∃ (τ : ℝ) (ς : (Σ L, Ω L) → ℂ) (k' : (Σ L, Ω L) → ℕ) (p' : ∀ a, Fin (k' a) → ℂ) (γ : ℝ),
      0 < τ ∧ 0 < γ ∧ (∀ a, ς a * ς a = 1 ∧ ∀ w, Qplane (r a.1 a.2)
        (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς a * Qplane (r a.1 a.2) w) ∧
      ZeroList ℙ (typesJ J) (fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
        (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
          (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
          (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
          Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) (CRect x₁ x₂ 0 τ) γ fun a ε η w =>
            (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2)
              (π*α) (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
            ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (ς a)
              (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1) := by
  have hL := hJ.isLen
  choose ς hς using fun a : Σ L, Ω L => exists_omega hJ (r a.1 a.2)
  have h32' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j) := fun j h1 h2 => h32 j h1 (by exact_mod_cast h2)
  obtain ⟨τ₀, t0, t1, t2⟩ := Inv.exists_margin (isClosed_singleton (x := (0:ℝ))).isOpen_compl h12 hx
    (mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl))
  obtain ⟨τ, k', p', C₂, c₃, g1, g2, g3, g4, g5, g6, g7⟩ := rect_zeros ℙ (typesJ J)
    (Ψ := fun i a => psiJ (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (ς a) (F a.1 a.2) α J i)
    (σ := Sum.elim (fun j => (row α j).σ) (lastSg α J)) (by
      rintro (j | (_ | _))
      · exact Plane.sg_sq α j
      · exact Plane.sg_sq α J
      · exact (neg_mul_neg _ _).trans (Plane.sg_sq α J)) e.r_pos (by
      rintro (j | b') hj
      · have hj' := Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)
        exact phaseOn_ordinary ℙ hL b z e he r hr hν hF h32' h12 hx hj'.1 (by exact_mod_cast hj'.2)
      · exact phaseOn_terminal ℙ hL b z e he r hr hν hF h32' h12 hx rfl (fun a => (hς a).1) (fun a => (hς a).2) b') t0
  have m1 : ∀ j ∈ Ico 1 J, (Sum.inl j : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun j hj =>
    Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_Ico.2 hj))
  have m2 : ∀ b, (Sum.inr b : ℕ ⊕ Bool) ∈ (typesJ J : Set (ℕ ⊕ Bool)) := fun b =>
    Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ b))
  have hK0 : ∀ w ∈ CRect x₁ x₂ 0 τ, w.re ≠ 0 ∧ |w.im| < π * (row α J).c := fun w hw => by
    obtain ⟨m1, m2⟩ := mem_CRect₀ hw
    exact ⟨t2 ⟨by linarith [m1.1], by linarith [m1.2]⟩, by linarith⟩
  obtain ⟨γ, hγ, H⟩ := rowsJ_unif ℙ hJ b z e (CRect_compact _ _ _ _) p' g4 r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (Inv.thmA_rational_of_est ℙ hJ hd e he r hr hν hF h32 hIs h523).2.2.2 f hε) hK0
  exact ⟨τ, ς, k', p', γ, g1, hγ, hς, g5, fun h hh hh' =>
    (H h hh hh').countJ ℙ hh hh' hF hJ hK0 (fun a => (hς a).2) (g6.mono fun a h1 j hj => h1 _ (m1 j hj))
      (g6.mono fun a h1 b' _ => h1 _ (m2 b')) g3 (g7.mono fun a h1 j hj => h1 _ (m1 j hj))
      (g7.mono fun a h1 b' _ => h1 _ (m2 b'))⟩

end FromEst
end XXZ.AnnalsGibbs.TBA.Trunc

/-! ### The finite chains -/

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open Raw (likely)
open Trunc (ZeroList Contours LocalO LocalT arcShifts rowsN rowsJ typesJ psiP psiJ lastTy rowTau mul)
open Har (Rect)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν α x₁ x₂ : ℝ}

/-- p_z(b,z) = ν - 1/2 for the function P of (4.27), since p = P. -/
theorem der_plane (h0 : 0 < α) (h1 : α ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    HasDerivAt (fun z => Pr α b z) (ν-1/2) z :=
  hz.congr_of_eventuallyEq (.of_forall fun y => (pressure_easyPlane h0 h1 b y).symm)

variable [∀ L, Nonempty (Sector L (m L))] (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

set_option quotPrecheck false
local notation "𝐅[" i "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (Sigma.fst i)
local notation "𝐐[" i "]" => Qplane (r (Sigma.fst i) (Sigma.snd i))
local notation "ℙ" => gibbs per (π*α) a g V b

include h0 h1 hm hν hν' hn hz hr h12 hx

/-- **The common contours near a compact interval at an irrational angle**, for all rows j ≤ N of the table: there are τ, γ > 0
and the zeros p' of the functions 1 + Ψ_j such that for every h_L → ∞, h_L = o(L), the estimates `Trunc.LocalO` hold on the
common contours of both scales in {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ}, with probability tending to one (`Trunc.Contours`). -/
theorem contours_irrational (hi : Irrational α) (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (N : ℕ) :
    ∃ (τ : ℝ) (k' : (Σ L, Sector L (m L)) → ℕ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ), 0 < τ ∧ 0 < γ ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiP 𝐡[i] 𝐅[i] α j) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ),
          (∀ i n, ∃ σ ∈ arcShifts (π*α) (rowsN α N), 𝐐[i] (p₀ i n + σ) = 0) ∧
          (∀ i, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ i) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
          Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
            fun i ε η w => ∀ j ∈ Icc 1 N, LocalO 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (row α j).u (row α j).v ε η (w + rowTau α j) :=
  Trunc.local_irrational_unif _ h0 h1 hi (Rows.field_nonpos hν hν' hz) (der_plane h0 h1 hz) _ (ends_unit per a g) r
    (conj_plane hF hr) (num hn _ _) (hol_plane hF hr)
    (fun _ hj => sec_plane hF h0 h1 hm hν (by linarith) hn hz hj (by rw [(len_eq_top_iff h0 h1).2 hi]; exact le_top))
    h12 hx N

/-- **The common contours near a compact interval for all types at a rational angle** α = p/s ∈ (0,1/2], p and s coprime: the
statement of `contours_irrational` for the ordinary rows j < J and for both types of the last pair at the same time, for the
prescribed bases; ς = ω_* is the sign in Q(w + 2sη) = ω_*Q(w). -/
theorem contours_rational {p s J : ℕ} (hps : p.Coprime s) (hα : α = p / s) (hJ : Complete α J)
    (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L)) :
    ∃ (τ : ℝ) (ς : (Σ L, Sector L (m L)) → ℂ) (k' : (Σ L, Sector L (m L)) → ℕ) (p' : ∀ i, Fin (k' i) → ℂ) (γ : ℝ),
      0 < τ ∧ 0 < γ ∧ (∀ i, ς i * ς i = 1 ∧
        ∀ w, 𝐐[i] (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς i * 𝐐[i] w) ∧
      ZeroList ℙ (typesJ J) (fun n i => psiJ 𝐡[i] (ς i) 𝐅[i] α J n) (Rect x₁ x₂ 0 (2*τ)) p' ∧
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
        ∃ (k : (Σ L, Sector L (m L)) → ℕ) (p₀ : ∀ i, Fin (k i) → ℂ),
          (∀ i n, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), 𝐐[i] (p₀ i n + σ) = 0) ∧
          (∀ i, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ i) u : ℕ∞) =
            ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun w => 𝐐[i] (w + σ)) u) ∧
          Contours (likely ℙ) (fun i => i.1) (fun i => h i.1) (fun i => Sum.elim (p₀ i) (p' i)) (CRect x₁ x₂ 0 τ) γ
            fun i ε η w =>
              (∀ j ∈ Ico 1 J, LocalO 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
              ∀ c, LocalT 𝐡[i] 𝐐[i] 𝐅[i] (π*α) (ς i) (lastTy α J c).2.1 (lastTy α J c).2.2 ε η (w + (lastTy α J c).1) := by
  have hF' := fixed_preset h0 h1 hF
  obtain ⟨Is, hIs⟩ : ∃ I, DataRow α b z J I :=
    have h2 := exists_I hJ.isLen b z hJ.one_le le_rfl
    ⟨_, h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨τ, ς, k', p', γ, H⟩ := Trunc.local_rational_unif ℙ hJ (der_plane h0 h1 hz) (ends per a g)
    (ends_unit per a g) r (conj_plane hF' hr) (num hn _ _) (hol_plane hF' hr) (fun j hj hj2 => sec_plane hF' h0 h1 hm hν
      (by linarith) hn hz hj ((by exact_mod_cast hj2 : (j:ℕ∞) ≤ J).trans hJ.isLen.eq_len.le)) hIs
    (node_plane hps hα h0 h1 hJ hF hm hν hν' hn hz hr hIs) h12 hx
  exact ⟨τ, ς, k', p', γ, H⟩

#print axioms der_plane
#print axioms contours_irrational
#print axioms contours_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
