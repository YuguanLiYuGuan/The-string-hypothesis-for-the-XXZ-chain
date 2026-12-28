import AFOSixAxisChain
import AFOSixStrongP
import Bridge.SixFixedP

/-! Additional estimate used by the existing transfer to Laws.
Adapted from Bridge.SixFixedR, SixFixedC and SixFixedP. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology Real ComplexConjugate
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF

section
open Asg Raw Trunc Axis Lim Seg
open Inv (CRect HolExt SecEst UnitTwist)
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {b z ν : ℝ} (e : Ends) (he : UnitTwist e)
  (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
    (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D))
  (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f y ∂(rootM (e.r * L) (r L ω)) - ∫ y, f y ∂(Axis.target volume 1
        (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0))
include hl hT he hr hν hF h32 hμ

theorem far_isotropic {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {i : ℕ}
    (hi : 1 ≤ i) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hG : Icc x₁ x₂ ⊆ halfR e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => ℙ L {ω | ¬ ∀ S : Strings (fun j : ℕ => j) ℝ (n L ω),
      Fits volume (fun j : ℕ => j) (axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) (e.r * L)
        (fun i => posR (r L ω i)) ε S →
      S.Near (axisH 1) (halfR e) (fun i => posR (r L ω i)) (Real.exp (-(10 * bL (h L) L))) →
      (∀ s, Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 (S.t s)) (S.c s)) → Sep S →
      ((far S (axisH 1) (fun i => posR (r L ω i)) i (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)})
        atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := AF.roots_isotropic (b := b) (z := z) ℙ hl hT e he r hr hν hF h32 hμ
  -- a larger interval
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin ((halfR_open e).sdiff isClosed_singleton) h12 hG one_pos
  have h0 : x₁ - τ ≤ x₂ + τ := by linarith
  have hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0 := fun x hx => (hτ' hx).2
  obtain ⟨γ, τ', b₀, M, k, k', p₀, p', H⟩ := AF.data_isotropic (b := b) (z := z) ℙ hl hT e he r hr hν hF h32 hμ hh hh' h0 hx i
  have h3 := far_axis (lam := volume) coord_line (fun x ξ => ⟨ξ, rfl, le_rfl⟩) one_pos e.r_pos hw hD (halfR_null e) hi
    (by linarith) h12 (by linarith) (injOn_id _) (by rw [image_id]; exact fun x hx => (hτ' (Ioo_subset_Icc_self hx)).1)
    hh hh' H (Px := fun L ω j => Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j))
    (fun L ω k ξ h y _ (h' : y = ξ) => h' ▸ h) fun k hk hki ε hε δ hδ => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [posPsi_row]
      exact Inv.close_psi_isotropic_of_est ℙ (hl z b) (hT z b) e he r hr hν hF h32 (by omega) h0 hx hε hδ
  simpa only [image_id] using h3

#print axioms AF.far_isotropic
end

section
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

theorem far_easyAxis {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {i : ℕ}
    (hi : 1 ≤ i) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (h0 : 0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π)
    (hG : (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC e) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => ℙ L {ω | ¬ ∀ S : Strings (fun j : ℕ => j) Circ (n L ω),
      Fits volume (fun j : ℕ => j) (axisH (Real.arcosh Δ)) (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC e) (e.r * L)
        (fun i => posC (r L ω i)) ε S →
      S.Near (axisH (Real.arcosh Δ)) (halfC e) (fun i => posC (r L ω i)) (Real.exp (-(10 * bL (h L) L))) →
      (∀ s, PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) (S.t s)) (S.c s)) →
      Sep S → ((far S (axisH (Real.arcosh Δ)) (fun i => posC (r L ω i)) i ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂)
        (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := AF.roots_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ
  -- a larger interval
  have hU : IsOpen ((Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) ∩ (fun x : ℝ => (x : Circ)) ⁻¹' halfC e) :=
    (isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)).inter
      ((halfC_open e).preimage (AddCircle.continuous_mk' _))
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin hU h12 (fun x hx => ⟨half_mem h0 hx, hG (mem_image_of_mem _ hx)⟩) one_pos
  have h4 : x₁ - τ ≤ x₂ + τ := by linarith
  have hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π := fun x hx => (hτ' hx).1
  obtain ⟨γ, τ', b₀, M, k, k', p₀, p', H⟩ := AF.data_easyAxis (b := b) (z := z) ℙ hΔ hl hT e he r hr hν hF h32 hμ hh hh' h4 hx i
  refine far_axis (lam := volume) coord_circ lift_circ (Real.arcosh_pos hΔ) e.r_pos hw hD (halfC_null e) hi
    (by linarith) h12 (by linarith) (fun x h1 y h2 h => ?_) (image_subset_iff.2 fun x hx => (hτ' (Ioo_subset_Icc_self hx)).2)
    hh hh' H (Px := fun L ω j =>
      PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j))
    (fun L ω k ξ ⟨x, h1, h2, h3⟩ y h5 h6 => ?_) fun k hk hki ε hε δ hδ => ?_
  · have h5 := hx x (Ioo_subset_Icc_self h1)
    have h6 := hx y (Ioo_subset_Icc_self h2)
    exact circ_inj_Ioo ⟨h5.1, h5.2.1⟩ ⟨h6.1, h6.2.1⟩ h
  · have h7 := hx y (Ioo_subset_Icc_self h5)
    exact circ_inj_Ioo h1 ⟨h7.1, h7.2.1⟩ (h2.trans h6.symm) ▸ h3
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [posPsi_row]
    exact Inv.close_psi_easyAxis_of_est ℙ hΔ (hl z b) (hT z b) e he r hr hν hF h32 (by omega) h4 hx hε hδ

#print axioms AF.far_easyAxis
end

section
open Asg Raw Trunc Axis Lim Plane
open Har (Rect Rect_mono)
open Inv (CRect HolExt UnitTwist SecEst dimR)
open Ang (reflCyl)

variable {α : ℝ} {x₁ x₂ : ℝ}
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {n : ∀ L, Ω L → ℕ} {h : ℕ → ℝ}


variable (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
 (e : Ends) (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
include h0 h1 hi hz he hr hν hF h32 hμ

theorem far_irrational (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (i : Sp ⊤) {a₁ a₂ : ℝ}
    (g1 : a₁ < x₁) (g2 : x₁ ≤ x₂) (g3 : x₂ < a₂) (hx : Icc a₁ a₂ ⊆ halfR e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun L => P L {ω | ¬ ∀ S : Strings (fun i : Sp ⊤ => i.1.len α) ℝ (n L ω),
        Fits volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
          (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (halfR e) (e.r * L) (fun i => posP (r L ω i)) ε S →
        S.Near (fun i k => ((angle α i.1 k : ℝ) : Circ)) (halfR e) (fun i => posP (r L ω i))
          (Real.exp (-(10 * bL (h L) L))) →
        (∀ s, Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α (S.t s).1.idx) (S.c s)) → Sep S →
        ((far S (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i (Icc x₁ x₂)
          (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)}) atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h1 hi
  have hD := Dn_of_competitor hL (eqComp hL b z)
  have g4 : a₁ ≤ a₂ := by linarith
  have hx0 : ∀ x ∈ Icc a₁ a₂, x ≠ 0 := fun x hx' => (hx hx').2
  obtain ⟨ε₀, τ, b₀, M, γ, k, k', p₀, p', m1, hγ, -, -, -, -, -, m5, m6⟩ :=
    AF.data_irrational (b := b) (z := z) P h0 h1 hi hz e he r hr hν hF h32 hμ hh hh' g4 hx0 i.1.idx
  have key := far_of_contours coord_plane (fun x ξ => ⟨ξ, rfl, (Real.dist_eq _ _).ge⟩) e.r_pos
    (roots_plane P e hD hμ) hD (halfR_null e)
    (T := typesN i.1.idx) (fun k _ => (Species.data hL k.1 (Species.idx_mem k.2)).len_pos) (mem_typesN.2 le_rfl)
    (hgt_inj hL i) (hgt_after hL i) g1 g2 g3 (injOn_id _)
    (by rw [image_id]; exact fun x hx' => (hx (Ioo_subset_Icc_self hx')).1) hh hh' m5.width hγ m5.con
    (fun i => Plane.sg_sq α _) m5.low m5.phase
    (m5.modulus.mono fun a ha i hi x hx' => ha i hi x (Ioo_subset_Icc_self hx')) m1 m1
    (m5.loc.mono fun a ha ε e1 e2 D e3 e4 e5 => ha ε e1 e2 D e3 e4 e5 _ subset_rfl) (Eventually.of_forall m5.pts) m6
    (Px := fun L ω i => Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α i.1.idx))
    (Eventually.of_forall fun a k ξ hk y _ hy => by rw [← hy] at hk; exact hk) fun k _ hki ε hε δ hδ => by
      have hne : i.1.idx ≠ k.1.idx := fun h => hki (Subtype.ext ((ordinary_eq k.2 (ENat.natCast_lt_top _)).trans
        (h ▸ (ordinary_eq i.2 (ENat.natCast_lt_top _)).symm)))
      simp only [pos_row]
      exact ImpZ.close_psi_of_est P h0 h1 hi b z e he r hr hν hF h32 (Species.idx_mem i.2).1 (Species.idx_mem k.2).1 hne g4
        hx0 hε hδ
  simpa only [image_id] using key

#print axioms AF.far_irrational
end
end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
