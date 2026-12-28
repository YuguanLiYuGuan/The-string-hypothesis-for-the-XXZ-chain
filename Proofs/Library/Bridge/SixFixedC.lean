import Bridge.SixPieceC
import Bridge.SixRates

/-!
Theorems 6.1 and 6.2 for Δ > 1 (13b_precision.tex:5-15; 13c_distinct.tex:2-7, 234-272), t = arcosh Δ.

The premises are those of `Inv.thmA_easyAxis_of_est`, the inputs of Theorem A for Δ > 1; ρ_j = T_j - H_j are the equilibrium
densities.  The centres are points of ℝ/2πℤ.

* `far_easyAxis`: over one interval of centres all but few strings of a fixed length have a deviation at most e^{-cL}.
* `strong_easyAxis`: Theorem 6.1, first part.  If h_L → ∞ and h_L = o(L), the strings of Theorem A(ii) can be chosen such that,
  with probability tending to one, every deviation is at most e^{-h_L}, every centre is an available position, and strings of one
  length have different centres.
* `fixed_easyAxis`: Theorem 6.2.  There are numbers c_{j,K} > 0 for the lengths j and the compact sets K of centres without the
  points 0 and π such that for every sequence h_L the strings of Theorem 6.1 can be chosen with the following property: for all j
  and K, with probability tending to one, the strings of the length j over K have a deviation at most e^{-c_{j,K}L}.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Seg
open Inv (HolExt SecEst UnitTwist)

/-- The point y of the class ξ that is closest to x has the distance of ξ from the class of x. -/
theorem lift_circ (x : ℝ) (ξ : Circ) : ∃ y : ℝ, (y : Circ) = ξ ∧ |y - x| ≤ dist ξ (x : Circ) := by
  refine ⟨x + rep (ξ - x), by rw [AddCircle.coe_add, rep_coe, add_sub_cancel], ?_⟩
  have h1 := (AddCircle.norm_coe_eq_abs_iff (2*π) (x := rep (ξ - x)) (by positivity)).2 (by
    rw [abs_of_pos (by positivity : 0 < 2*π), mul_div_cancel_left₀ _ (two_ne_zero)]; exact rep_abs _)
  rw [rep_coe] at h1
  rw [add_sub_cancel_left, dist_eq_norm, h1]

/-- The half circles (0,π) and (π,2π) lie in (0,2π)∖{π}. -/
theorem half_mem {x₁ x₂ x : ℝ} (h : 0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) (hx : x ∈ Icc x₁ x₂) :
    0 < x ∧ x < 2 * π ∧ x ≠ π := by
  have := Real.pi_pos
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.2]⟩
  · exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.1]⟩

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

/-- **The loss of few strings of the length i over the image of [x₁,x₂] for Δ > 1** (13c_distinct.tex:234-272).  Let the image of
the compact interval [x₁,x₂] ⊂ (0,2π)∖{π} be contained in the domain of the centres.  There is c > 0 such that for every κ > 0,
with probability tending to one, at most κN strings of the length i with centre in this image of a family with the deviations
e^{-10 b_L} have a deviation larger than e^{-cL}. -/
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
  obtain ⟨hD, hw⟩ := roots_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32
  -- a larger interval
  have hU : IsOpen ((Ioi (0:ℝ) ∩ (Iio (2*π) ∩ {π}ᶜ)) ∩ (fun x : ℝ => (x : Circ)) ⁻¹' halfC e) :=
    (isOpen_Ioi.inter (isOpen_Iio.inter isClosed_singleton.isOpen_compl)).inter
      ((halfC_open e).preimage (AddCircle.continuous_mk' _))
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin hU h12 (fun x hx => ⟨half_mem h0 hx, hG (mem_image_of_mem _ hx)⟩) one_pos
  have h4 : x₁ - τ ≤ x₂ + τ := by linarith
  have hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π := fun x hx => (hτ' hx).1
  obtain ⟨γ, τ', b₀, M, k, k', p₀, p', H⟩ := data_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' h4 hx i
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

/-- **Theorem 6.1, first part, for Δ > 1** (13b_precision.tex:5-15). -/
theorem strong_easyAxis {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings (fun j : ℕ => j) Circ (n L ω), Strong ℙ e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC e) (fun L ω i => posC (r L ω i))
      (fun L ω j => PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j)) h S := by
  obtain ⟨hD, hw⟩ := roots_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32
  exact strong_circle e e.r_pos hw hD hh fun _ _ h12 h0 _ J hJ _ hδ =>
    piece_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' h12.le (fun _ hx => half_mem h0 hx) J hJ hδ

/-- **Theorem 6.2 for Δ > 1** (13c_distinct.tex:2-7).  There are numbers c_{j,K} > 0 for the lengths j and the sets K of centres
such that for all h_L → ∞, h_L = o(L), there is one family of strings with the properties of Theorem 6.1 (deviation at most
e^{-h_L}, centres at available positions, different for strings of one length), in which, for every length j and every compact set
K in the domain of the centres without the points 0 and π, the strings of the length j with centre in K have a deviation at most
e^{-c_{j,K}L}, with probability tending to one. -/
theorem fixed_easyAxis :
    ∃ c : ℕ → Set Circ → ℝ, (∀ j K, 0 < c j K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings (fun j : ℕ => j) Circ (n L ω), Strong ℙ e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
          (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC e) (fun L ω i => posC (r L ω i)) (fun L ω j =>
            PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j)) h S ∧
        ∀ j, ∀ K : Set Circ, IsCompact K → K ⊆ halfC e \ {0, ((π:ℝ) : Circ)} → Tendsto (fun L => ℙ L {ω |
          ¬ (S L ω).NearOn (axisH (Real.arcosh Δ)) (fun i => posC (r L ω i)) j K (Real.exp (-c j K * L))}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := roots_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32
  exact fixed_circle_uniform (Pos := fun L ω j =>
      PosC (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j)) e e.r_pos hw hD
    (fun h hh hh' x₁ x₂ h12 h0 _ J hJ δ hδ =>
      piece_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' h12.le (fun x hx => half_mem h0 hx) J hJ hδ)
    fun h hh hh' i hi x₁ x₂ h12 h0 hG => far_easyAxis ℙ hΔ hl hT hz hd e he r hr hν hF h32 hh hh' hi h12.le h0 hG

#print axioms far_easyAxis
#print axioms strong_easyAxis
#print axioms fixed_easyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Six
