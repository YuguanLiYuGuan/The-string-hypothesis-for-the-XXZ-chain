import Bridge.SixPieceR
import Bridge.SixRates

/-!
Theorems 6.1 and 6.2 at Δ = 1 (13b_precision.tex:5-15; 13c_distinct.tex:2-7, 234-272).

The premises are those of `Inv.thmA_isotropic_of_est`, the inputs of Theorem A at Δ = 1; ρ_j = T_j - H_j are the equilibrium
densities.

* `far_isotropic`: over one interval of centres all but few strings of a fixed length have a deviation at most e^{-cL}.
* `strong_isotropic`: Theorem 6.1, first part.  If h_L → ∞ and h_L = o(L), the strings of Theorem A(ii) can be chosen such that,
  with probability tending to one, every deviation is at most e^{-h_L}, every centre is an available position, and strings of one
  length have different centres.
* `fixed_isotropic`: Theorem 6.2.  There are numbers c_{j,K} > 0 for the lengths j and the compact sets K of centres without the
  point 0 such that for every sequence h_L the strings of Theorem 6.1 can be chosen with the following property: for all j and K,
  with probability tending to one, the strings of the length j over K have a deviation at most e^{-c_{j,K}L}.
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

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  {b z ν : ℝ} (hz : z ≤ 0)
  (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
    (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
  (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
    (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D))
include hl hT hz hd he hr hν hF h32

/-- **The loss of few strings of the length i over [x₁,x₂] at Δ = 1** (13c_distinct.tex:234-272).  Let [x₁,x₂] be a compact
interval in the domain of the centres without the point 0.  There is c > 0 such that for every κ > 0, with probability tending to
one, at most κN strings of the length i with centre in [x₁,x₂] of a family with the deviations e^{-10 b_L} have a deviation larger
than e^{-cL}. -/
theorem far_isotropic {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {i : ℕ}
    (hi : 1 ≤ i) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hG : Icc x₁ x₂ ⊆ halfR e \ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => ℙ L {ω | ¬ ∀ S : Strings (fun j : ℕ => j) ℝ (n L ω),
      Fits volume (fun j : ℕ => j) (axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) (e.r * L)
        (fun i => posR (r L ω i)) ε S →
      S.Near (axisH 1) (halfR e) (fun i => posR (r L ω i)) (Real.exp (-(10 * bL (h L) L))) →
      (∀ s, Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 (S.t s)) (S.c s)) → Sep S →
      ((far S (axisH 1) (fun i => posR (r L ω i)) i (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)})
        atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := roots_isotropic ℙ hl hT hz hd e he r hr hν hF h32
  -- a larger interval
  obtain ⟨τ, hτ, -, hτ'⟩ := Inv.exists_margin ((halfR_open e).sdiff isClosed_singleton) h12 hG one_pos
  have h0 : x₁ - τ ≤ x₂ + τ := by linarith
  have hx : ∀ x ∈ Icc (x₁ - τ) (x₂ + τ), x ≠ 0 := fun x hx => (hτ' hx).2
  obtain ⟨γ, τ', b₀, M, k, k', p₀, p', H⟩ := data_isotropic ℙ hl hT hz hd e he r hr hν hF h32 hh hh' h0 hx i
  have h3 := far_axis (lam := volume) coord_line (fun x ξ => ⟨ξ, rfl, le_rfl⟩) one_pos e.r_pos hw hD (halfR_null e) hi
    (by linarith) h12 (by linarith) (injOn_id _) (by rw [image_id]; exact fun x hx => (hτ' (Ioo_subset_Icc_self hx)).1)
    hh hh' H (Px := fun L ω j => Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j))
    (fun L ω k ξ h y _ (h' : y = ξ) => h' ▸ h) fun k hk hki ε hε δ hδ => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [posPsi_row]
      exact Inv.close_psi_isotropic_of_est ℙ (hl z b) (hT z b) e he r hr hν hF h32 (by omega) h0 hx hε hδ
  simpa only [image_id] using h3

/-- **Theorem 6.1, first part, at Δ = 1** (13b_precision.tex:5-15). -/
theorem strong_isotropic {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    ∃ S : ∀ L ω, Strings (fun j : ℕ => j) ℝ (n L ω), Strong ℙ e.r volume (fun j : ℕ => j) (axisH 1)
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) (fun L ω i => posR (r L ω i))
      (fun L ω j => Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j)) h S := by
  obtain ⟨hD, hw⟩ := roots_isotropic ℙ hl hT hz hd e he r hr hν hF h32
  exact strong_line e e.r_pos hw hD hh fun _ _ h12 hG J hJ _ hδ =>
    piece_isotropic ℙ hl hT hz hd e he r hr hν hF h32 hh hh' h12.le (fun _ hx => (hG hx).2) J hJ hδ

/-- **Theorem 6.2 at Δ = 1** (13c_distinct.tex:2-7).  There are numbers c_{j,K} > 0 for the lengths j and the sets K of centres
such that for all h_L → ∞, h_L = o(L), there is one family of strings with the properties of Theorem 6.1 (deviation at most
e^{-h_L}, centres at available positions, different for strings of one length), in which, for every length j and every compact set
K in the domain of the centres without the point 0, the strings of the length j with centre in K have a deviation at most
e^{-c_{j,K}L}, with probability tending to one. -/
theorem fixed_isotropic :
    ∃ c : ℕ → Set ℝ → ℝ, (∀ j K, 0 < c j K) ∧ ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∃ S : ∀ L ω, Strings (fun j : ℕ => j) ℝ (n L ω), Strong ℙ e.r volume (fun j : ℕ => j) (axisH 1)
          (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) (fun L ω i => posR (r L ω i))
          (fun L ω j => Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j)) h S ∧
        ∀ j, ∀ K : Set ℝ, IsCompact K → K ⊆ halfR e \ {0} → Tendsto (fun L =>
          ℙ L {ω | ¬ (S L ω).NearOn (axisH 1) (fun i => posR (r L ω i)) j K (Real.exp (-c j K * L))}) atTop (𝓝 0) := by
  obtain ⟨hD, hw⟩ := roots_isotropic ℙ hl hT hz hd e he r hr hν hF h32
  exact fixed_line_uniform (Pos := fun L ω j => Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j)) e e.r_pos hw hD
    (fun h hh hh' x₁ x₂ h12 hG J hJ δ hδ =>
      piece_isotropic ℙ hl hT hz hd e he r hr hν hF h32 hh hh' h12.le (fun x hx => (hG hx).2) J hJ hδ)
    fun h hh hh' i hi x₁ x₂ h12 hG => far_isotropic ℙ hl hT hz hd e he r hr hν hF h32 hh hh' hi h12.le hG

#print axioms far_isotropic
#print axioms strong_isotropic
#print axioms fixed_isotropic

end XXZ.AnnalsGibbs.TBA.Bridge.Six
