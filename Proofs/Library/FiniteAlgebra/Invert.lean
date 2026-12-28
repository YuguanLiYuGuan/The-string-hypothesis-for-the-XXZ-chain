import XXZ.PhaseThreeInvertSites
import XXZ.PhaseThreeNodes
import XXZ.BetheTransferPolynomial
import XXZ.BetheTransferContinuity
import Mathlib.Topology.Instances.Matrix

/-! Step 14, the inversion relation for the homogeneous double row.  For
fixed u the product of the two normalized transfers is continuous in the
site shifts. The separate 2L scalar evaluations therefore determine the
first 2L scalar coefficients in the homogeneous limit. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step37.Reduce

/-- A common system of coefficients for both signs of the spectral
parameter. The site shifts can be arbitrary. -/
theorem exists_crossingCoeffs (L M : ℕ) {η : ℝ} (hη : 0 < η) (δ : Fin L → ℂ) :
    ∃ B : ℕ → Matrix (Sector L M) (Sector L M) ℂ,
      ∀ u : ℝ, sinh ((u:ℂ)+η) ≠ 0 →
      (forward L (2 * cosh η) B).map (evalRingHom (t η u)) =
        ((kappa (2 * cosh η)).eval (t η u)) ^ L • Bethe.inhomogeneousSectorTransfer L M η δ u ∧
      (backward L (2 * cosh η) B).map (evalRingHom (t η u)) =
        ((kappa (2 * cosh η)).eval (t η u)) ^ L • Bethe.inhomogeneousSectorTransfer L M η δ (-(u:ℂ)) := by
  obtain ⟨T,ht,he⟩ := Bethe.TransferPolynomial.sectorTransfer_polynomial L M (pos_sinh hη) δ
  have h (u : ℂ) : T.map (evalRingHom (cosh (2*u+η))) =
      Bethe.inhomogeneousSectorTransfer L M η δ u := Matrix.ext (he u)
  refine ⟨crossingCoeffs η T, fun u hu => ?_⟩
  unfold t
  rw [forward_eval hu ht, backward_eval hu ht, h, h]
  exact ⟨rfl,rfl⟩

theorem exists_inversion (L M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ → Matrix (Sector L M) (Sector L M) ℂ, IsInversion L (2 * cosh η) B ∧
      ∀ u : ℝ, 0 < u → (forward L (2 * cosh η) B).map (evalRingHom (t η u)) =
        ((kappa (2 * cosh η)).eval (t η u)) ^ L • Bethe.inhomogeneousSectorTransfer L M η 0 u := by
  choose B hB using exists_crossingCoeffs L M hη
  refine ⟨B 0, ?_, fun u hu => (hB 0 u (pos_denom hη hu)).1⟩
  let x := 2 * cosh (η:ℂ)
  let A := fun δ => backward L x (B δ) * forward L x (B δ)
  let H := Bethe.inhomogeneousSectorTransfer L M (η:ℂ)
  let c := fun u : ℝ => (kappa x).eval (t η u) ^ L
  have ha (δ : Fin L → ℂ) (u : ℝ) (hd : sinh ((u:ℂ)+η) ≠ 0) :
      (A δ).map (evalRingHom (t η u)) = (c u * c u) • (H δ (-(u:ℂ)) * H δ u) := by
    obtain ⟨hf,hb⟩ := hB δ u hd
    dsimp only [A,x,c,H]
    rw [Matrix.map_mul, hb, hf, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hlim (u : ℂ) :
      Tendsto (fun s => H (movingSites s) u) (𝓝[≠] 0) (𝓝 (H 0 u)) :=
    Bethe.inhomogeneousSectorTransfer_tendsto_sites L M η (δ:=movingSites) (δ₀:=0)
      (u:=fun _ => u) movingSites_tendsto tendsto_const_nhds
  have ht : ∀ z ∈ t η '' Set.Ioi 0, ∀ i j, Tendsto (fun s => (A (movingSites s) i j).eval z)
      (𝓝[≠] 0) (𝓝 ((A 0 i j).eval z)) := by
    rintro _ ⟨u,hu,rfl⟩ i j
    have ht' : Tendsto (fun s => (A (movingSites s)).map (evalRingHom (t η u)))
        (𝓝[≠] 0) (𝓝 ((A 0).map (evalRingHom (t η u)))) := by
      simp_rw [fun δ => ha δ u (pos_denom hη hu)]
      exact ((hlim (-(u:ℂ))).mul (hlim u)).const_smul _
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht' i) j
  have hs : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ j : Bool × Fin L,
      ∃ r : ℂ, (A (movingSites s)).map (evalRingHom (movingNodes η s j)) = r • 1 := by
    filter_upwards [movingNodes_scalar L M hη] with s hs j
    obtain ⟨u,he,hd,r,hr⟩ := hs j
    change H (movingSites s) (-(u:ℂ)) * H (movingSites s) u = r • 1 at hr
    rw [he, ha _ _ hd, hr, smul_smul]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := scalar_limit (d:=4*L) (t_infinite hη) (fun s => A (movingSites s)) (A 0)
    (movingNodes (L:=L) η) (Eventually.of_forall fun s =>
      inversion_degree L x (B (movingSites s))) ht (movingNodes_tendsto hη) (movingNodes_inj hη) hs
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hp
  exact isInversion_of_dvd p hp

end XXZ.Step37.Reduce
