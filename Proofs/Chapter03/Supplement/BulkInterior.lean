import Bridge.StepsLocalSector

/-! Proposition 3.2 (iii). A positive observable supported between two free pieces.
The larger part of the complement provides the factor of order L^(-1/2). -/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX Clu Steps
open Inversion.Reorder (op density density_trace)
variable {N D L M : ℕ}

/-- The trace against the conditional state is precisely the Gibbs average over
the eigenvectors of the sector, independently of the tilt. -/
theorem conditional_average (b z Δ gL gR φ : ℝ) (periodic : Bool)
    {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ)
    (he : Eigen Δ gL gR φ periodic e E) (A : Physical L) :
    (condState M (exponent b z Δ gL gR φ periodic L) * A).trace.re =
      ∑ i, boltzmann (fun j => -b * E j) i * (⟪liftVector (e i), op A (liftVector (e i))⟫_ℂ).re := by
  let K := exponent b z Δ gL gR φ periodic L
  have hk := exponent_self b z Δ gL gR φ periodic L
  let p := boltzmann (fun i => -b * E i)
  let ψ := fun i => liftVector (e i)
  have hp : (density p ψ).trace.re = 1 := by
    have h := density_trace (boltzmann fun i => -b * E i) ψ 1
    simp only [Matrix.one_mul, conjTranspose_one, op, map_one, one_apply_eq_self, ψ, lift_unit e,
      one_pow, mul_one, sum_boltzmann] at h
    exact h
  have hproj := (projected_eq hk (basis_projection e)
    (fun i => sector_gibbs_action b z Δ gL gR φ periodic e i (E i) (he i))).1
  rw [boltzmann_shift, sector_star] at hproj
  let a := (∑ i, Real.exp (-b * E i + z*((M:ℝ)-L/2))) / partition K
  have ha : 0 < a := div_pos (sum_weight_pos _) (partition_pos hk)
  have hc : condState M K = density p ψ := by
    change sector L M * state K * sector L M = (a:ℂ) • density p ψ at hproj
    rw [condState, mass, sector_star, hproj, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      hp, mul_one, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_smul]
  rw [hc, trace_mul_comm]
  simp only [density, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, mul_vecMulVec, trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

/-- Remove the shorter outside piece without conditioning. -/
theorem free_piece {b z Δ B : ℝ} (hB : bound b z Δ 0 0 ≤ B) (o : Bool)
    {X : Physical N} (hX : 0 ≤ X) (D : ℕ) :
    (mean (freeExponent b z Δ (N+D)) (join o X (1 : Physical D))).re ≤
      (((Real.exp (uniformCost B/2))^2)^2)^2 * (mean (freeExponent b z Δ N) X).re := by
  have ht := (xxz_order b z Δ 0 0 0 false o N D hB).1
  rw [free_ends] at ht
  have hJ : 0 ≤ join o X (1 : Physical D) := join_pos o hX zero_le_one
  have h := trace_pos_mul (sub_nonneg.2 ht) hJ
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, join_mul, Matrix.mul_one, trace_join, mean_one (free_self b z Δ D), mul_one] at h
  exact h

/-- Put the shorter complementary piece of length d on the left for o = false,
on the right for o = true. Either side can have zero length. -/
theorem interval_bound (R : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧
    ∀ b Δ gL gR φ : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R →
    ∀ (periodic o : Bool) (N d D : ℕ), d ≤ D → L₀ ≤ N+d+D →
    δ * (N+d+D : ℕ) ≤ (d:ℝ)+D → ∀ M : ℕ,
    ε * (N+d+D : ℕ) ≤ M → (M:ℝ) ≤ (1-ε) * (N+d+D : ℕ) →
    ∀ z : ℝ, HasDerivAt (pressure b Δ) ((M:ℝ)/(N+d+D : ℕ) - 1/2) z →
    ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I (N+d+D) M) (E : I → ℝ),
    Eigen Δ gL gR φ periodic e E → ∀ X : Physical N, 0 ≤ X →
    let A := join o (join (!o) X (1 : Physical d)) (1 : Physical D)
    ∑ i, boltzmann (fun j => -b * E j) i * (⟪liftVector (e i), op A (liftVector (e i))⟫_ℂ).re ≤
      C * (mean (freeExponent b z Δ N) X).re := by
  obtain ⟨_, _, Z, L₁, _, _, H₁⟩ := limit_free (pairBound_nonneg R R) hε
  obtain ⟨_, K, L₂, _, hK, H₂⟩ := piece_bound R hε (half_pos hδ)
  let B := 16*(Z + pairBound R R)
  refine ⟨K * (((Real.exp (uniformCost B/2))^2)^2)^2, max L₁ L₂ + 1, by positivity, ?_⟩
  intro b Δ gL gR φ hb hΔ hgL hgR periodic o N d D hd hL hD M hM hM' z hz I _ _ e E he X hX
  have hD' : δ / 2 * (N+d+D : ℕ) ≤ (D:ℝ) := by
    have h' : (d:ℝ) ≤ D := by exact_mod_cast hd
    linarith only [hD, h']
  have hbΔ := pairBound_mono hb hΔ
  have hz' := (H₁ b Δ hbΔ (N+d+D) (by omega) (by omega) M hM hM' z
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)).1
  have hB : bound b z Δ 0 0 ≤ B := by
    simp only [bound, mul_zero, abs_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (add_le_add hz' hbΔ) (by norm_num)
  obtain ⟨ha, ha'⟩ := H₂ b Δ gL gR φ hb hΔ hgL hgR periodic o (N+d) D (by omega) hD' M hM hM' z hz
    (join (!o) X (1 : Physical d)) (join_pos _ hX zero_le_one)
  dsimp only
  rw [← conditional_average b z Δ gL gR φ periodic e E he, mul_assoc K]
  exact ha.trans (ha'.trans (mul_le_mul_of_nonneg_left (free_piece hB (!o) hX d) hK.le))

#print axioms conditional_average
#print axioms free_piece
#print axioms interval_bound
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
