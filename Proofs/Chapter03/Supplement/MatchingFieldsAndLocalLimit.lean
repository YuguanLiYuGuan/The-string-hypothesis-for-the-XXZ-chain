import AFCInterior
import Bridge.StepsLocalClt
import CLTSector
import ProofUniformZero
import ProofUniform

/-! Proposition 3.2 (i)–(iii). The field depends on the sector at each length. -/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Gibbs Gibbs.Bond StringsIX.SlopeIX Steps

/-- For every density strictly between zero and one, the limiting field and the
finite-length matching fields are unique. The limiting field is nonpositive
at and below half filling. The last two assertions concern a free chain. -/
theorem matched_fields (b Δ : ℝ) {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (hM : Tendsto (fun L => (M L:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (z : ℝ) (Z : ℕ → ℝ), HasDerivAt (pressure b Δ) (ν-1/2) z ∧
      (∀ x, HasDerivAt (pressure b Δ) (ν-1/2) x → x = z) ∧ (ν ≤ 1/2 → z ≤ 0) ∧
      (∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) (Z L) ∧
        ∀ x, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) x → x = Z L) ∧
      Tendsto Z atTop (𝓝 z) ∧
      Tendsto (fun L : ℕ => mass (M L) (freeExponent b (Z L) Δ L) *
        Real.sqrt (2*Real.pi*L*deriv (deriv (pressure b Δ)) (Z L))) atTop (𝓝 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ L n : ℕ, 1 ≤ n → ∀ k : ℕ,
        mass k (freeExponent b (Z L) Δ n) ≤ C / Real.sqrt n := by
  classical
  obtain ⟨z, hz, hu, ht⟩ := field_exists b Δ hν hν' hM
  have hmono := (physical_derivative b Δ).1
  let Z (L : ℕ) := if h : ∃! x, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) x
      then h.exists.choose else 0
  have hZ : ∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) (Z L) := by
    filter_upwards [hu] with L h
    rw [show Z L = h.exists.choose by simp only [Z, dite_eq_left h]]
    exact h.exists.choose_spec
  have htZ := ht Z hZ
  obtain ⟨_, _, H⟩ := local_clt b Δ hν hν' hM
  refine ⟨z, Z, hz, fun x hx => hmono.injective (hx.deriv.trans hz.deriv.symm), ?_,
    hZ.mono fun L h => ⟨h, fun x hx => hmono.injective (hx.deriv.trans h.deriv.symm)⟩,
    htZ, (H Z hZ).2.2, ?_⟩
  · intro hν₂
    obtain ⟨_, h⟩ := compare_cosh b Δ
    obtain ⟨w, ⟨hw, hw'⟩, -⟩ := pressure_tilt (pressure_convex b Δ) (pressure_unique b Δ)
      (pressure_strict b Δ) (pressure_even b Δ) h hν hν₂
    exact (hmono.injective (hz.deriv.trans hw'.deriv.symm)).trans_le hw
  · obtain ⟨R, hR⟩ := htZ.abs.bddAbove_range
    have hbound (L : ℕ) : |Z L| ≤ R := hR ⟨L,rfl⟩
    obtain ⟨C, _, _, hC, _, hb⟩ := law_bounds (J := R + pairBound b Δ)
      (add_nonneg ((abs_nonneg _).trans (hbound 0)) (pairBound_nonneg b Δ))
    exact ⟨C, hC, fun L n hn => (hb b (Z L) Δ (add_le_add_left (hbound L) _) n hn).1⟩

/-- Uniform O(1) in the sector logarithm. This includes twisted rings with twist
varying arbitrarily with length, and the two end fields. -/
theorem sector_log (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (L₀ : ℕ), 0 < K ∧
    ∀ b Δ gL gR φ : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R →
    ∀ (periodic : Bool) (L : ℕ), L₀ ≤ L → ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L →
    ∀ z : ℝ, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
      |Real.log (sectorZ M (exponent b 0 Δ gL gR φ periodic L)) -
        L * (pressure b Δ z - z * ((M:ℝ)/L - 1/2)) + Real.log L / 2| ≤ K := by
  obtain ⟨c, C, Z, L₀, hc, hC, H⟩ := limit_free (pairBound_nonneg R R) hε
  let A := 16*(Z + pairBound R R)
  let B := 16*pairBound R R + (2*R*R + 2*R*R)
  refine ⟨|Real.log c| + |Real.log C| + |uniformCost A| + |uniformCost B| + 1, L₀+1, by positivity, ?_⟩
  intro b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hm hm' z hz
  have hL₀ : 0 < L := by omega
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hl
  have hR := (abs_nonneg b).trans hb
  have hbΔ := pairBound_mono hb hΔ
  obtain ⟨hz', hlo, hhi⟩ := H b Δ hbΔ L (by omega) hL₀ M hm hm' z
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)
  have hA : 16*size b z Δ ≤ A := mul_le_mul_of_nonneg_left (add_le_add hz' hbΔ) (by norm_num)
  have hB : bound b 0 Δ gL gR ≤ B := by
    have hend (g : ℝ) (hg : |g| ≤ R) : |2*b*g| ≤ 2*R*R := by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    simp only [bound, Bond.size, abs_zero, zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hbΔ (by norm_num)) (add_le_add (hend _ hgL) (hend _ hgR))
  rw [sector_shift] at hlo hhi
  have hp := div_pos hc hs
  have ha := pos_of_mul_pos_left (hp.trans_le hlo) (Real.exp_pos _).le
  have h₁ := Real.log_le_log hp hlo
  have h₂ := Real.log_le_log (hp.trans_le hlo) hhi
  rw [Real.log_div hc.ne' hs.ne', Real.log_sqrt hl.le,
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁
  rw [Real.log_div hC.ne' hs.ne', Real.log_sqrt hl.le,
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  have h₃ := (pressure_rate b Δ z hA).2 L hL₀
  have h₄ := log_sector_order (free_self _ _ _ _) (exponent_self _ _ _ _ _ _ _ _)
    (boundary_local b 0 Δ gL gR φ periodic L hB) ha
  rw [show (L:ℝ) * (pressure b Δ z - z * ((M:ℝ)/L - 1/2)) =
      pressure b Δ z * L - z * ((M:ℝ)-L/2) by field_simp]
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, (abs_le.mp h₃).1, (abs_le.mp h₃).2,
    (abs_le.mp h₄).1, (abs_le.mp h₄).2, le_abs_self (uniformCost A), le_abs_self (uniformCost B),
    abs_nonneg (Real.log c), abs_nonneg (Real.log C), neg_abs_le (Real.log c), le_abs_self (Real.log C)]

#print axioms matched_fields
#print axioms sector_log
#print axioms Original.Uniform.selected
#print axioms Original.Uniform.zero_field
#print axioms Steps.pressure_zz
#print axioms Steps.local_limit
#print axioms Original.strict_pressure
#print axioms Gibbs.Bond.pressure_even
#print axioms Gibbs.Bond.physical_derivative
#print axioms Gibbs.Bond.pressure_xxz
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
