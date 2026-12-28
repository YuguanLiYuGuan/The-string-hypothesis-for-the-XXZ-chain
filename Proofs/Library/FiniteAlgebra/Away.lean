import XXZ.ArithmeticXXZ
import XXZ.PhaseThreeWindowRank
import XXZ.PhaseThreeWindowSpectrum

/-! Step 61 fixed, §5. At x = Δ = 1/2 the arithmetic potential uses
X = 1. The logarithm of the leading coefficient contributes exactly the
rate from the arithmetic modules, which tends to zero by the bounds on
the leading coefficient and the lower degree estimate of step 37. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Arithmetic
open Step22 Step33 Step37

theorem potential_half_eq {P : ℤ[X]} (hp : P ≠ 0) (hr : NoRealRoots P) :
    potential P (1 / 2) =
      Real.log ‖(polyC P).eval 1‖ / P.natDegree - rate P := by
  have he : 2 * (((1/2 : ℝ)) : ℂ) = 1 := by norm_num
  have hn := eval_twice_ne_zero hp hr (1/2)
  have ha := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  rw [potential, rate, norm_div, Real.log_div (norm_ne_zero_iff.mpr hn)
    (norm_ne_zero_iff.mpr ha), he, sub_div]

theorem log_norm_eval_one (P : ℤ[X]) :
    Real.log ‖(polyC P).eval 1‖ = Real.log ((P.eval 1 : ℤ) : ℝ) := by
  have e : (polyC P).eval ((1 : ℤ) : ℂ) = ((P.eval 1 : ℤ) : ℂ) := by
    rw [polyC, eval_map, eval₂_at_intCast]
    rfl
  rw [Int.cast_one] at e
  rw [e, Complex.norm_intCast, Real.log_abs]

private theorem halfLengths_tendsto : Tendsto (fun k : ℕ => k + 2) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_add_right k 2) tendsto_id

theorem JointBounds.rate_tendsto (d : JointBounds) :
    Tendsto (fun k : ℕ => rate (xxzPoly (k+2))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := d.leading
  have ht := rate_of_leading_bound (fun k => k + 2) (fun k => by omega)
    halfLengths_tendsto (fun k => coeffCommute_all _) ⟨C, halfLengths_tendsto.eventually hC⟩
  have hlim := ht.const_mul 32
  rw [mul_zero] at hlim
  have hc (n : ℕ) : 1 ≤ ((xxzPoly n).leadingCoeff : ℝ) := by
    obtain ⟨_, _, _, hlead, _, _⟩ := paperPoly_spec n (coeffCommute_all n)
    exact_mod_cast (show (1:ℤ) ≤ (paperPoly n (coeffCommute_all n)).leadingCoeff by omega)
  have he (n : ℕ) : ‖(polyC (xxzPoly n)).leadingCoeff‖ = ((xxzPoly n).leadingCoeff : ℝ) := by
    rw [polyC, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast, abs_of_nonneg
        (zero_le_one.trans (hc n))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    change 0 ≤ rate (xxzPoly (k+2))
    rw [rate, he]
    exact div_nonneg (Real.log_nonneg (hc _)) (Nat.cast_nonneg _)
  · intro k
    have hn : 2 ≤ k+2 := by omega
    have hD : 0 < dimR (k+2) := states_pos _
    have hpos : 0 < dimR (k+2) * lengthR (k+2) ^ 2 / 32 := by
      unfold lengthR
      positivity
    change rate (xxzPoly (k+2)) ≤ 32 * (Real.log ((xxzPoly (k+2)).leadingCoeff : ℝ) /
      (dimR (k+2) * lengthR (k+2) ^ 2))
    rw [rate, he, xxzPoly_degree]
    refine (div_le_div_of_nonneg_left (Real.log_nonneg (hc _)) hpos
      (degree_lower_real _ hn (coeffCommute_all _) (d.full _ hn))).trans ?_
    rw [div_div_eq_mul_div, mul_comm _ (32 : ℝ), mul_div_assoc]

/-- The factor 4 is the conversion from n² in the determinant estimate
to L² in the upper degree bound. -/
theorem JointBounds.liminf_potential_half (d : JointBounds) {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hlower : ∀ᶠ n in atTop,
      δ * dimR n * n ^ 2 ≤ Real.log ‖(polyC (xxzPoly n)).eval 1‖) :
    ((δ / (4*C) : ℝ) : EReal) ≤ liminf
      (fun k : ℕ => (potential (xxzPoly (k+2)) (1/2) : EReal)) atTop := by
  have ht : Tendsto (fun k : ℕ => δ / (4*C) - rate (xxzPoly (k+2))) atTop
      (𝓝 (δ / (4*C))) := by
    simpa using (tendsto_const_nhds (x := δ / (4*C))).sub d.rate_tendsto
  rw [← (EReal.tendsto_coe.mpr ht).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [halfLengths_tendsto.eventually hupper,
    halfLengths_tendsto.eventually hlower] with k hu hl
  let n := k+2
  have hn : 2 ≤ n := by unfold n; omega
  have hp : 0 < (xxzPoly n).natDegree :=
    paperPoly_pos hn (coeffCommute_all _) (d.full n hn)
  have hne : xxzPoly n ≠ 0 := fun h => by simp [h] at hp
  apply EReal.coe_le_coe_iff.mpr
  change δ / (4*C) - rate (xxzPoly n) ≤ potential (xxzPoly n) (1/2)
  rw [potential_half_eq hne (xxzPoly_noReal _)]
  refine sub_le_sub ?_ le_rfl
  apply (le_div_iff₀ (show 0 < ((xxzPoly n).natDegree : ℝ) by exact_mod_cast hp)).mpr
  rw [xxzPoly_degree]
  calc
    _ ≤ δ / (4*C) * (C * dimR n * lengthR n ^ 2) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = δ * dimR n * n ^ 2 := by unfold lengthR; field_simp; ring
    _ ≤ _ := hl

theorem JointBounds.away_of_log_eval_one (d : JointBounds) (hs : d.exterior) {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hlower : ∀ᶠ n in atTop,
      δ * dimR n * n ^ 2 ≤ Real.log ‖(polyC (xxzPoly n)).eval 1‖) :
    d.away := by
  apply d.away_of_potential hs (x := 1/2) (by norm_num)
  refine lt_of_lt_of_le ?_ (d.liminf_potential_half hC hδ hupper hlower)
  exact_mod_cast (show 0 < δ / (4*C) by positivity)

open Step61.Fixed

variable {C : ℝ}

/-- Any positive fixed lower bound in the exponent suffices. Here take
ε = γ in the determinant estimate, retaining γ of the available 2γ. -/
theorem JointBounds.away_of_wedge (d : JointBounds) (hs : d.exterior)
    (hC : 0 < C)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hw : WedgeBounds (fun n => ‖(polyC (xxzPoly n)).eval 1‖)) :
    d.away := by
  apply d.away_of_log_eval_one hs hC γ_pos hupper
  simpa only [show 2 * γ - γ = γ by ring] using hw.eventually_log γ_pos

/-- Direct formulation with evaluation in ℤ before passing to the real logarithm. -/
theorem JointBounds.away_of_integer_wedge (d : JointBounds) (hs : d.exterior)
    (hC : 0 < C)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hw : WedgeBounds (fun n => (((xxzPoly n).eval 1 : ℤ) : ℝ))) :
    d.away := by
  apply d.away_of_log_eval_one hs hC γ_pos hupper
  simpa only [log_norm_eval_one, show 2 * γ - γ = γ by ring] using hw.eventually_log γ_pos

/-- In each group it suffices to retain the fraction supplied by the
integer projection construction. The independent images are the field
`WedgeData.independent`. The integer minors and normalization enter through
the same data, with the displayed upper bound on the normalization. -/
theorem JointBounds.away_of_window (d : JointBounds) (hs : d.exterior)
    (hC : 0 < C)
    (hupper : ∀ᶠ n in atTop, (M n : ℝ) ≤ C * dimR n * lengthR n ^ 2)
    (hw : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∃ (k : ℕ → ℕ) (a : WedgeData n (∑ b ∈ centralWindow n, Step61.Fixed.multiplicity n b * k b)
        ‖(polyC (xxzPoly n)).eval 1‖),
        (∀ b ∈ centralWindow n, (1 - relativeLoss n) * b.centralBinom ≤ (k b : ℝ)) ∧
        Real.log a.c ≤ δ * dimR n * n ^ 2) :
    d.away := by
  apply d.away_of_wedge hs hC hupper
  apply WedgeBounds.of_rank
  intro δ hδ
  filter_upwards [hw δ hδ, eventually_central_rank hδ] with n hn hrank
  obtain ⟨k, a, hk, hc⟩ := hn
  refine ⟨_, a, ?_, hc⟩
  simpa only [Nat.cast_sum, Nat.cast_mul] using hrank k hk

end XXZ.Arithmetic
