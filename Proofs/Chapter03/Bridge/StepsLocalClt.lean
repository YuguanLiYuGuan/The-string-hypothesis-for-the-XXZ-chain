import Bridge.StepsLocalBounds
import Bridge.StepsLocalTaylor
import Bridge.StepsLocalGauss

/-!
(3.2), first relation: ω⁰_{b,z_L,L}(N = M) ~ (2πL p_zz(b,z_L))^{-1/2} for M/L → ν in (0,1) and p_z(b,z_L) = M/L - 1/2.

The derivatives of log Z_L^0 in z are the cumulants of N, and the third one is O(L) (`cen_three_le`).  Together with
|log Z_L^0 - Lp| ≤ C this gives p_zz = lim Var(N)/L and the continuity of p_zz, and p_zz > 0 because all weights ω⁰(N = k) are
O(L^{-1/2}).  It also gives the convergence of the moment generating function of (N-M)/√L to e^{p_zz t²/2} (`mgf_limit`).  With
the bounds on the law of N (`law_bounds`) the local limit theorem `local_gauss` applies.  The proof uses no estimate at complex
fields and no spectral gap.

* `pressure_zz`: p is twice continuously differentiable in z, and p_zz(b,z) = lim Var(N)/L > 0.
* `local_clt`: (3.2), first relation.
-/

set_option autoImplicit false

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered

/-- The bounds that are used below, for fields near z₀. -/
theorem free_bounds (b Δ z₀ : ℝ) : ∃ C, 0 ≤ C ∧ (∀ (n : ℕ) (w : ℝ), |w - z₀| ≤ 1 → |cen b Δ n 3 w| ≤ C * n) ∧
    ∀ n : ℕ, 0 < n → ∀ w : ℝ, |w - z₀| ≤ 1 → |freeLog b w Δ n - pressure b Δ w * n| ≤ C := by
  have hJ0 : 0 ≤ |z₀| + 1 + pairBound b Δ := add_nonneg (by positivity) (pairBound_nonneg b Δ)
  obtain ⟨C, hC, H⟩ := cen_three_le hJ0
  have hs : ∀ w : ℝ, |w - z₀| ≤ 1 → size b w Δ ≤ |z₀| + 1 + pairBound b Δ := fun w hw => by
    have h := abs_add_le (w - z₀) z₀
    rw [sub_add_cancel] at h
    unfold Bond.size
    linarith
  refine ⟨max C (uniformCost (16*(|z₀| + 1 + pairBound b Δ))), hC.le.trans (le_max_left _ _), fun n w hw => ?_,
    fun n hn w hw => ?_⟩
  · exact (H b w Δ (hs w hw) n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  · exact ((pressure_rate b Δ w (mul_le_mul_of_nonneg_left (hs w hw) (by norm_num))).2 n hn).trans (le_max_right _ _)

/-- **p is twice continuously differentiable in z, and p_zz(b,z) = lim Var(N)/L > 0** (free ends). -/
theorem pressure_zz (b Δ z : ℝ) : HasDerivAt (deriv (pressure b Δ)) (deriv (deriv (pressure b Δ)) z) z ∧
    Tendsto (fun L : ℕ => cen b Δ L 2 z / L) atTop (𝓝 (deriv (deriv (pressure b Δ)) z)) ∧
    ContinuousAt (deriv (deriv (pressure b Δ))) z ∧ 0 < deriv (deriv (pressure b Δ)) z := by
  obtain ⟨C, hC, h3, hF⟩ := free_bounds b Δ z
  have h1 : ∀ (n : ℕ) (w : ℝ), HasDerivAt (fun w => freeLog b w Δ n) (avg b Δ n w - n/2) w := fun n w => log_deriv b Δ n w
  have h2 : ∀ (n : ℕ) (w : ℝ), HasDerivAt (fun w => avg b Δ n w - n/2) (cen b Δ n 2 w) w := fun n w =>
    (avg_deriv b Δ n w).sub_const _
  have hd := second_deriv (F := fun n w => freeLog b w Δ n) h1 h2 (fun n w => cen_deriv b Δ n w) hC h3 hF (pressure_diff b Δ)
    (w := z) (by simp)
  refine ⟨hd.2, hd.1, second_cont (F := fun n w => freeLog b w Δ n) h1 h2 (fun n w => cen_deriv b Δ n w) hC h3 hF
    (pressure_diff b Δ), ?_⟩
  obtain ⟨_, c, L₀, _, hc, H⟩ := law_bounds (J := size b z Δ) (add_nonneg (abs_nonneg z) (pairBound_nonneg b Δ))
  refine hc.trans_le (ge_of_tendsto hd.1 ?_)
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1] with L h4 h5
  have hL : (0:ℝ) < L := Nat.cast_pos.2 h5
  rw [le_div_iff₀ hL]
  have h6 := (H b z Δ le_rfl L h5).2.2 h4
  rw [← avg_eq] at h6
  exact h6

/-- The moment generating function of (N-M_L)/√L at the field z_L with p_z(b,z_L) = M_L/L - 1/2 converges to e^{p_zz t²/2}. -/
theorem mgf_limit (b Δ : ℝ) {M : ℕ → ℕ} {s : ℕ → ℝ} {z₀ : ℝ} (hs : Tendsto s atTop (𝓝 z₀))
    (h : ∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) (s L)) (t : ℝ) :
    Tendsto (fun L : ℕ => ∑ k ∈ range (L+1), mass k (freeExponent b (s L) Δ L) * Real.exp (t * (((k:ℝ) - M L)/Real.sqrt L)))
      atTop (𝓝 (Real.exp (deriv (deriv (pressure b Δ)) z₀ * t^2 / 2))) := by
  obtain ⟨C, hC, h3, hF⟩ := free_bounds b Δ z₀
  have h1 : ∀ (n : ℕ) (w : ℝ), HasDerivAt (fun w => freeLog b w Δ n) (avg b Δ n w - n/2) w := fun n w => log_deriv b Δ n w
  have h2 : ∀ (n : ℕ) (w : ℝ), HasDerivAt (fun w => avg b Δ n w - n/2) (cen b Δ n 2 w) w := fun n w =>
    (avg_deriv b Δ n w).sub_const _
  have he := exponent_limit (F := fun n w => freeLog b w Δ n) h1 h2 (fun n w => cen_deriv b Δ n w) hC h3 hF (pressure_diff b Δ)
    hs t
  refine ((Real.continuous_exp.tendsto _).comp he).congr' ?_
  filter_upwards [h, eventually_gt_atTop 0] with L h4 hL
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 hL
  have hq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have hqq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL'.le
  have h5 := exp_log b Δ L (s L) (s L + t / Real.sqrt L)
  rw [add_sub_cancel_left] at h5
  have h6 : t * Real.sqrt L * deriv (pressure b Δ) (s L) = t / Real.sqrt L * ((M L:ℝ) - L/2) := by
    rw [h4.deriv]
    generalize Real.sqrt (L:ℝ) = r at hq hqq
    rw [← hqq]
    field_simp
  change Real.exp (freeLog b (s L + t / Real.sqrt L) Δ L - freeLog b (s L) Δ L - t * Real.sqrt L * deriv (pressure b Δ) (s L)) = _
  rw [h6, sub_eq_add_neg, Real.exp_add, h5, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **(3.2), first relation.**  Let M_L/L → ν in (0,1), let z be the field with p_z(b,z) = ν - 1/2, and let z_L be the field
with p_z(b,z_L) = M_L/L - 1/2, which exists and is unique for large L (`field_exists`).  Then z_L → z, and for the free chain
√L ω⁰_{b,z_L,L}(N = M_L) → (2πp_zz(b,z))^{-1/2} and ω⁰_{b,z_L,L}(N = M_L)·(2πL p_zz(b,z_L))^{1/2} → 1. -/
theorem local_clt (b Δ : ℝ) {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hM : Tendsto (fun L => (M L:ℝ)/L) atTop (𝓝 ν)) : ∃ z : ℝ, HasDerivAt (pressure b Δ) (ν - 1/2) z ∧
      ∀ s : ℕ → ℝ, (∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) (s L)) → Tendsto s atTop (𝓝 z) ∧
        Tendsto (fun L : ℕ => Real.sqrt L * mass (M L) (freeExponent b (s L) Δ L)) atTop
          (𝓝 (Real.sqrt (2*Real.pi*deriv (deriv (pressure b Δ)) z))⁻¹) ∧
        Tendsto (fun L : ℕ => mass (M L) (freeExponent b (s L) Δ L) *
          Real.sqrt (2*Real.pi*L*deriv (deriv (pressure b Δ)) (s L))) atTop (𝓝 1) := by
  obtain ⟨z, hz, -, Hz⟩ := field_exists b Δ hν hν1 hM
  refine ⟨z, hz, fun s hs => ?_⟩
  have hsz := Hz s hs
  obtain ⟨-, -, hcont, hpos⟩ := pressure_zz b Δ z
  -- all fields are bounded
  obtain ⟨R, hR⟩ : ∃ R, ∀ L, |s L| ≤ R := by
    obtain ⟨R, hR⟩ := hsz.abs.bddAbove_range
    exact ⟨R, fun L => hR ⟨L, rfl⟩⟩
  have hJ0 : 0 ≤ R + pairBound b Δ := add_nonneg ((abs_nonneg _).trans (hR 0)) (pairBound_nonneg b Δ)
  obtain ⟨C, _, _, hC, _, H⟩ := law_bounds hJ0
  have hsize : ∀ L, size b (s L) Δ ≤ R + pairBound b Δ := fun L => add_le_add_left (hR L) _
  have key := local_gauss (q := fun L k => mass k (freeExponent b (s L) Δ L)) hpos hC
    (fun L k => mass_nonneg (free_self b (s L) Δ L) k) (fun L => mass_total (free_self b (s L) Δ L))
    (fun L hL k => (H b (s L) Δ (hsize L) L hL).1 k) (fun L hL => (H b (s L) Δ (hsize L) L hL).2.1) hν hν1 hM
    (fun t => mgf_limit b Δ hsz hs t)
  refine ⟨hsz, key, ?_⟩
  have h1 : Tendsto (fun L => Real.sqrt (2*Real.pi*deriv (deriv (pressure b Δ)) (s L))) atTop
      (𝓝 (Real.sqrt (2*Real.pi*deriv (deriv (pressure b Δ)) z))) :=
    ((hcont.tendsto.comp hsz).const_mul (2*Real.pi)).sqrt
  have h2 := key.mul h1
  rw [inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'] at h2
  refine h2.congr fun L => ?_
  rw [show 2*Real.pi*L*deriv (deriv (pressure b Δ)) (s L) = L*(2*Real.pi*deriv (deriv (pressure b Δ)) (s L)) by ring,
    Real.sqrt_mul (Nat.cast_nonneg L)]
  ring

#print axioms pressure_zz
#print axioms local_clt
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
