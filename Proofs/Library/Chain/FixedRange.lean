import AnnalsGibbs.TailCluster
import StringsIX.VarIXTrace
import StringsIX.OppIXVarDecay

/-! thermal/03_gibbs.tex:158–159. At fixed truncation radius, sum the
connected correlations of the local approximants. The number of translates
is L-d+1. Each row of the covariance matrix has bounded absolute sum,
including translates whose enlarged supports overlap. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Finset Filter Gibbs Gibbs.Bond Gibbs.Centered Product
open XXZ.StringsIX.Resonance.Model (geometric_row)
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
variable {n N d D : ℕ} {B C γ : ℝ}

def spatialAverage (A : Fin N → Physical n) : Physical n :=
  (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, A i

theorem covariance_average (K : Physical n) (A : Fin N → Physical n) :
    (connected K (spatialAverage A) (spatialAverage A)).re =
      (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (connected K (A i) (A j)).re := by
  have h (t : ℝ) (X : Physical n) :
      connected K ((t : ℂ) • X) ((t : ℂ) • X) =
        ((t ^ 2 : ℝ) : ℂ) * connected K X X := by
    simp only [connected, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, Complex.ofReal_pow]
    ring
  rw [spatialAverage, h, Complex.re_ofReal_mul, connected_sum]
  simp only [Complex.re_sum]

/-- The shift D accounts for the extra sites in the two supports.
For a separation at most D use the operator norm bound. -/
private theorem covariance_distance {k : ℕ} {x : ℝ} (hb : 0 ≤ B) (hg : 0 < γ)
    (hnear : x ≤ 2 * B * B)
    (hfar : ∀ m : ℕ, D + m < k → x ≤ C * B * B * Real.exp (-γ*m)) :
    x ≤ max 2 C * B * B * Real.exp (γ * (D+1 : ℕ)) * Real.exp (-γ*k) := by
  let m := k - (D+1)
  have h : x ≤ max 2 C * B * B * Real.exp (-γ*m) := by
    by_cases hk : k ≤ D+1
    · rw [show m = 0 from Nat.sub_eq_zero_of_le hk, Nat.cast_zero, mul_zero,
        Real.exp_zero, mul_one]
      exact hnear.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hb) hb)
    exact (hfar m (by unfold m; omega)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hb) hb) (Real.exp_pos _).le)
  rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  have hmax : 0 ≤ max 2 C := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hk : (k:ℝ) ≤ (D+1 : ℕ) + (m:ℝ) := by
    exact_mod_cast (show k ≤ D+1+m by unfold m; omega)
  linarith only [mul_le_mul_of_nonneg_left hk hg.le]

theorem average_variance_bound {K : Physical n} (hK : IsSelfAdjoint K)
    (A : Fin N → Physical n) (hN : 0 < N) (hb : 0 ≤ B) (hc : 0 ≤ C) (hg : 0 < γ)
    (ha : ∀ i, ‖A i‖ ≤ B)
    (hcov : ∀ (m : ℕ) (i j : Fin N), i.val + (D+m) < j.val ∨ j.val + (D+m) < i.val →
      ‖connected K (A i) (A j)‖ ≤ C * ‖A i‖ * ‖A j‖ * Real.exp (-γ*m)) :
    (connected K (spatialAverage A) (spatialAverage A)).re ≤
      max 2 C * B * B * Real.exp (γ * (D+1 : ℕ)) * (2 * seriesCost 1 γ) / N := by
  let P := max 2 C * B * B * Real.exp (γ * (D+1 : ℕ))
  have hP : 0 ≤ P := by unfold P; positivity
  have hrow (i : Fin N) :
      (∑ j, (connected K (A i) (A j)).re) ≤ P * (2 * seriesCost 1 γ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_row hg i) hP)
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
    refine covariance_distance hb hg ((norm_connected_le hK _ _).trans ?_) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i) (by norm_num)) (ha j)
        (norm_nonneg _) (by positivity)
    intro m hm
    exact (hcov m i j (by omega)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (ha i) hc) (ha j)
        (norm_nonneg _) (by positivity)) (Real.exp_pos _).le)
  rw [covariance_average]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => hrow i)
    (sq_nonneg _)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : 0 < (N:ℝ) := by positivity
  unfold P
  field_simp

/-- The variance is taken about the finite-volume mean of the
approximants. The constant may depend on d and R, which are held fixed
as n tends to infinity. Both orientations of the interval are allowed. -/
theorem fixed_range_variance {b z Δ : ℝ} (h : IntervalDecay (freeExponent b z Δ))
    (r : Bool) (hd : 0 < d) (R : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      let H := freeExponent b z Δ
      let A := spatialAverage (short b z Δ r d R n)
      weighted (root H n) (A - mean (H n) A • 1) ≤ M / n := by
  obtain ⟨D,C,γ,hc,hg,hcov⟩ := interval_implies_local h r d hd R
  let S := localSize (controlSize b z Δ d)
  let B := 1 + 2^d * (S * S)
  have hb : 0 ≤ B := by
    unfold B
    have := mul_self_nonneg S
    positivity
  let P := max 2 C * B * B * Real.exp (γ * (D+1 : ℕ)) * (2 * seriesCost 1 γ)
  have hP : 0 ≤ P := by
    have hs := zero_le_one.trans (seriesCost_ge zero_le_one hg)
    unfold P
    positivity
  refine ⟨2 * P + 1, by positivity, ?_⟩
  filter_upwards [hcov, eventually_ge_atTop (2*d)] with n hn hnd
  have hn' : d ≤ n := by omega
  have hN : 0 < n-d+1 := by omega
  have ht := short_estimates b z Δ r d R n hn'
  dsimp only
  rw [weighted_shift (free_self b z Δ n), sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  refine (average_variance_bound (D:=D) (free_self b z Δ n) _ hN hb hc hg
    (fun i => (ht i).1) (fun m i j => hn m i j _ _ (ht i).2.2 (ht j).2.2)).trans ?_
  change P / (n-d+1 : ℕ) ≤ (2 * P + 1) / (n:ℝ)
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN' : 0 < ((n-d+1 : ℕ):ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ hN' hn0]
  have hlen : (n:ℝ) ≤ 2 * ((n-d+1 : ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n-d+1) by omega)
  linarith only [mul_le_mul_of_nonneg_left hlen hP, hN']

theorem fixed_range_variance_limit {b z Δ : ℝ} (h : IntervalDecay (freeExponent b z Δ))
    (r : Bool) (hd : 0 < d) (R : ℕ) :
    Tendsto (fun n : ℕ =>
      let H := freeExponent b z Δ
      let A := spatialAverage (short b z Δ r d R n)
      weighted (root H n) (A - mean (H n) A • 1)) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := fixed_range_variance h r hd R
  have ht : Tendsto (fun n : ℕ => M / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => weighted_nonneg _ _) hm

#print axioms covariance_average
#print axioms average_variance_bound
#print axioms fixed_range_variance
#print axioms fixed_range_variance_limit
end XXZ.AnnalsGibbs.Original
