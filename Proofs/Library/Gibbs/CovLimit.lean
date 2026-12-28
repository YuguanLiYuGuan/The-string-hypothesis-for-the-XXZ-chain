import AnnalsGibbs.CovBound

/-! Approximation at fixed radius suffices. We use the connected
correlation of the approximants. Their individual means need not vanish.
First choose the radius, next the separation, and only then the volume. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d : ℕ} {K : Physical n} {H : Product.State} {r : Bool}

theorem norm_approx_le {X A : Physical n} {B t : ℝ}
    (ha : ‖A‖ ≤ B) (hx : ‖X - A‖ ≤ t) (ht : t ≤ 1) : ‖X‖ ≤ B + 1 := by
  calc
    ‖X‖ = ‖A + (X - A)‖ := by rw [add_sub_cancel]
    _ ≤ ‖A‖ + ‖X - A‖ := norm_add_le _ _
    _ ≤ B + 1 := add_le_add ha (hx.trans ht)

/-- Only the second exact observable needs to have zero expectation. -/
theorem pair_of_approx (hk : IsSelfAdjoint K) {X Y A D : Physical n} {B t : ℝ}
    (hy : (state K * Y).trace = 0) (hb : 0 ≤ B) (ht : t ≤ 1)
    (ha : ‖A‖ ≤ B) (hd : ‖D‖ ≤ B)
    (hx : ‖X - A‖ ≤ t) (he : ‖Y - D‖ ≤ t) :
    (state K * (Xᴴ * Y)).trace.re ≤ ‖connected K A D‖ + t * (3 * B + 1) := by
  have hmean : ‖(state K * D).trace‖ ≤ t := by
    have h := (norm_state_trace hk (Y - D)).trans he
    rw [Matrix.mul_sub, trace_sub, hy, zero_sub, norm_neg] at h
    exact h
  have hfirst : ‖(state K * Aᴴ).trace‖ ≤ B := by
    exact (norm_state_trace hk Aᴴ).trans ((Matrix.l2_opNorm_conjTranspose A).le.trans ha)
  have hprod := mul_le_mul hfirst hmean (norm_nonneg _) hb
  rw [← norm_mul] at hprod
  have herr := (norm_state_pair hk (X - A) Y).trans
    (mul_le_mul hx (norm_approx_le hd he ht) (norm_nonneg _) ((norm_nonneg _).trans hx))
  have herr' := (norm_state_pair hk A (Y - D)).trans
    (mul_le_mul ha he (norm_nonneg _) hb)
  have hid : (state K * (Xᴴ * Y)).trace =
      connected K A D + (state K * Aᴴ).trace * (state K * D).trace +
      (state K * ((X - A)ᴴ * Y)).trace + (state K * (Aᴴ * (Y - D))).trace := by
    simp only [connected, sub_add_cancel, conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, trace_sub]
    abel
  rw [hid]
  simp only [Complex.add_re]
  linarith only [Complex.re_le_norm (connected K A D),
    (Complex.re_le_norm _).trans hprod, (Complex.re_le_norm _).trans herr,
    (Complex.re_le_norm _).trans herr']

def FarCovariance (H : Product.State) (d : ℕ) (A : ∀ n, Site d n → Physical n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ n in atTop, ∀ i j : Site d n,
    i.val + D < j.val ∨ j.val + D < i.val → ‖connected (H n) (A n i) (A n j)‖ ≤ ε

theorem clustering_of_approx {A : ℕ → ∀ n, Site d n → Physical n} {B : ℝ}
    (hh : ∀ n, IsSelfAdjoint (H n)) (hb : 0 ≤ B)
    (hA : ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i, ‖A R n i‖ ≤ B)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i,
      ‖centred H r d n i - A R n i‖ ≤ ε)
    (hc : ∀ᶠ R in atTop, FarCovariance H d (A R)) : Clustering H r d := by
  intro ε hε
  let t := min 1 ((ε/2) / (3*B+1))
  have hp : 0 < 3*B+1 := by positivity
  have ht : 0 < t := lt_min one_pos (div_pos (half_pos hε) hp)
  have ht' : t ≤ 1 := min_le_left _ _
  have hsmall : t * (3*B+1) ≤ ε/2 := (le_div_iff₀ hp).mp (min_le_right _ _)
  obtain ⟨R, hR, hR', hR''⟩ := (hA.and ((ha t ht).and hc)).exists
  obtain ⟨D, hD⟩ := hR'' (ε/2) (half_pos hε)
  refine ⟨D, (B+1)*(B+1), by positivity, ?_⟩
  filter_upwards [hR, hR', hD] with n hn hn' hn''
  have hnorm (i : Site d n) := norm_approx_le (hn i) (hn' i) ht'
  constructor
  · intro i j
    simp only [covariance, root_eq H (hh n)]
    exact (Complex.re_le_norm _).trans ((norm_state_pair (hh n) _ _).trans
      (mul_le_mul (hnorm i) (hnorm j) (norm_nonneg _) (by positivity)))
  · intro i j hij
    simp only [covariance, root_eq H (hh n)]
    refine (pair_of_approx (hh n) (centred_mean (hh n) r d j) hb ht'
      (hn i) (hn j) (hn' i) (hn' j)).trans ?_
    exact (add_le_add (hn'' i j hij) hsmall).trans_eq (add_halves ε)

#print axioms norm_approx_le
#print axioms pair_of_approx
#print axioms clustering_of_approx
end XXZ.AnnalsGibbs.Gibbs
end
