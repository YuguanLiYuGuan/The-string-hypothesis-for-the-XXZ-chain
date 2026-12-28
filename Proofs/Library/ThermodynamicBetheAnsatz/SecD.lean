import AnnalsGibbs.ClaudeTBASecC

/-!
The limit of the free energy in a fixed sector, the third identity of (1.7): L⁻¹ log Tr_{N=M} e^{-b𝐇} → p(b,z) - z(ν - 1/2)
for M/L → ν, 0 < ν < 1, if L⁻¹ log Z_L(b,z') → p(b,z') for all z' and ∂_z p(b,z) = ν - 1/2.

The upper bound is Z_L ≥ e^{z(M-L/2)} Tr_{N=M} e^{-b𝐇}.  For the lower bound the particle number concentrates at ν, and
log Tr_{N=m} e^{-b𝐇} is Lipschitz in m with a constant that does not depend on L (ClaudeTBASecC).  No local limit theorem for N
is used.  Consequently the sector has the probability e^{-o(L)} in the full ensemble, and every event that is exponentially
unlikely in the full ensemble is exponentially unlikely in the sector.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

section Fixed
variable {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

theorem meas_conf (S : Set (Conf n)) : MeasurableSet S := (Set.toFinite S).measurableSet

/-- The Gibbs probability of a set of eigenvectors. -/
theorem law_real (b z : ℝ) (S : Set (Conf n)) [DecidablePred (· ∈ S)] :
    (B.law b z).real S = (∑ i ∈ Finset.univ.filter (· ∈ S), B.wt b z i) / ∑ k, B.wt b z k := by
  rw [← integral_indicator_one (meas_conf S), B.law_integral, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · rw [ite_eq_left h, Set.indicator_of_mem h]; exact mul_one _
  · rw [ite_eq_right h, Set.indicator_of_notMem h, mul_zero]

theorem wt_sec (b z : ℝ) (m : ℕ) : ∑ i ∈ sec B m, B.wt b z i = Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * secZ B b m := by
  unfold secZ wsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold EigBasis.wt
  rw [(mem_sec B).1 hi, ← Real.exp_add, add_comm]

/-- The upper bound: Z_L ≥ e^{z(m-L/2)} Tr_{N=m} e^{-bA}. -/
theorem sec_le (b z : ℝ) (m : ℕ) : Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * secZ B b m ≤ ∑ i, B.wt b z i := by
  rw [← wt_sec]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (B.wt_pos b z i).le

/-- The lower bound: if the particle number lies within εn of νn with probability 1/2, and m₀ does as well, then
log Z ≤ log(2(n+1)) + n(z(ν-1/2) + |z|ε + 2κε) + log Tr_{N=m₀} e^{-bA}. -/
theorem sec_lower {C η : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hD : RC (C * n) (com sm A)) (hD' : RC (C * n) (com sp A)) (b z : ℝ)
    {ν ε : ℝ} (h1 : η ≤ ν - ε) (h2 : ν + ε ≤ 1 - η) (hn : 0 < n) {m₀ : ℕ} (h3 : |(m₀:ℝ) / n - ν| < ε)
    (hκ : 0 ≤ |b| * C / η - Real.log η) (hW : 1/2 ≤ (B.law b z).real {i | |(B.M i : ℝ) / n - ν| < ε}) :
    Real.log (∑ i, B.wt b z i) ≤ Real.log (2 * ((n:ℝ) + 1)) +
      n * (z * (ν - 1/2) + |z| * ε + (|b| * C / η - Real.log η) * (2 * ε)) + Real.log (secZ B b m₀) := by
  classical
  set κ := |b| * C / η - Real.log η with hκ'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have win : ∀ {m : ℕ}, |(m:ℝ) / n - ν| < ε → η * n ≤ m ∧ (m:ℝ) ≤ (1 - η) * n := fun {m} h => by
    rw [abs_lt] at h
    constructor
    · rw [← le_div_iff₀ hn']; linarith [h.1]
    · rw [← div_le_iff₀ hn']; linarith [h.2]
  have hm₀ : m₀ ≤ n := by
    have h4 := (win h3).2
    have h5 : (m₀:ℝ) ≤ n := h4.trans (by nlinarith)
    exact_mod_cast h5
  have p0 := sec_pos B hD hD' b hm₀
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (n * (z * (ν - 1/2) + |z| * ε + κ * (2 * ε))) * secZ B b m₀ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact mul_pos (Real.exp_pos _) p0
  obtain ⟨W, hWdef⟩ : ∃ W : Finset (Conf n), W = Finset.univ.filter (· ∈ {i | |(B.M i : ℝ) / n - ν| < ε}) := ⟨_, rfl⟩
  have memW : ∀ i, i ∈ W ↔ |(B.M i : ℝ) / n - ν| < ε := fun i => by rw [hWdef, Finset.mem_filter]; simp
  have a1 : ∑ i ∈ W, B.wt b z i ≤ ((n:ℝ) + 1) * K := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := Finset.range (n+1)) (g := B.M) fun i _ =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (M_le B i))]
    have a2 : ∀ y ∈ Finset.range (n+1), ∑ i ∈ W with B.M i = y, B.wt b z i ≤ K := fun y _ => by
      rcases (W.filter fun i => B.M i = y).eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, Finset.sum_empty]; exact hK0.le
      rw [Finset.mem_filter, memW] at hi
      obtain ⟨hi1, rfl⟩ := hi
      have a3 : ∑ k ∈ W with B.M k = B.M i, B.wt b z k ≤ ∑ k ∈ sec B (B.M i), B.wt b z k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_sec B).2 (Finset.mem_filter.1 hk).2) fun k _ _ => (B.wt_pos b z k).le
      refine a3.trans ?_
      rw [wt_sec, hK]
      have py := sec_pos B hD hD' b (M_le B i)
      have a4 := sec_lip B hη hC hD hD' b (win hi1).1 (win hi1).2 (win h3).1 (win h3).2
      have a5 : |(B.M i : ℝ) - m₀| ≤ n * (2 * ε) := by
        have e : (B.M i : ℝ) - m₀ = n * (((B.M i : ℝ) / n - ν) - ((m₀:ℝ) / n - ν)) := by field_simp; ring
        rw [e, abs_mul, abs_of_pos hn']
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hn'.le
      have a6 : z * ((B.M i : ℝ) - n/2) ≤ n * (z * (ν - 1/2) + |z| * ε) := by
        have e : z * ((B.M i : ℝ) - n/2) = n * (z * (ν - 1/2) + z * ((B.M i : ℝ) / n - ν)) := by field_simp; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ((le_abs_self _).trans ?_)) hn'.le
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hi1.le (abs_nonneg _)
      have a7 : Real.log (secZ B b (B.M i)) ≤ n * (κ * (2 * ε)) + Real.log (secZ B b m₀) := by
        have := (le_abs_self _).trans (a4.trans (mul_le_mul_of_nonneg_left a5 hκ))
        linarith
      calc Real.exp (z * ((B.M i : ℝ) - n/2)) * secZ B b (B.M i)
          = Real.exp (z * ((B.M i : ℝ) - n/2) + Real.log (secZ B b (B.M i))) := by rw [Real.exp_add, Real.exp_log py]
        _ ≤ Real.exp (n * (z * (ν - 1/2) + |z| * ε + κ * (2 * ε)) + Real.log (secZ B b m₀)) := Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log p0]
    refine (Finset.sum_le_card_nsmul _ _ _ a2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hZ := B.sum_pos b z
  rw [law_real, ← hWdef, le_div_iff₀ hZ] at hW
  have a8 : ∑ i, B.wt b z i ≤ 2 * ((n:ℝ) + 1) * K := by linarith
  have a9 := Real.log_le_log hZ a8
  rw [Real.log_mul (by positivity) hK0.ne', hK, Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at a9
  linarith

end Fixed

section Limit
variable {J h hL hR Δ φ : ℝ} {per : Bool}

theorem log_len : Tendsto (fun n : ℕ => Real.log (2 * (((n+2 : ℕ) : ℝ) + 1)) / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h2 : Tendsto (fun x : ℝ => Real.log (2 * (x + 1)) / x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => (Real.log 4 + Real.log x) / x) atTop (𝓝 0) := by
      have a := (tendsto_const_nhds (x := Real.log 4)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
      have b := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have c := a.add b
      rw [add_zero] at c
      refine c.congr fun x => ?_
      change _ / x + _ / x = _
      rw [← add_div]
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
  exact h2.comp h1

/-- **The third identity of (1.7).**  Fix the couplings, the boundary terms and b.  If L⁻¹ log Z_L(b,z') → p(z') for all z',
p has the derivative ν - 1/2 at z with 0 < ν < 1, and M/L → ν, then L⁻¹ log Tr_{N=M} e^{-b𝐇} → p(z) - z(ν - 1/2). -/
theorem sector_limit {p : ℝ → ℝ} {b z ν : ℝ} (hP : ∀ z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p z)))
    (hz : HasDerivAt p (ν - 1/2) z) (h0 : 0 < ν) (h1 : ν < 1) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    Tendsto (fun n => Real.log (secTr (bH J h hL hR Δ φ per n) b (M n)) / (n+2 : ℕ)) atTop (𝓝 (p z - z * (ν - 1/2))) := by
  have hB : ∀ n, Nonempty (EigBasis (bH J h hL hR Δ φ per n)) := fun n =>
    exists_eigBasis (bH_herm J h hL hR Δ φ per n) (bH_cons J h hL hR Δ φ per n)
  let B : ∀ n, EigBasis (bH J h hL hR Δ φ per n) := fun n => (hB n).some
  simp only [secTr_eq (B _)]
  obtain ⟨η, hη⟩ : ∃ η, η = min ν (1 - ν) / 4 := ⟨_, rfl⟩
  have hm1 : min ν (1 - ν) ≤ ν := min_le_left _ _
  have hm2 : min ν (1 - ν) ≤ 1 - ν := min_le_right _ _
  have hm3 : 0 < min ν (1 - ν) := lt_min h0 (by linarith)
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < 1 := by rw [hη]; linarith
  have hC := cE_nonneg J hL hR Δ
  have hD : ∀ n, RC (cE J hL hR Δ * (n+2 : ℕ)) (com sm (bH J h hL hR Δ φ per n)) := fun n => com_bH J h hL hR Δ φ per n _ rc_sm
  have hD' : ∀ n, RC (cE J hL hR Δ * (n+2 : ℕ)) (com sp (bH J h hL hR Δ φ per n)) := fun n => com_bH J h hL hR Δ φ per n _ rc_sp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |b| * cE J hL hR Δ / η - Real.log η := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    have a1 : 0 ≤ |b| * cE J hL hR Δ / η := by positivity
    have a2 := Real.log_nonpos hη0.le hη1.le
    rw [hκ]; linarith
  have hL0 : ∀ n : ℕ, (0:ℝ) < ((n+2 : ℕ) : ℝ) := fun n => by positivity
  have hle : ∀ᶠ n in atTop, M n ≤ n+2 := by
    filter_upwards [hM.eventually (gt_mem_nhds h1)] with n hn
    rw [div_lt_one (hL0 n)] at hn
    exact_mod_cast hn.le
  -- concentration of the particle number
  have hcon : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1/2 ≤ ((B n).law b z).real {i | |((B n).M i : ℝ) / (n+2 : ℕ) - ν| < ε} := fun ε hε => by
    have a1 : ∀ δ, Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)) ∂((B n).law b z)) /
        ((n+2 : ℕ):ℝ)) atTop (𝓝 (p (z+δ) - p z)) := fun δ => by
      refine ((hP (z+δ)).sub (hP z)).congr fun n => ?_
      unfold freeE
      rw [(B n).mgf_M, Zp_eq (B n), Zp_eq (B n), Real.log_div ((B n).sum_pos _ _).ne' ((B n).sum_pos _ _).ne', sub_div]
    have d1 : HasDerivAt (fun δ => p (z+δ) - p z) (ν - 1/2) 0 := by
      have a3 : HasDerivAt p (ν - 1/2) (z+0) := by rwa [add_zero]
      have a4 : HasDerivAt (fun δ => p (z+δ)) ((ν - 1/2) * 1) 0 := HasDerivAt.comp (0:ℝ) a3 ((hasDerivAt_id (0:ℝ)).const_add z)
      rw [mul_one] at a4
      exact a4.sub_const _
    obtain ⟨c, c0, hc⟩ := concentration (fun n => (B n).law b z) (Eventually.of_forall hL0)
      (fun n i => ((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2) (fun n δ => Integrable.of_finite) a1 d1 hε
    have a5 : Tendsto (fun n : ℕ => 2 * Real.exp (-(c * ((n+2 : ℕ):ℝ)))) atTop (𝓝 0) := by
      have a6 : Tendsto (fun n : ℕ => c * ((n+2 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop c0
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp a6).const_mul 2
      rwa [mul_zero] at this
    filter_upwards [hc, a5.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n a7 a8
    have a9 : {i | |((B n).M i : ℝ) / (n+2 : ℕ) - ν| < ε} =
        {i | ε ≤ |(((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2) / ((n+2 : ℕ):ℝ) - (ν - 1/2)|}ᶜ := by
      ext i
      have e1 : (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2) / ((n+2 : ℕ):ℝ) - (ν - 1/2) = ((B n).M i : ℝ) / (n+2 : ℕ) - ν := by
        have := (hL0 n).ne'
        field_simp; ring
      change _ ↔ ¬ ε ≤ |_|
      rw [e1, not_le]; rfl
    rw [a9, probReal_compl_eq_one_sub (meas_conf _)]
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = p z - z * (ν - 1/2) - a := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨K, hK⟩ : ∃ K, K = |z| + κ * 2 + 1 := ⟨_, rfl⟩
    have hK0 : 0 < K := by rw [hK]; positivity
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min η (δ / (2 * K)) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; exact lt_min hη0 (by positivity)
    have hε1 : ε ≤ η := by rw [hε]; exact min_le_left _ _
    have hε2 : K * ε ≤ δ / 2 := by
      have : ε ≤ δ / (2 * K) := by rw [hε]; exact min_le_right _ _
      calc K * ε ≤ K * (δ / (2 * K)) := mul_le_mul_of_nonneg_left this hK0.le
        _ = δ / 2 := by field_simp
    filter_upwards [hcon ε hε0, (hP z).eventually (lt_mem_nhds (show p z - δ/4 < p z by linarith)),
      log_len.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by linarith)),
      (Metric.tendsto_nhds.1 hM) ε hε0] with n g1 g2 g3 g4
    rw [Real.dist_eq] at g4
    have g5 := sec_lower (B n) hη0 hC (hD n) (hD' n) b z (ν := ν) (ε := ε) (by rw [hη] at hε1 ⊢; linarith)
      (by rw [hη] at hε1 ⊢; linarith) (Nat.succ_pos _) g4 (by rw [← hκ]; exact hκ0) g1
    rw [← hκ] at g5
    unfold freeE at g2
    rw [Zp_eq (B n), lt_div_iff₀ (hL0 n)] at g2
    rw [div_lt_iff₀ (hL0 n)] at g3
    rw [lt_div_iff₀ (hL0 n)]
    have g6 : (|z| * ε + κ * (2 * ε)) ≤ δ/2 := by
      refine le_trans ?_ hε2
      rw [hK]; nlinarith
    have g7 := mul_le_mul_of_nonneg_left g6 (hL0 n).le
    have g8 := mul_pos (hL0 n) hδ0
    have e : a = p z - z * (ν - 1/2) - δ := by rw [hδ]; ring
    rw [e]
    nlinarith
  · intro a ha
    have u1 : Tendsto (fun n => freeE J h hL hR φ per Δ b z n - z * ((M n : ℝ) / (n+2 : ℕ) - 1/2)) atTop (𝓝 (p z - z * (ν - 1/2))) :=
      (hP z).sub ((hM.sub_const _).const_mul z)
    filter_upwards [u1.eventually (gt_mem_nhds ha), hle] with n g1 g2
    refine lt_of_le_of_lt ?_ g1
    have p0 := sec_pos (B n) (hD n) (hD' n) b g2
    have g3 := Real.log_le_log (mul_pos (Real.exp_pos _) p0) (sec_le (B n) b z (M n))
    rw [Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at g3
    unfold freeE
    rw [Zp_eq (B n), div_le_iff₀ (hL0 n)]
    have hne := (hL0 n).ne'
    have e : (Real.log (∑ i, (B n).wt b z i) / ((n+2 : ℕ):ℝ) - z * ((M n : ℝ) / ((n+2 : ℕ):ℝ) - 1/2)) * ((n+2 : ℕ):ℝ) =
        Real.log (∑ i, (B n).wt b z i) - z * ((M n : ℝ) - ((n+2 : ℕ):ℝ)/2) := by field_simp
    rw [e]; linarith

end Limit

#print axioms sector_limit

end XXZ.AnnalsGibbs.TBA.Chain
