import AnnalsGibbs.ClaudeTBASecD
import AnnalsGibbs.ClaudeTBAMix

/-!
The Gibbs law conditioned on N = M_L (Section 7.1).  By the third identity of (1.7) the event N = M_L has the probability e^{-o(L)}
in the full ensemble at the field z with p_z(b,z) = ν - 1/2.  Hence an event with the probability O(e^{-cL}) in the full ensemble has
the probability O(e^{-cL/2}) in the sector.  This gives the concentration of the energy per site at e = -p_b in the sector and the
convergence of its mean.  The number of eigenstates in an event of conditional probability tending to one, restricted to a shrinking
energy window, is exp(L(S + o(1))) with S = p - z(ν-1/2) + be.  Conversely, an event whose conditional probability tends to zero for
every sequence M_L/L → ν has a probability tending to zero in the full ensemble.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

section Fixed
variable {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

/-- The Gibbs law conditioned on N = m, with the probabilities e^{-bE_i}/Tr_{N=m} e^{-bA}. -/
def EigBasis.secLaw (b : ℝ) (m : ℕ) : Measure (Conf n) := (B.law b 0)[|{i | B.M i = m}]

instance (b : ℝ) (m : ℕ) : IsFiniteMeasure (B.secLaw b m) := by unfold EigBasis.secLaw; infer_instance

/-- The conditional probabilities do not depend on z. -/
theorem cond_law_real (b z : ℝ) (m : ℕ) (G : Set (Conf n)) [DecidablePred (· ∈ G)] :
    ((B.law b z)[|{i | B.M i = m}]).real G = wsum b B.E ((sec B m).filter (· ∈ G)) / secZ B b m := by
  have hZ := B.sum_pos b z
  have he := Real.exp_pos (z * ((m:ℝ) - (n:ℝ)/2))
  have h1 : (B.law b z).real {i | B.M i = m} = Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * secZ B b m / ∑ k, B.wt b z k := by
    rw [law_real, ← wt_sec]
    congr 1
  have h2 : (B.law b z).real ({i | B.M i = m} ∩ G) =
      Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * wsum b B.E ((sec B m).filter (· ∈ G)) / ∑ k, B.wt b z k := by
    rw [law_real]
    congr 1
    unfold wsum
    rw [Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
    · rw [Finset.mem_filter, Finset.mem_filter, mem_sec]; simp
    · rw [Finset.mem_filter] at hi
      unfold EigBasis.wt
      rw [(mem_sec B).1 hi.1, ← Real.exp_add, add_comm]
  have h3 : ((B.law b z)[|{i | B.M i = m}]).real G = ((B.law b z).real {i | B.M i = m})⁻¹ * (B.law b z).real ({i | B.M i = m} ∩ G) := by
    rw [measureReal_def, cond_apply (meas_conf _), ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  rw [h3, h1, h2, inv_mul_eq_div, div_div_div_cancel_right₀ hZ.ne', mul_div_mul_left _ _ he.ne']

theorem secLaw_eq (b z : ℝ) (m : ℕ) : (B.law b z)[|{i | B.M i = m}] = B.secLaw b m := by
  classical
  ext G -
  have h1 := (cond_law_real B b z m G).trans (cond_law_real B b 0 m G).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

theorem secLaw_real (b : ℝ) (m : ℕ) (G : Set (Conf n)) [DecidablePred (· ∈ G)] :
    (B.secLaw b m).real G = wsum b B.E ((sec B m).filter (· ∈ G)) / secZ B b m := cond_law_real B b 0 m G

theorem secLaw_single (b : ℝ) {m : ℕ} {i : Conf n} (hi : B.M i = m) :
    (B.secLaw b m).real {i} = Real.exp (-b * B.E i) / secZ B b m := by
  rw [secLaw_real]
  have e : (sec B m).filter (· ∈ ({i} : Set (Conf n))) = {i} := by
    ext k
    rw [Finset.mem_filter, mem_sec, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  rw [e]
  unfold wsum
  rw [Finset.sum_singleton]

theorem secLaw_univ {b : ℝ} {m : ℕ} (h : 0 < secZ B b m) : (B.secLaw b m).real univ = 1 := by
  rw [secLaw_real]
  have e : (sec B m).filter (· ∈ (univ : Set (Conf n))) = sec B m := Finset.filter_true_of_mem fun _ _ => mem_univ _
  rw [e]
  exact div_self h.ne'

theorem secLaw_prob {b : ℝ} {m : ℕ} (h : 0 < secZ B b m) : IsProbabilityMeasure (B.secLaw b m) := by
  constructor
  have h1 := secLaw_univ B h
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-- P(G | N=m) ≤ P(G)/P(N=m). -/
theorem secLaw_le (b z : ℝ) {m : ℕ} (h : 0 < secZ B b m) (G : Set (Conf n)) :
    (B.secLaw b m).real G ≤ (∑ i, B.wt b z i) / (Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * secZ B b m) * (B.law b z).real G := by
  classical
  have hZ := B.sum_pos b z
  have he := Real.exp_pos (z * ((m:ℝ) - (n:ℝ)/2))
  rw [secLaw_real, law_real]
  have h1 : Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * wsum b B.E ((sec B m).filter (· ∈ G)) ≤ ∑ i ∈ Finset.univ.filter (· ∈ G), B.wt b z i := by
    unfold wsum
    rw [Finset.mul_sum]
    have h2 : ∑ i ∈ (sec B m).filter (· ∈ G), Real.exp (z * ((m:ℝ) - (n:ℝ)/2)) * Real.exp (-b * B.E i) =
        ∑ i ∈ (sec B m).filter (· ∈ G), B.wt b z i := Finset.sum_congr rfl fun i hi => by
      unfold EigBasis.wt
      rw [(mem_sec B).1 (Finset.mem_filter.1 hi).1, ← Real.exp_add, add_comm]
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
      fun i _ _ => (B.wt_pos b z i).le
  rw [div_mul_div_comm, mul_comm (∑ i, B.wt b z i), mul_div_mul_right _ _ hZ.ne', div_le_div_iff₀ h (mul_pos he h)]
  nlinarith

/-- |E_i| ≤ Cn if the row and column sums of A are at most Cn. -/
theorem E_abs {C : ℝ} (h : RC C A) (i : Conf n) : |B.E i| ≤ C := by
  have h1 := h.entry B.unit i
  rwa [conj_A, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs] at h1

end Fixed

section Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool}

theorem len_atTop : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

theorem exp_len {c : ℝ} (hc : 0 < c) (a : ℝ) : Tendsto (fun n : ℕ => a * Real.exp (-(c * ((n+2 : ℕ):ℝ)))) atTop (𝓝 0) := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (len_atTop.const_mul_atTop hc)).const_mul a
  rwa [mul_zero] at this

variable (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n))

theorem secZ_pos_ev (b : ℝ) {ν : ℝ} (h1 : ν < 1) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) :
    ∀ᶠ n in atTop, 0 < secZ (B n) b (M n) := by
  filter_upwards [hM.eventually (gt_mem_nhds h1)] with n hn
  rw [div_lt_one (by positivity)] at hn
  exact sec_pos (B n) (com_bH J h hL hR Δ φ per n _ rc_sm) (com_bH J h hL hR Δ φ per n _ rc_sp) b (by exact_mod_cast hn.le)

/-- **The sector has the probability e^{-o(L)}**: for every c > 0 and all large L one has P(G | N=M_L) ≤ e^{cL} P(G) for all events G. -/
theorem sector_small {p : ℝ → ℝ} {b z ν : ℝ} (hP : ∀ z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p z)))
    (hz : HasDerivAt p (ν - 1/2) z) (h0 : 0 < ν) (h1 : ν < 1) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ G : Set (Conf (n+2)),
      ((B n).secLaw b (M n)).real G ≤ Real.exp (c * (n+2 : ℕ)) * ((B n).law b z).real G := by
  have a1 := sector_limit hP hz h0 h1 hM
  simp only [secTr_eq (B _)] at a1
  have a2 : Tendsto (fun n => freeE J h hL hR φ per Δ b z n - z * ((M n : ℝ) / (n+2 : ℕ) - 1/2) -
      Real.log (secZ (B n) b (M n)) / (n+2 : ℕ)) atTop (𝓝 0) := by
    have := ((hP z).sub ((hM.sub_const (1/2)).const_mul z)).sub a1
    rwa [sub_self] at this
  filter_upwards [a2.eventually (gt_mem_nhds hc), secZ_pos_ev B b h1 hM] with n a3 a4 G
  refine (secLaw_le (B n) b z a4 G).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  have hZ := (B n).sum_pos b z
  have he := Real.exp_pos (z * ((M n:ℝ) - ((n+2 : ℕ):ℝ)/2))
  rw [← Real.log_le_iff_le_exp (div_pos hZ (mul_pos he a4)), Real.log_div hZ.ne' (mul_pos he a4).ne', Real.log_mul he.ne' a4.ne',
    Real.log_exp]
  unfold freeE at a3
  rw [Zp_eq (B n)] at a3
  have e : Real.log (∑ i, (B n).wt b z i) / ((n+2 : ℕ):ℝ) - z * ((M n : ℝ) / ((n+2 : ℕ):ℝ) - 1/2) -
      Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) =
      (Real.log (∑ i, (B n).wt b z i) - (z * ((M n:ℝ) - ((n+2 : ℕ):ℝ)/2) + Real.log (secZ (B n) b (M n)))) / ((n+2 : ℕ):ℝ) := by
    field_simp; ring
  rw [e, div_lt_iff₀ hL0] at a3
  exact a3.le

/-- The Gibbs law conditioned on N = M_L with the entropy S and the energy e per site: the free energy, the concentration of the energy
and the number of eigenstates. -/
structure SectorLaw (M : ℕ → ℕ) (b S e : ℝ) : Prop where
  /-- L⁻¹ log Tr_{N=M_L} e^{-b𝐇} → S - be -/
  free : Tendsto (fun n => Real.log (secTr (bH J h hL hR Δ φ per n) b (M n)) / (n+2 : ℕ)) atTop (𝓝 (S - b * e))
  /-- E/L is close to e outside an event of exponentially small conditional probability -/
  energy : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    ((B n).secLaw b (M n)).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ)))
  /-- the conditional mean of E/L tends to e -/
  mean : Tendsto (fun n => (∫ i, (B n).E i ∂((B n).secLaw b (M n))) / (n+2 : ℕ)) atTop (𝓝 e)
  /-- an event whose conditional probability tends to one contains, in a shrinking energy window, eigenstates of conditional probability
  tending to one, each with the probability exp(-L(S + o(1))) uniformly; their number is exp(L(S + o(1))) -/
  count : ∀ G : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).secLaw b (M n)).real (G n)) atTop (𝓝 1) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ((B n).secLaw b (M n)).real (G n ∩ {i | |(B n).E i / (n+2 : ℕ) - e| ≤ ε n})) atTop (𝓝 1) ∧
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i, (B n).M i = M n → |(B n).E i / (n+2 : ℕ) - e| ≤ ε n →
        |Real.log (((B n).secLaw b (M n)).real {i}) / (n+2 : ℕ) + S| ≤ η n) ∧
      Tendsto (fun n => Real.log ({i | (B n).M i = M n ∧ i ∈ G n ∧ |(B n).E i / (n+2 : ℕ) - e| ≤ ε n}.ncard : ℝ) / (n+2 : ℕ)) atTop (𝓝 S)

/-- **Theorem A(iii) in a fixed sector, from the pressure.**  Let L⁻¹ log Z_L(b',z') → P(b',z') for all real b', z' and let P have the
partial derivatives -e in b and ν - 1/2 in z at (b,z), 0 < ν < 1.  For every sequence M_L/L → ν the law conditioned on N = M_L has
the free energy P(b,z) - z(ν - 1/2) per site, its energy per site concentrates at e, and it consists of exp(L(S + o(1))) states with
P = S - be + z(ν - 1/2). -/
theorem sector_law {P : ℝ → ℝ → ℝ} (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z))) {b z e ν : ℝ}
    (hb : HasDerivAt (fun b => P b z) (-e) b) (hz : HasDerivAt (fun z => P b z) (ν - 1/2) z) (h0 : 0 < ν) (h1 : ν < 1) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) {S : ℝ} (hS : P b z = S - b * e + z * (ν - 1/2)) : SectorLaw B M b S e := by
  classical
  have hfree := sector_limit (hP b) hz h0 h1 hM
  have hpos := secZ_pos_ev B b h1 hM
  have hE : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ((B n).secLaw b (M n)).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ))) := fun ε hε => by
    obtain ⟨c, c0, hc⟩ := (gibbs_concentration hP B hb hz).1 ε hε
    refine ⟨c/2, by positivity, ?_⟩
    filter_upwards [hc, sector_small B (hP b) hz h0 h1 hM (half_pos c0)] with n a1 a2
    refine (a2 _).trans ((mul_le_mul_of_nonneg_left a1.2 (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hE0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((B n).secLaw b (M n)).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|}) atTop (𝓝 0) :=
    fun ε hε => by
      obtain ⟨c, c0, hc⟩ := hE ε hε
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_len c0 2) (Eventually.of_forall fun n => measureReal_nonneg) hc
  have eS : P b z - z * (ν - 1/2) = S - b * e := by rw [hS]; ring
  have eS' : S - b * e + b * e = S := by ring
  rw [eS] at hfree
  refine ⟨hfree, hE, ?_, fun G hG => ?_⟩
  · -- the mean
    obtain ⟨C, hC⟩ : ∃ C, C = cE J hL hR Δ + |e| := ⟨_, rfl⟩
    have hC0 : 0 ≤ C := by rw [hC]; have := cE_nonneg J hL hR Δ; positivity
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have hK : 0 < ε / (2 * (C + 1)) := by positivity
    filter_upwards [(hE0 _ hε2).eventually (gt_mem_nhds hK), hpos] with n a1 a2
    have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have := secLaw_prob (B n) a2
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (B n).secLaw b (M n) := ⟨_, rfl⟩
    rw [← hQ] at a1 this ⊢
    obtain ⟨S, hS⟩ : ∃ S : Set (Conf (n+2)), S = {i | ε/2 ≤ |(B n).E i / (n+2 : ℕ) - e|} := ⟨_, rfl⟩
    rw [← hS] at a1
    have e1 : (∫ i, (B n).E i ∂Q) / ((n+2 : ℕ):ℝ) - e = ∫ i, ((B n).E i / ((n+2 : ℕ):ℝ) - e) ∂Q := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul, integral_div]
    have b1 : ∀ i, ‖(B n).E i / ((n+2 : ℕ):ℝ) - e‖ ≤ ε/2 + C * S.indicator 1 i := fun i => by
      rw [Real.norm_eq_abs]
      by_cases hi : i ∈ S
      · rw [indicator_of_mem hi, Pi.one_apply, mul_one, hC]
        have b2 := E_abs (B n) (rc_bH J h hL hR Δ φ per n) i
        have b3 : |(B n).E i / ((n+2 : ℕ):ℝ)| ≤ cE J hL hR Δ := by rwa [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
        linarith [abs_sub ((B n).E i / ((n+2 : ℕ):ℝ)) e]
      · rw [indicator_of_notMem hi, mul_zero, add_zero]
        rw [hS] at hi
        exact (not_le.1 hi).le
    rw [Real.dist_eq, e1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (Integrable.of_finite) (Eventually.of_forall b1)).trans_lt ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator_one (meas_conf S)]
    have b4 : C * Q.real S ≤ (C + 1) * Q.real S := mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have b5 : (C + 1) * Q.real S < ε/2 := by
      rw [lt_div_iff₀ (by positivity)] at a1
      linarith
    linarith
  · -- the number of states
    have hf : Tendsto (fun n => Real.log (wsum b (B n).E (sec (B n) (M n))) / ((n+2 : ℕ):ℝ)) atTop (𝓝 (S - b * e)) := by
      refine hfree.congr fun n => ?_
      rw [secTr_eq (B n)]; rfl
    have hG' : Tendsto (fun n => wsum b (B n).E ((sec (B n) (M n)).filter (· ∈ G n)) / wsum b (B n).E (sec (B n) (M n))) atTop (𝓝 1) :=
      hG.congr fun n => secLaw_real (B n) b (M n) (G n)
    have hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => wsum b (B n).E ((sec (B n) (M n)).filter fun i => δ < |(B n).E i / ((n+2 : ℕ):ℝ) - e|) /
        wsum b (B n).E (sec (B n) (M n))) atTop (𝓝 0) := fun δ hδ => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE0 δ hδ)
        (fun n => div_nonneg (wsum_nonneg _ _ _) (wsum_nonneg _ _ _)) fun n => ?_
      beta_reduce
      rw [secLaw_real]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => (Real.exp_pos _).le)
        (wsum_nonneg _ _ _)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.le⟩
    obtain ⟨ε, h2, h3, h4⟩ := count_states len_atTop hf (fun n => Finset.filter_subset _ _) hG' hc
    rw [eS'] at h4
    refine ⟨ε, h2, h3.congr fun n => ?_, ?_, h4.congr fun n => ?_⟩
    · rw [secLaw_real]
      unfold secZ
      congr 2
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, and_assoc]; rfl
    · refine ⟨fun n => |b| * ε n + |Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) - (S - b * e)|, ?_, ?_⟩
      · have a1 := h2.const_mul |b|
        have a2 := (hf.sub_const (S - b * e)).abs
        rw [sub_self, abs_zero] at a2
        have a3 := a1.add a2
        rwa [mul_zero, add_zero] at a3
      · filter_upwards [hpos] with n a1 i a2 a3
        have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
        rw [secLaw_single (B n) b a2, Real.log_div (Real.exp_pos _).ne' a1.ne', Real.log_exp]
        have e1 : (-b * (B n).E i - Real.log (secZ (B n) b (M n))) / ((n+2 : ℕ):ℝ) + S =
            -b * ((B n).E i / ((n+2 : ℕ):ℝ) - e) - (Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) - (S - b * e)) := by ring
        rw [e1]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
    · congr 3
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [mem_sec, and_assoc]

/-- N/L → ν in probability in the full ensemble at (b,z). -/
def DensityTo (b z ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).law b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0)

theorem Concentrated.density {b z ν e : ℝ} (hB : Concentrated B b z ν e) : DensityTo B b z ν := fun ε hε => by
  obtain ⟨c, c0, hc⟩ := hB.1 ε hε
  have a1 : Tendsto (fun n => ((B n).law b z).real {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_len c0 2) (Eventually.of_forall fun n => measureReal_nonneg)
      (hc.mono fun n h => h.1)
  have a2 := ENNReal.tendsto_ofReal a1
  rw [ENNReal.ofReal_zero] at a2
  exact a2.congr fun n => ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **From fixed sectors to the full ensemble** for the chain: if N/L → ν in probability at (b,z) and for every sequence M_L/L → ν one of
the events F_k has a conditional probability tending to zero, then one of them has a probability tending to zero in the full ensemble. -/
theorem full_of_sectors {b z ν : ℝ} (hN : DensityTo B b z ν) (h0 : 0 ≤ ν) {F : ℕ → ∀ n, Set (Conf (n+2))}
    (hF : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      ∃ k, Tendsto (fun n => (B n).secLaw b (M n) (F k n)) atTop (𝓝 0)) :
    ∃ k, Tendsto (fun n => (B n).law b z (F k n)) atTop (𝓝 0) := by
  refine mixture_exponent (fun n => (B n).law b z) (N := fun n => (B n).M) (fun n => measurable_of_finite _) len_atTop hN h0
    fun M hM => ?_
  obtain ⟨k, hk⟩ := hF M hM
  refine ⟨k, hk.congr fun n => ?_⟩
  rw [← secLaw_eq (B n) b z]; rfl

end Chain

#print axioms sector_law
#print axioms Concentrated.density
#print axioms full_of_sectors

end XXZ.AnnalsGibbs.TBA.Chain
