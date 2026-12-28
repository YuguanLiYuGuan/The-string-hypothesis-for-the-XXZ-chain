import AnnalsGibbs.ClaudeTBAHot
import AnnalsGibbs.ClaudeTBASecF

/-!
Supplements on the Gibbs law of the chain (14_limits.tex, l. 2-5 and 67-74, and 01_introduction.tex, l. 76-78).

The scaled logarithmic moment generating functions of N - L/2 and of 𝐇 converge to differences of the pressure.  The states of
an event of probability tending to one, restricted to a window |E/L - e| ≤ ε_L with any ε_L → 0 that tends to zero slowly
enough, have the probability exp(-L(S + o(1))) each and are exp(L(S + o(1))) in number.  This holds in a sector and in the full
ensemble.  If S < log 2, then the Gibbs law is carried by a set of vectors whose fraction in the basis tends to zero.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### Counting from uniform probabilities -/

section Count
variable {ι : ℕ → Type*} [∀ n, Finite (ι n)] [∀ n, MeasurableSpace (ι n)] [∀ n, MeasurableSingletonClass (ι n)]
  {μ : ∀ n, Measure (ι n)} {ℓ : ℕ → ℝ} {S : ℝ}

/-- If the elements of A_n have the probabilities exp(-ℓ_n(S + o(1))) uniformly and P(A_n) → 1, then |A_n| = exp(ℓ_n(S + o(1))).
-/
theorem count_uniform [∀ n, IsFiniteMeasure (μ n)] (hℓ : Tendsto ℓ atTop atTop) {A : ∀ n,
    Set (ι n)} (hA : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 1))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop, ∀ i ∈ A n, 0 < (μ n).real {i})
    (hu : ∀ᶠ n in atTop, ∀ i ∈ A n, |Real.log ((μ n).real {i}) / ℓ n + S| ≤ η n) :
    Tendsto (fun n => Real.log ((A n).ncard : ℝ) / ℓ n) atTop (𝓝 S) := by
  have h1 : Tendsto (fun n => Real.log ((μ n).real (A n)) / ℓ n) atTop (𝓝 0) := by
    have := (hA.log one_ne_zero).mul hℓ.inv_tendsto_atTop
    rw [Real.log_one, mul_zero] at this
    exact this
  have h2 : ∀ᶠ n in atTop, |Real.log ((A n).ncard : ℝ) / ℓ n - S - Real.log ((μ n).real (A n)) / ℓ n| ≤ η n := by
    filter_upwards [h0, hu, hA.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)), hℓ.eventually_gt_atTop 0] with n a0 a1 a2 a3
    have fA : (A n).Finite := Set.toFinite _
    set F := fA.toFinset with hF
    have cF : (A n).ncard = F.card := by rw [hF, Set.ncard_eq_toFinset_card _ fA]
    have sF : (μ n).real (A n) = ∑ i ∈ F, (μ n).real {i} := by
      rw [sum_measureReal_singleton, hF, fA.coe_toFinset]
    have mF : ∀ i, i ∈ F ↔ i ∈ A n := fun i => by rw [hF, fA.mem_toFinset]
    have ne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [sF, h, Finset.sum_empty] at a2
      exact lt_irrefl _ a2
    have cpos : (0:ℝ) < F.card := by exact_mod_cast ne.card_pos
    have b1 : ∀ i ∈ F, Real.exp (ℓ n * (-S - η n)) ≤ (μ n).real {i} ∧ (μ n).real {i} ≤ Real.exp (ℓ n * (-S + η n)) :=
        fun i hi => by
      have c1 := a0 i ((mF i).1 hi)
      have c2 := abs_le.1 (a1 i ((mF i).1 hi))
      have c3 : Real.log ((μ n).real {i}) = ℓ n * (Real.log ((μ n).real {i}) / ℓ n) := by field_simp
      constructor
      · rw [← Real.le_log_iff_exp_le c1, c3]
        exact mul_le_mul_of_nonneg_left (by linarith [c2.1]) a3.le
      · rw [← Real.log_le_iff_le_exp c1, c3]
        exact mul_le_mul_of_nonneg_left (by linarith [c2.2]) a3.le
    have b2 : F.card * Real.exp (ℓ n * (-S - η n)) ≤ (μ n).real (A n) := by
      rw [sF, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun i hi => (b1 i hi).1
    have b3 : (μ n).real (A n) ≤ F.card * Real.exp (ℓ n * (-S + η n)) := by
      rw [sF, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (b1 i hi).2
    have b4 := Real.log_le_log (by positivity) b2
    have b5 := Real.log_le_log a2 b3
    rw [Real.log_mul cpos.ne' (Real.exp_pos _).ne', Real.log_exp] at b4 b5
    rw [cF, show Real.log (F.card : ℝ) / ℓ n - S - Real.log ((μ n).real (A n)) / ℓ n =
      (Real.log (F.card : ℝ) - ℓ n * S - Real.log ((μ n).real (A n))) / ℓ n by field_simp, abs_le]
    constructor
    · rw [le_div_iff₀ a3]; linarith
    · rw [div_le_iff₀ a3]; linarith
  have h3 : Tendsto (fun n => Real.log ((A n).ncard : ℝ) / ℓ n - S - Real.log ((μ n).real (A n)) / ℓ n) atTop (𝓝 0) :=
    squeeze_zero_norm' h2 hη
  have h4 := (h3.add h1).add_const S
  rw [zero_add, zero_add] at h4
  exact h4.congr fun n => by ring

/-- P(G_n ∩ W_n) → 1 if P(G_n) → 1 and P(W_n^c) → 0. -/
theorem inter_one [∀ n, IsFiniteMeasure (μ n)] (h1 : ∀ n, (μ n).real univ ≤ 1) {G W : ∀ n,
    Set (ι n)} (hG : Tendsto (fun n => (μ n).real (G n)) atTop (𝓝 1))
    (hW : Tendsto (fun n => (μ n).real (W n)ᶜ) atTop (𝓝 0)) : Tendsto (fun n => (μ n).real (G n ∩ W n)) atTop (𝓝 1) := by
  have hm : ∀ n (s : Set (ι n)), MeasurableSet s := fun n s => (Set.toFinite s).measurableSet
  have h4 := hG.sub hW
  rw [sub_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun n => ?_)
    fun n => (measureReal_mono (subset_univ _)).trans (h1 n)
  have h2 : (μ n).real (G n) ≤ (μ n).real (G n ∩ W n) + (μ n).real (W n)ᶜ := by
    have h3 : G n ⊆ (G n ∩ W n) ∪ (W n)ᶜ := fun i hi => by
      by_cases h : i ∈ W n
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr h
    exact (measureReal_mono h3).trans (measureReal_union_le _ _)
  change (μ n).real (G n) - (μ n).real (W n)ᶜ ≤ _
  linarith

/-- **Slow windows.** Let X_n ≥ δ have a probability tending to zero for every δ > 0, and let all i with p_i > 0 satisfy |log
p_i/ℓ_n + S| ≤ C X_n(i) + r_n with r_n → 0.  Then there is ε_n ↓ 0 such that for every ε'_n → 0 with ε'_n ≥ ε_n and every event
G_n of probability tending to one the event G_n ∩ {X_n ≤ ε'_n} has probability tending to one and contains exp(ℓ_n(S + o(1)))
elements of positive probability, each with the probability exp(-ℓ_n(S + o(1))) uniformly. -/
theorem slow_windows [∀ n, IsFiniteMeasure (μ n)] (h1 : ∀ n, (μ n).real univ ≤ 1) (hℓ : Tendsto ℓ atTop atTop) {X : ∀ n, ι n → ℝ}
    (hX : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (μ n).real {i | δ ≤ X n i}) atTop (𝓝 0)) {C : ℝ} (hC : 0 ≤ C) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hu : ∀ᶠ n in atTop, ∀ i, 0 < (μ n).real {i} → |Real.log ((μ n).real {i}) / ℓ n + S| ≤
        C * X n i + r n) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) → (∀ᶠ n in atTop, ε n ≤ ε' n) →
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i, 0 < (μ n).real {i} → X n i ≤ ε' n →
        |Real.log ((μ n).real {i}) / ℓ n + S| ≤ η n) ∧
      ∀ G : ∀ n, Set (ι n), Tendsto (fun n => (μ n).real (G n)) atTop (𝓝 1) →
        Tendsto (fun n => (μ n).real (G n ∩ {i | X n i ≤ ε' n})) atTop (𝓝 1) ∧
        Tendsto (fun n => Real.log ({i | 0 < (μ n).real {i} ∧ i ∈ G n ∧ X n i ≤ ε' n}.ncard : ℝ) / ℓ n) atTop (𝓝 S) := by
  have hm : ∀ n (s : Set (ι n)), MeasurableSet s := fun n s => (Set.toFinite s).measurableSet
  obtain ⟨ε, i1, h2, h3, h4⟩ := antitone_diagonal (u := fun ε n => μ n {i | ε ≤ X n i})
    (fun n ε ε' h => measure_mono fun i hi => h.trans hi) fun δ hδ => by
      have := ENNReal.tendsto_ofReal (hX δ hδ)
      rw [ENNReal.ofReal_zero] at this
      exact this.congr fun n => ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨ε, i1, h2, h3, fun ε' g1 g2 => ?_⟩
  have h5 : Tendsto (fun n => C * ε' n + r n) atTop (𝓝 0) := by
    have := (g1.const_mul C).add hr
    rwa [mul_zero, add_zero] at this
  have h6 : ∀ᶠ n in atTop, ∀ i, 0 < (μ n).real {i} → X n i ≤ ε' n → |Real.log ((μ n).real {i}) / ℓ n + S| ≤ C * ε' n + r n := by
    filter_upwards [hu] with n a1 i a2 a3
    exact (a1 i a2).trans (by linarith [mul_le_mul_of_nonneg_left a3 hC])
  have h7 : Tendsto (fun n => (μ n).real {i | X n i ≤ ε' n}ᶜ) atTop (𝓝 0) := by
    have h8 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
    rw [ENNReal.toReal_zero] at h8
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8 (Eventually.of_forall fun n => measureReal_nonneg) ?_
    filter_upwards [g2] with n a1
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun i hi => ?_)
    rw [mem_compl_iff] at hi
    change ¬ X n i ≤ ε' n at hi
    exact a1.trans (not_le.1 hi).le
  refine ⟨⟨_, h5, h6⟩, fun G hG => ?_⟩
  have h9 := inter_one h1 hG h7
  refine ⟨h9, ?_⟩
  have e : ∀ n, (μ n).real {i | 0 < (μ n).real {i} ∧ i ∈ G n ∧ X n i ≤ ε' n} = (μ n).real (G n ∩ {i | X n i ≤ ε' n}) :=
      fun n => by
    refine le_antisymm (measureReal_mono fun i hi => hi.2) ?_
    have z0 : (μ n).real {i | ¬ 0 < (μ n).real {i}} = 0 := by
      have fz : {i : ι n | ¬ 0 < (μ n).real {i}}.Finite := Set.toFinite _
      rw [← fz.coe_toFinset, ← sum_measureReal_singleton]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [fz.mem_toFinset] at hi
      exact le_antisymm (not_lt.1 hi) measureReal_nonneg
    calc (μ n).real (G n ∩ {i | X n i ≤ ε' n})
        ≤ (μ n).real ({i | 0 < (μ n).real {i} ∧ i ∈ G n ∧ X n i ≤ ε' n} ∪ {i | ¬ 0 < (μ n).real {i}}) :=
          measureReal_mono fun i hi => by
            by_cases h : 0 < (μ n).real {i}
            · exact Or.inl ⟨h, hi.1, hi.2⟩
            · exact Or.inr h
      _ ≤ _ := (measureReal_union_le _ _).trans (by rw [z0, add_zero])
  refine count_uniform hℓ (h9.congr fun n => (e n).symm) h5 (Eventually.of_forall fun n i hi => hi.1) ?_
  filter_upwards [h6] with n a1 i hi
  exact a1 i hi.1 hi.2.2

end Count

/-! ### The sectors -/

section Chain
variable {J h hL hR Δ φ : ℝ} {per : Bool} {B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)}

/-- **Counting equilibrium states in a sector** (14_limits.tex, l. 67-74).  There is ε_L ↓ 0 such that for every ε'_L → 0 with
ε'_L ≥ ε_L the states of the sector with |E/L - e| ≤ ε'_L have the conditional probability exp(-L(S_YY + o(1))) uniformly.
Every event of conditional probability tending to one keeps this property after intersection with the window, and the number of
its states in the window is exp(L(S_YY + o(1))). -/
theorem SectorLaw.count_slow {M : ℕ → ℕ} {b S e : ℝ} (hS : SectorLaw B M b S e) (hM : ∀ᶠ n in atTop, 0 < secZ (B n) b (M n)) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) → (∀ᶠ n in atTop, ε n ≤ ε' n) →
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i, (B n).M i = M n → |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n →
        |Real.log (((B n).secLaw b (M n)).real {i}) / (n+2 : ℕ) + S| ≤ η n) ∧
      ∀ G : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).secLaw b (M n)).real (G n)) atTop (𝓝 1) →
        Tendsto (fun n => ((B n).secLaw b (M n)).real (G n ∩ {i | |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n})) atTop (𝓝 1) ∧
        Tendsto (fun n => Real.log ({i | (B n).M i = M n ∧ i ∈ G n ∧ |(B n).E i / (n+2 : ℕ) - e| ≤ ε' n}.ncard : ℝ) / (n+2 : ℕ))
          atTop (𝓝 S) := by
  classical
  have h1 : ∀ n, ((B n).secLaw b (M n)).real univ ≤ 1 := fun n => by
    rw [secLaw_real, Finset.filter_true_of_mem fun _ _ => mem_univ _]
    exact div_self_le_one _
  have hE0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((B n).secLaw b (M n)).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|}) atTop (𝓝 0) :=
    fun ε hε => by
      obtain ⟨c, c0, hc⟩ := hS.energy ε hε
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_len c0 2)
          (Eventually.of_forall fun n => measureReal_nonneg) hc
  have hf : Tendsto (fun n => Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ)) atTop (𝓝 (S - b * e)) := by
    refine hS.free.congr fun n => ?_
    rw [secTr_eq (B n)]
  have hr : Tendsto (fun n => |Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) - (S - b * e)|) atTop (𝓝 0) := by
    have := (hf.sub_const (S - b * e)).abs
    rwa [sub_self, abs_zero] at this
  -- the states of positive probability are those of the sector
  have hpos : ∀ᶠ n in atTop, ∀ i, 0 < ((B n).secLaw b (M n)).real {i} ↔ (B n).M i = M n := by
    filter_upwards [hM] with n a1 i
    constructor
    · intro h
      by_contra hne
      rw [secLaw_real] at h
      have : (sec (B n) (M n)).filter (· ∈ ({i} : Set (Conf (n+2)))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk hk'
        rw [mem_singleton_iff] at hk'
        rw [hk', mem_sec] at hk
        exact hne hk
      rw [this] at h
      unfold wsum at h
      rw [Finset.sum_empty, zero_div] at h
      exact lt_irrefl _ h
    · intro h
      rw [secLaw_single (B n) b h]
      exact div_pos (Real.exp_pos _) a1
  have hu : ∀ᶠ n in atTop, ∀ i, 0 < ((B n).secLaw b (M n)).real {i} → |Real.log (((B n).secLaw b (M n)).real {i}) /
      ((n+2 : ℕ):ℝ) + S| ≤
      |b| * |(B n).E i / (n+2 : ℕ) - e| + |Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) - (S - b * e)| := by
    filter_upwards [hM, hpos] with n a1 a2 i a3
    have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    rw [secLaw_single (B n) b ((a2 i).1 a3), Real.log_div (Real.exp_pos _).ne' a1.ne', Real.log_exp]
    have e1 : (-b * (B n).E i - Real.log (secZ (B n) b (M n))) / ((n+2 : ℕ):ℝ) + S =
        -b * ((B n).E i / ((n+2 : ℕ):ℝ) - e) - (Real.log (secZ (B n) b (M n)) / ((n+2 : ℕ):ℝ) - (S - b * e)) := by ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [abs_mul, abs_neg]
  obtain ⟨ε, i1, i2, i3, i4⟩ := slow_windows (μ := fun n => (B n).secLaw b (M n)) h1 len_atTop hE0 (abs_nonneg b) hr hu
  refine ⟨ε, i1, i2, i3, fun ε' g1 g2 => ?_⟩
  obtain ⟨⟨η, k1, k2⟩, k3⟩ := i4 ε' g1 g2
  refine ⟨⟨η, k1, ?_⟩, fun G hG => ⟨(k3 G hG).1, (k3 G hG).2.congr' ?_⟩⟩
  · filter_upwards [k2, hpos] with n a1 a2 i a3
    exact a1 i ((a2 i).2 a3)
  · filter_upwards [hpos] with n a2
    congr 4
    ext i
    exact and_congr_left' (a2 i)

/-! ### The full ensemble -/

/-- **The scaled logarithmic moment generating functions** (14_limits.tex, l. 2-3).  If L⁻¹ log Z_L → P for all b, z, then
L⁻¹ log E e^{δ(N - L/2)} → P(b,z+δ) - P(b,z) and L⁻¹ log E e^{δE} → P(b-δ,z) - P(b,z) for every real δ. -/
theorem mgf_limits {P : ℝ → ℝ → ℝ} (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z δ : ℝ) :
    Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop
      (𝓝 (P b (z+δ) - P b z)) ∧
    Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (B n).E i) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop (𝓝 (P
        (b-δ) z - P b z)) := by
  constructor
  · refine ((hP b (z+δ)).sub (hP b z)).congr fun n => ?_
    unfold freeE
    rw [(B n).mgf_M, Zp_eq (B n), Zp_eq (B n), Real.log_div ((B n).sum_pos _ _).ne' ((B n).sum_pos _ _).ne', sub_div]
  · refine ((hP (b-δ) z).sub (hP b z)).congr fun n => ?_
    unfold freeE
    rw [(B n).mgf_E, Zp_eq (B n), Zp_eq (B n), Real.log_div ((B n).sum_pos _ _).ne' ((B n).sum_pos _ _).ne', sub_div]

theorem law_single {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (b z : ℝ) (i : Conf n) :
    (B.law b z).real {i} = B.wt b z i / ∑ k, B.wt b z k := by
  classical
  rw [law_real]
  congr 1
  rw [show (Finset.univ.filter (· ∈ ({i} : Set (Conf n)))) = {i} by ext k; simp, Finset.sum_singleton]

/-- **Counting equilibrium states in the full ensemble.** Let N/L and E/L concentrate at ν and e, let L⁻¹ log Z_L(b,z) → p and S
= p + be - z(ν - 1/2).  There is ε_L ↓ 0 such that for every ε'_L → 0 with ε'_L ≥ ε_L the vectors with |E/L - e|, |N/L - ν| ≤
ε'_L have the probability exp(-L(S + o(1))) uniformly, and every event of probability tending to one contains exp(L(S + o(1)))
of them. -/
theorem Concentrated.count {b z ν e p : ℝ} (hB : Concentrated B b z ν e) (hp : Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 p))
    {S : ℝ} (hS : S = p + b * e - z * (ν - 1/2)) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) → (∀ᶠ n in atTop, ε n ≤ ε' n) →
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ i,
        max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ ε' n →
          |Real.log (((B n).law b z).real {i}) / (n+2 : ℕ) + S| ≤ η n) ∧
      ∀ G : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (G n)) atTop (𝓝 1) →
        Tendsto (fun n => ((B n).law b z).real (G n ∩ {i | max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) /
            (n+2 : ℕ) - ν| ≤ ε' n}))
          atTop (𝓝 1) ∧
        Tendsto (fun n => Real.log ({i | i ∈ G n ∧ max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤
            ε' n}.ncard : ℝ) /
          (n+2 : ℕ)) atTop (𝓝 S) := by
  have h1 : ∀ n, ((B n).law b z).real univ ≤ 1 := fun n => measureReal_le_one
  have hpos : ∀ n i, 0 < ((B n).law b z).real {i} := fun n i => by
    rw [law_single]
    exact div_pos ((B n).wt_pos b z i) ((B n).sum_pos b z)
  have hX : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => ((B n).law b z).real
      {i | δ ≤ max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0) := fun δ hδ => by
    obtain ⟨c, c0, hc⟩ := hB.1 δ hδ
    have h2 := (exp_len c0 2).add (exp_len c0 2)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun n => measureReal_nonneg) ?_
    filter_upwards [hc] with n a1
    have h3 : {i | δ ≤ max |(B n).E i / ((n+2 : ℕ):ℝ) - e| |((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - ν|} ⊆
        {i | δ ≤ |((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - ν|} ∪ {i | δ ≤ |(B n).E i / ((n+2 : ℕ):ℝ) - e|} := fun i hi => by
      rcases le_max_iff.1 (show δ ≤ max _ _ from hi) with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact (measureReal_mono h3).trans ((measureReal_union_le _ _).trans (add_le_add a1.1 a1.2))
  have hr : Tendsto (fun n => |freeE J h hL hR φ per Δ b z n - p|) atTop (𝓝 0) := by
    have := (hp.sub_const p).abs
    rwa [sub_self, abs_zero] at this
  have hu : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < ((B n).law b z).real {i} → |Real.log (((B n).law b z).real {i}) / ((n+2 : ℕ):ℝ) + S| ≤
      (|b| + |z|) * max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν| + |freeE J h hL hR φ per Δ b z n - p| := by
    refine Eventually.of_forall fun n i _ => ?_
    have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have e1 : Real.log (((B n).law b z).real {i}) / ((n+2 : ℕ):ℝ) + S = -b * ((B n).E i / ((n+2 : ℕ):ℝ) - e) +
        z * (((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - ν) - (freeE J h hL hR φ per Δ b z n - p) := by
      unfold freeE
      rw [law_single, Zp_eq (B n), Real.log_div ((B n).wt_pos b z i).ne' ((B n).sum_pos b z).ne', hS]
      unfold EigBasis.wt
      rw [Real.log_exp]
      field_simp; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul, abs_mul, abs_neg, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  obtain ⟨ε, i1, i2, i3, i4⟩ := slow_windows (μ := fun n => (B n).law b z) h1 len_atTop hX (by positivity : 0 ≤ |b| + |z|) hr hu
  refine ⟨ε, i1, i2, i3, fun ε' g1 g2 => ?_⟩
  obtain ⟨⟨η, k1, k2⟩, k3⟩ := i4 ε' g1 g2
  refine ⟨⟨η, k1, k2.mono fun n a1 i a2 => a1 i (hpos n i) a2⟩, fun G hG => ⟨(k3 G hG).1, (k3 G hG).2.congr fun n => ?_⟩⟩
  congr 4
  ext i
  exact ⟨fun h => h.2, fun h => ⟨hpos n i, h⟩⟩

/-- **A set of vanishing relative cardinality can carry the Gibbs measure** (01_introduction.tex, l. 76-78).  The entropy S per
site is at most log 2.  If S < log 2, there are sets A_L of basis vectors with |A_L|/2^L → 0 and probability tending to one. -/
theorem Concentrated.carrier {b z ν e p : ℝ} (hB : Concentrated B b z ν e)
    (hp : Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 p)) {S : ℝ} (hS : S = p + b * e - z * (ν - 1/2)) :
    S ≤ Real.log 2 ∧ (S < Real.log 2 → ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0)) := by
  obtain ⟨ε, i1, i2, i3, i4⟩ := hB.count hp hS
  obtain ⟨-, k3⟩ := i4 ε i3 (Eventually.of_forall fun n => le_rfl)
  obtain ⟨k4, k5⟩ := k3 (fun n => univ) (tendsto_const_nhds.congr fun n => probReal_univ.symm)
  obtain ⟨A, hA⟩ : ∃ A : ∀ n, Set (Conf (n+2)), A = fun n => {i | i ∈ (univ : Set (Conf (n+2))) ∧
      max |(B n).E i / (n+2 : ℕ) - e| |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ ε n} := ⟨_, rfl⟩
  have k5' : Tendsto (fun n => Real.log ((A n).ncard : ℝ) / ((n+2 : ℕ):ℝ)) atTop (𝓝 S) := by rw [hA]; exact k5
  have k4' : Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) := by rw [hA]; exact k4
  have hle : ∀ n, ((A n).ncard : ℝ) ≤ 2^(n+2) := fun n => by
    have h1 := Set.ncard_le_card (A n)
    have h2 : Nat.card (Conf (n+2)) = 2^(n+2) := by simp [Conf]
    rw [h2] at h1
    exact_mod_cast h1
  refine ⟨le_of_tendsto k5' (Eventually.of_forall fun n => ?_), fun hS' => ⟨A, k4', ?_⟩⟩
  · have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hL0, mul_comm, ← Real.log_pow]
    rcases Nat.eq_zero_or_pos (A n).ncard with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (by norm_num))
    · exact Real.log_le_log (by exact_mod_cast h) (hle n)
  · obtain ⟨δ, hδ⟩ : ∃ δ, δ = (Real.log 2 - S) / 2 := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_len hδ0 1)
        (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [k5'.eventually (gt_mem_nhds (show S < Real.log 2 - δ by rw [hδ]; linarith))] with n a1
    have hL0 : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hL0] at a1
    rw [div_le_iff₀ (by positivity), one_mul]
    rcases Nat.eq_zero_or_pos (A n).ncard with h | h
    · rw [h, Nat.cast_zero]; positivity
    · have h2 : (0:ℝ) < (A n).ncard := by exact_mod_cast h
      rw [← Real.exp_log h2]
      have h3 : Real.exp (-(δ * ((n+2 : ℕ):ℝ))) * 2^(n+2) = Real.exp ((Real.log 2 - δ) * ((n+2 : ℕ):ℝ)) := by
        rw [show (2:ℝ)^(n+2) = Real.exp (((n+2 : ℕ):ℝ) * Real.log 2) by rw [← Real.log_pow, Real.exp_log (by positivity)],
            ← Real.exp_add]
        congr 1; ring
      rw [h3]
      exact Real.exp_le_exp.2 a1.le

end Chain

#print axioms count_uniform
#print axioms slow_windows
#print axioms SectorLaw.count_slow
#print axioms mgf_limits
#print axioms Concentrated.count
#print axioms Concentrated.carrier
end XXZ.AnnalsGibbs.TBA.Chain
end
