import Mathlib
import XXZ.Step36Germ
import XXZ.Step36Infinity

/-! Step 36, general part 10. The crossing count (♣) of `axis_route.md`, section 5.

For a pencil `A + tB` with analytic root families at every real point, let `ω` be a root family
of the reversed pencil `B + sA` at `s = 0`, so that `ω_i(0)` are the eigenvalues of `B`. If the
level `s` is not an eigenvalue of `B` and the number of branch slopes equal to `s` over any finite
set of real points is at most `T`, then

  `2 #{i : s < ω_i(0)} ≤ 2 #{i : s ≤ μ_i'(0)} + T`

for any root family `μ` at `0`. A branch whose slope exceeds `s` far out on a half-axis either
has slope at least `s` at `0` or takes the slope `s` in between (intermediate value theorem for
one global family on a compact interval).

Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- A root family of `B + sA` at `σ ≠ 0` gives the root family `t ω_i(1/t)` of `A + tB` at
`1/σ`. -/
theorem RealFamily.inversion {ω : ι → ℝ → ℝ} {σ : ℝ} (hσ : σ ≠ 0) (hω : RealFamily B A σ ω) :
    RealFamily A B σ⁻¹ (fun i t => t * ω i t⁻¹) := by
  have hσ' : σ⁻¹ ≠ 0 := inv_ne_zero hσ
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun t : ℝ => t⁻¹) σ⁻¹ := analyticAt_inv hσ'
    have h2 : AnalyticAt ℝ (ω i) (σ⁻¹)⁻¹ := by
      rw [inv_inv]
      exact hω.analytic i
    exact analyticAt_id.mul (h2.comp h1)
  · have hne : ∀ᶠ t : ℝ in 𝓝 σ⁻¹, t ≠ 0 := isOpen_ne.mem_nhds hσ'
    have hr : ∀ᶠ t : ℝ in 𝓝 σ⁻¹,
        (B + ((t⁻¹ : ℝ) : ℂ) • A).charpoly = ∏ i, (X - C ((ω i t⁻¹ : ℝ) : ℂ)) := by
      have h : ∀ᶠ r : ℝ in 𝓝 (σ⁻¹)⁻¹,
          (B + ((r : ℝ) : ℂ) • A).charpoly = ∏ i, (X - C ((ω i r : ℝ) : ℂ)) := by
        rw [inv_inv]
        exact hω.roots
      exact (continuousAt_inv₀ hσ').eventually h
    filter_upwards [hne, hr] with t ht hrt
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have h1 := charpoly_smul_of_family ht' hrt
    have h2 : (t:ℂ) • (B + ((t⁻¹ : ℝ) : ℂ) • A) = A + (t:ℂ) • B := by
      rw [smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht', one_smul, add_comm]
    rw [h2] at h1
    rw [h1]
    refine prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul]

/-- The slope of the branch `t ω_i(1/t)` at `t = 1/σ`. -/
theorem deriv_inversion (ω : ι → ℝ → ℝ) (i : ι) {σ : ℝ} (hσ : σ ≠ 0)
    (hd : DifferentiableAt ℝ (ω i) σ) :
    deriv (fun t : ℝ => t * ω i t⁻¹) σ⁻¹ = infSlope ω i σ := by
  have ht₁ : σ⁻¹ ≠ 0 := inv_ne_zero hσ
  have hinv : (σ⁻¹)⁻¹ = σ := inv_inv σ
  have hω' : HasDerivAt (ω i) (deriv (ω i) σ) (σ⁻¹)⁻¹ := by
    rw [hinv]
    exact hd.hasDerivAt
  have hcomp := HasDerivAt.comp σ⁻¹ hω' (hasDerivAt_inv ht₁)
  have hmul : HasDerivAt (fun y : ℝ => y * ω i y⁻¹)
      (1 * ω i (σ⁻¹)⁻¹ + σ⁻¹ * (deriv (ω i) σ * -((σ⁻¹) ^ 2)⁻¹)) σ⁻¹ :=
    (hasDerivAt_id σ⁻¹).mul hcomp
  have hval : 1 * ω i (σ⁻¹)⁻¹ + σ⁻¹ * (deriv (ω i) σ * -((σ⁻¹) ^ 2)⁻¹) = infSlope ω i σ := by
    rw [hinv, infSlope]
    field_simp
    ring
  exact (hmul.congr_deriv hval).deriv

/-- **The crossing count.** -/
theorem crossing_count (hloc : ∀ t : ℝ, ∃ μ : ι → ℝ → ℝ, RealFamily A B t μ)
    {ω : ι → ℝ → ℝ} (hω : RealFamily B A 0 ω) {μ₀ : ι → ℝ → ℝ} (hμ₀ : RealFamily A B 0 μ₀)
    (s : ℝ) (hs : ∀ i, ω i 0 ≠ s) (T : ℕ)
    (hT : ∀ (S : Finset ℝ) (E : ι → ℝ → ℝ), (∀ t ∈ S, RealFamily A B t E) →
      ∑ t ∈ S, (univ.filter fun i => deriv (E i) t = s).card ≤ T) :
    2 * (univ.filter fun i => s < ω i 0).card ≤
      2 * (univ.filter fun i => s ≤ deriv (μ₀ i) 0).card + T := by
  classical
  -- close to infinity every slope is on the same side of the level as its limit
  have hside : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ i, (s < infSlope ω i σ ↔ s < ω i 0) := by
    refine eventually_all.mpr fun i => ?_
    have hc := infSlope_continuousAt hω i
    rcases lt_or_gt_of_ne (hs i) with h | h
    · have h' : ∀ᶠ σ in 𝓝 (0:ℝ), infSlope ω i σ < s :=
        hc.eventually_lt continuousAt_const (by simpa using h)
      filter_upwards [h'] with σ hσ
      exact ⟨fun h'' => absurd h'' (not_lt.mpr hσ.le), fun h'' => absurd h'' (not_lt.mpr h.le)⟩
    · have h' : ∀ᶠ σ in 𝓝 (0:ℝ), s < infSlope ω i σ :=
        continuousAt_const.eventually_lt hc (by simpa using h)
      filter_upwards [h'] with σ hσ
      exact ⟨fun _ => h, fun _ => hσ⟩
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff_ball.mp (hω.eventually.and hside)
  have hε2 : 0 < ε / 2 := by positivity
  have hp := hgood (ε / 2) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε2]
    linarith)
  have hm := hgood (-(ε / 2)) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε2]
    linarith)
  have hZp : 0 < (ε / 2)⁻¹ := inv_pos.mpr hε2
  have hZm : (-(ε / 2))⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  -- one family on the compact interval between the two far points
  obtain ⟨E, hE⟩ := exists_family_Icc hloc (a := (-(ε / 2))⁻¹) (b := (ε / 2)⁻¹) (by linarith)
  -- the slopes at a far point
  have hend : ∀ {σ : ℝ}, σ ≠ 0 → RealFamily B A σ ω →
      (∀ i, (s < infSlope ω i σ ↔ s < ω i 0)) → RealFamily A B σ⁻¹ E →
      (univ.filter fun i => s < deriv (E i) σ⁻¹).card = (univ.filter fun i => s < ω i 0).card := by
    intro σ hσ0 h1 h2 h3
    obtain ⟨π, hπ⟩ := h3.deriv_perm (h1.inversion hσ0)
    have h4 : ∀ i, (s < deriv (E i) σ⁻¹ ↔ s < ω (π i) 0) := by
      intro i
      rw [(hπ i).2, deriv_inversion ω (π i) hσ0 (h1.analytic (π i)).differentiableAt, h2 (π i)]
    rw [← card_filter_perm π (fun k => s < ω k 0)]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => h4 i)
  have hcardp := hend hε2.ne' hp.1 hp.2 (hE _ ⟨by linarith, le_rfl⟩)
  have hcardm := hend (neg_ne_zero.mpr hε2.ne') hm.1 hm.2 (hE _ ⟨le_rfl, by linarith⟩)
  -- the slopes at 0
  obtain ⟨π₀, hπ₀⟩ := (hE 0 ⟨hZm.le, hZp.le⟩).deriv_perm hμ₀
  have hzero : (univ.filter fun i => s ≤ deriv (E i) 0).card =
      (univ.filter fun i => s ≤ deriv (μ₀ i) 0).card := by
    rw [← card_filter_perm π₀ (fun k => s ≤ deriv (μ₀ k) 0)]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by rw [(hπ₀ i).2])
  -- the slopes are continuous on the interval
  have hcont : ∀ i, ContinuousOn (fun t => deriv (E i) t)
      (Set.Icc (-(ε / 2))⁻¹ (ε / 2)⁻¹) := fun i t ht =>
    ((hE t ht).analytic i).deriv.continuousAt.continuousWithinAt
  -- crossing points
  have hright : ∀ i, s < deriv (E i) (ε / 2)⁻¹ ∧ deriv (E i) 0 < s →
      ∃ t, (0 < t ∧ t < (ε / 2)⁻¹) ∧ deriv (E i) t = s := by
    rintro i ⟨h1, h2⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Ioo hZp.le
      ((hcont i).mono (Set.Icc_subset_Icc hZm.le le_rfl)) ⟨h2, h1⟩
    exact ⟨t, ht, hts⟩
  have hleft : ∀ i, s < deriv (E i) (-(ε / 2))⁻¹ ∧ deriv (E i) 0 < s →
      ∃ t, ((-(ε / 2))⁻¹ < t ∧ t < 0) ∧ deriv (E i) t = s := by
    rintro i ⟨h1, h2⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Ioo' hZm.le
      ((hcont i).mono (Set.Icc_subset_Icc le_rfl hZp.le)) ⟨h2, h1⟩
    exact ⟨t, ht, hts⟩
  choose! τp hτp using hright
  choose! τm hτm using hleft
  let Jp : Finset ι := univ.filter fun i => s < deriv (E i) (ε / 2)⁻¹ ∧ deriv (E i) 0 < s
  let Jm : Finset ι := univ.filter fun i => s < deriv (E i) (-(ε / 2))⁻¹ ∧ deriv (E i) 0 < s
  have hSp : ∀ t ∈ Jp.image τp, 0 < t ∧ t < (ε / 2)⁻¹ := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (hτp i (mem_filter.mp hi).2).1
  have hSm : ∀ t ∈ Jm.image τm, (-(ε / 2))⁻¹ < t ∧ t < 0 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (hτm i (mem_filter.mp hi).2).1
  have hdisj : Disjoint (Jp.image τp) (Jm.image τm) :=
    Finset.disjoint_left.mpr fun t h1 h2 =>
      absurd (hSp t h1).1 (not_lt.mpr (hSm t h2).2.le)
  have hJp : Jp.card ≤ ∑ t ∈ Jp.image τp, (univ.filter fun i => deriv (E i) t = s).card := by
    rw [Finset.card_eq_sum_card_image τp Jp]
    refine Finset.sum_le_sum fun t _ => Finset.card_le_card fun i hi => ?_
    obtain ⟨hiJ, rfl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (hτp i (mem_filter.mp hiJ).2).2⟩
  have hJm : Jm.card ≤ ∑ t ∈ Jm.image τm, (univ.filter fun i => deriv (E i) t = s).card := by
    rw [Finset.card_eq_sum_card_image τm Jm]
    refine Finset.sum_le_sum fun t _ => Finset.card_le_card fun i hi => ?_
    obtain ⟨hiJ, rfl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (hτm i (mem_filter.mp hiJ).2).2⟩
  have htot := hT (Jp.image τp ∪ Jm.image τm) E (fun t ht => by
    rcases mem_union.mp ht with h | h
    · exact hE t ⟨by linarith [(hSp t h).1], (hSp t h).2.le⟩
    · exact hE t ⟨(hSm t h).1.le, by linarith [(hSm t h).2]⟩)
  rw [Finset.sum_union hdisj] at htot
  -- a branch above the level at a far point is above it at 0 or crosses it
  have hsplit : ∀ Z : ℝ, (univ.filter fun i => s < deriv (E i) Z).card ≤
      (univ.filter fun i => s ≤ deriv (E i) 0).card +
        (univ.filter fun i => s < deriv (E i) Z ∧ deriv (E i) 0 < s).card := by
    intro Z
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
    have h := (mem_filter.mp hi).2
    by_cases h0 : s ≤ deriv (E i) 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, not_le.mp h0⟩)
  have h1 : (univ.filter fun i => s < ω i 0).card ≤
      (univ.filter fun i => s ≤ deriv (μ₀ i) 0).card + Jp.card := by
    rw [← hcardp, ← hzero]
    exact hsplit _
  have h2 : (univ.filter fun i => s < ω i 0).card ≤
      (univ.filter fun i => s ≤ deriv (μ₀ i) 0).card + Jm.card := by
    rw [← hcardm, ← hzero]
    exact hsplit _
  omega

end XXZ.Pencil
