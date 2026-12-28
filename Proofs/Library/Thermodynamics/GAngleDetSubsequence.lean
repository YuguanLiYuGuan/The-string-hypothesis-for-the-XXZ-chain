import XXZ.PhaseFourGAngleDetRate

/-! Step 70 determinant §6. In (15) both the retained measures and the
unselected mass may depend on the subsequence. Only the size of the mass
loss must be made small before choosing that subsequence. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {α : ℝ}

/-- The window term and the error in (15) are uniformly close to the
full value and to zero whenever the missing mass is sufficiently small. -/
theorem remove_windows_uniform (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ τ : ℕ → Measure ℝ, (∀ j, τ j ≤ (ordinaryRow α j).positive) →
      |1 - retainedMass (ordinaryRow α) τ| < η →
      |windowIntegral α (ordinaryRow α) τ - detIntegral α (ordinaryRow α)| < ε ∧
      C * detOmega (1 - retainedMass (ordinaryRow α) τ) < ε := by
  let W := {τ : ℕ → Measure ℝ // ∀ j, τ j ≤ (ordinaryRow α j).positive}
  let β := fun τ : W => 1 - retainedMass (ordinaryRow α) τ.val
  let l := comap β (𝓝 0)
  have hb : Tendsto β l (𝓝 0) := tendsto_comap
  have hm : Tendsto (fun τ : W => retainedMass (ordinaryRow α) τ.val) l (𝓝 1) := by
    simpa only [β,sub_sub_cancel,sub_zero] using hb.const_sub 1
  have ht := remove_windows_of_retainedMass hα hi (τ:=fun τ : W => τ.val)
    (fun τ => τ.property) hm
  have hd : Tendsto (fun τ : W => C * detOmega (β τ)) l (𝓝 0) := by
    simpa only [Function.comp_apply,detOmega_zero,mul_zero] using
      ((detOmega_continuous.tendsto 0).comp hb).const_mul C
  have hu := (Metric.tendsto_nhds.mp ht ε hε).and (hd.eventually (gt_mem_nhds hε))
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp hu)
  refine ⟨η,hη,?_⟩
  intro τ hτ hβ
  have hx : dist (1 - retainedMass (ordinaryRow α) τ) 0 < η := by
    rwa [Real.dist_eq,sub_zero]
  simpa only [Real.dist_eq,β] using h hx ⟨τ,hτ⟩ rfl

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

/-- Input from (15) for a fixed window and subsequent subsequence extraction.
The finsets E contain the exceptional branches at each size. -/
def SubsequenceWindows (α C : ℝ) (f : ∀ n, Ω n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ E : ∀ n, Finset (Ω n),
    Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
    ∀ m : ℕ → ℕ, StrictMono m → ∀ k : ∀ i, Ω (m i), (∀ i, k i ∉ E (m i)) →
      ∃ (v : ℕ → ℕ) (τ : ℕ → Measure ℝ), StrictMono v ∧
        (∀ j, τ j ≤ (ordinaryRow α j).positive) ∧
        |1 - retainedMass (ordinaryRow α) τ| < η ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          |f (m (v i)) (k (v i)) - windowIntegral α (ordinaryRow α) τ| ≤
          C * detOmega (1 - retainedMass (ordinaryRow α) τ) + δ

variable {C : ℝ} {f : ∀ n, Ω n → ℝ}

theorem SubsequenceWindows.exceptional (h : SubsequenceWindows α C f)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ∀ n, Finset (Ω n), Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ k, k ∉ E n →
        |f n k - detIntegral α (ordinaryRow α)| < ε := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨η,hη,hu⟩ := remove_windows_uniform hα hi C hd
  obtain ⟨E,hE,hs⟩ := h η hη
  refine ⟨E,hE,?_⟩
  by_contra! hn
  obtain ⟨m,hm,hk⟩ := extraction_of_frequently_atTop hn
  choose k hke hkb using hk
  obtain ⟨v,τ,_,hτ,hb,ht⟩ := hs m hm k hke
  obtain ⟨ha,hc⟩ := hu τ hτ hb
  obtain ⟨i,hi'⟩ := (ht (ε/3) hd).exists
  have ht' := abs_sub_le (f (m (v i)) (k (v i))) (windowIntegral α (ordinaryRow α) τ)
    (detIntegral α (ordinaryRow α))
  linarith [hkb (v i)]

theorem SubsequenceWindows.probability (h : SubsequenceWindows α C f)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => fraction (Finset.univ.filter
      (fun k => ε ≤ |f n k - detIntegral α (ordinaryRow α)|))) atTop (𝓝 0) := by
  obtain ⟨E,hE,hs⟩ := h.exceptional hα hi hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun n => by unfold fraction; positivity) ?_
  filter_upwards [hs] with n hn
  have he : Finset.univ.filter (fun k => ε ≤ |f n k - detIntegral α (ordinaryRow α)|)
      ⊆ E n := by
    intro k hk
    by_contra hk'
    exact (not_lt.mpr (Finset.mem_filter.mp hk).2) (hn k hk')
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he))
    (Nat.cast_nonneg _)

variable [∀ n, Nonempty (Ω n)]

theorem SubsequenceWindows.mean (h : SubsequenceWindows α C f)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {B : ℝ} (h2 : ∀ᶠ n in atTop, ∀ k, |f n k| ≤ B) :
    Tendsto (fun n => branchMean (f n)) atTop (𝓝 (detIntegral α (ordinaryRow α))) := by
  refine branchMean_tendsto_windows f (A:=fun _ => detIntegral α (ordinaryRow α))
    (β:=fun _ => 0) (C:=0) tendsto_const_nhds tendsto_const_nhds h2 ?_
  intro _ δ hδ
  obtain ⟨E,hE,hs⟩ := h.exceptional hα hi hδ
  refine ⟨E,hE,?_⟩
  filter_upwards [hs] with n hn k hk
  simpa only [zero_mul,zero_add] using (hn k hk).le

theorem determinant_rate_of_subsequences (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (h21 : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      rationalRate p s = rationalDetValue p s)
    (rate : ℕ → ℝ) {B : ℝ} (h2 : ∀ᶠ n in atTop, ∀ k, |f n k| ≤ B)
    (h3 : Tendsto (fun n => rate n - (-2*log (sin (π*α)) + branchMean (f n)))
      atTop (𝓝 0))
    (h15 : SubsequenceWindows α C f) :
    Tendsto rate atTop (𝓝 (G α)) := by
  have hm := h15.mean ⟨hα.1,by linarith [hα.2]⟩ hi h2
  have ht := h3.add (hm.const_add (-2*log (sin (π*α))))
  simpa only [zero_add,sub_add_cancel,detIntegral_G_of_rational hα hi h21] using ht

end XXZ.Step70.Angles
