import XXZ.PhaseFourGAngleWindowSelection
import XXZ.PhaseFourGAngleWindowLog
import XXZ.PhaseFourGAngleScatteringIntegral

/-! Step 70, step70_det.md §§2,3,6. Keep the class counts and the
number b of unselected roots at each finite chain length. The input (15)
is only needed for one fixed target window at a time. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

abbrev WindowCounts (Ω : ℕ → Type*) :=
  ℕ → ℝ → ℝ → ∀ n, Ω n → ℕ → ℕ

def Occupation (α : ℝ) (count : WindowCounts Ω) : Prop :=
  ∀ k l M, 0 < k → 0 < l → l < M → OccupationAt α k l M (count k l M)

/-- After fixing the window and a deletion tolerance γ, the selected
roots comprise at least the assigned count minus γn. The subsequential
quantity β₀ in (15) is the limit of the actual fractions b/n. -/
def FixedWindowEstimate (α C : ℝ) (count : WindowCounts Ω) (f : ∀ n, Ω n → ℝ) : Prop :=
  ∀ k l M, 0 < k → 0 < l → l < M → ∀ γ : ℝ, 0 < γ →
  ∃ (b : ∀ n, Ω n → ℕ) (E : ∀ n, Finset (Ω n)),
    Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ ω, ω ∉ E n →
      (observedCount α k (count k l M n ω):ℝ) + b n ω ≤ n + γ*n) ∧
    ∀ m : ℕ → ℕ, StrictMono m → ∀ ω : ∀ i, Ω (m i), (∀ i, ω i ∉ E (m i)) →
      ∃ (v : ℕ → ℕ) (τ : ℕ → Measure ℝ), StrictMono v ∧
        (∀ j, τ j ≤ (ordinaryRow α j).positive) ∧
        Tendsto (fun i => (b (m (v i)) (ω (v i)):ℝ) / m (v i))
          atTop (𝓝 (1 - retainedMass (ordinaryRow α) τ)) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
          |f (m (v i)) (ω (v i)) - windowIntegral α (ordinaryRow α) τ| ≤
          C * detOmega (1 - retainedMass (ordinaryRow α) τ) + δ

variable {α C : ℝ} {count : WindowCounts Ω} {f : ∀ n, Ω n → ℝ}

theorem FixedWindowEstimate.subsequenceWindows (h : FixedWindowEstimate α C count f)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (ho : Occupation α count) :
    SubsequenceWindows α C f := by
  classical
  intro η hη
  have hd : 0 < η/4 := by positivity
  obtain ⟨k,l,M,hk,hl,hM,hm⟩ := targetMass_exists hα hi hd
  obtain ⟨F,hF,hc⟩ := (ho k l M hk hl hM).lower hd
  obtain ⟨b,E,hE,hb,hs⟩ := h k l M hk hl hM (η/4) hd
  refine ⟨fun n => E n ∪ F n,fraction_union_tendsto hE hF,?_⟩
  intro m hm' ω hω
  have hg (i : ℕ) : ω i ∉ E (m i) ∧ ω i ∉ F (m i) := by
    simpa only [Finset.mem_union,not_or] using hω i
  obtain ⟨v,τ,hv,hτ,ht,he⟩ := hs m hm' ω (fun i => (hg i).1)
  refine ⟨v,τ,hv,hτ,?_,he⟩
  have h0 : 0 ≤ 1-retainedMass (ordinaryRow α) τ :=
    ge_of_tendsto ht (Eventually.of_forall fun i => by positivity)
  rw [abs_of_nonneg h0]
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (show 3*(η/4) < η by linarith)
  have ht' := (hm'.comp hv).tendsto_atTop
  filter_upwards [ht'.eventually hb,ht'.eventually hc,
    ht'.eventually (eventually_gt_atTop 0)] with i hb' hc' hn
  simp only [Function.comp_apply] at hb' hc' hn
  have hp : 0 < (m (v i):ℝ) := Nat.cast_pos.mpr hn
  have h1 := hb' _ (hg (v i)).1
  have h2 := (lt_div_iff₀ hp).mp (hc' _ (hg (v i)).2)
  rw [div_le_iff₀ hp]
  linarith [mul_lt_mul_of_pos_right hm hp]

theorem FixedWindowEstimate.probability (h : FixedWindowEstimate α C count f)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (ho : Occupation α count)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => fraction (Finset.univ.filter
      (fun ω => ε ≤ |f n ω - detIntegral α (ordinaryRow α)|))) atTop (𝓝 0) :=
  (h.subsequenceWindows hα hi ho).probability hα hi hε

theorem determinant_rate_of_occupation [∀ n, Nonempty (Ω n)] (hα : α ∈ Ioo (0:ℝ) (1/2))
    (hi : Irrational α)
    (hI : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      scatteringIntegral p s = rationalDetValue p s)
    (rate : ℕ → ℝ) {B : ℝ} (h2 : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ B)
    (h3 : Tendsto (fun n => rate n - (-2*log (sin (π*α)) + branchMean (f n)))
      atTop (𝓝 0))
    (ho : Occupation α count) (h15 : FixedWindowEstimate α C count f) :
    Tendsto rate atTop (𝓝 (G α)) := by
  have hα' : α ∈ Ioo (0:ℝ) 1 := ⟨hα.1,by linarith [hα.2]⟩
  have hm := (h15.subsequenceWindows hα' hi ho).mean hα' hi h2
  have ht := h3.add (hm.const_add (-2*log (sin (π*α))))
  simpa only [zero_add,sub_add_cancel,detIntegral_G_of_scattering hα hi hI] using ht

end XXZ.Step70.Angles
