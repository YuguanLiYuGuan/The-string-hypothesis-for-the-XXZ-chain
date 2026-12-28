import XXZ.PhaseFourGAngleLineRectangle
import XXZ.PhaseFourGAngleWindowBranches

/-! Step 70, step70_assignment.md §§4–5, step70_det.md §2.
Pass from weak convergence of the lifted root measures and finite
estimates on component counts to occupation of each fixed window.
The estimates include losses when selecting actual strings. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

def RectangleBounds (ν : FiniteMeasure Cylinder) (l M : ℝ) (θ : CircleAngle) (r q : ℝ) : Prop :=
  (ν : Measure Cylinder).real (innerRectangle l M θ r) ≤ q ∧
    q ≤ (ν : Measure Cylinder).real (outerRectangle l M θ r)

/-- Normalized counts between the inner and outer rectangles, with
the difference equal to the selected count up to the component losses. -/
def RectangleAssignment (ν : ℕ → FiniteMeasure Cylinder) (l M : ℝ)
    (θ ψ : CircleAngle) (g : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
    ∃ x y : ℝ, RectangleBounds (ν n) l M θ r x ∧ RectangleBounds (ν n) l M ψ r y ∧
      |g n - (x-y)| < δ


variable {α l M : ℝ} {j : ℕ}

theorem RectangleAssignment.tendsto {ν : ℕ → FiniteMeasure Cylinder} {g : ℕ → ℝ}
    (h : RectangleAssignment ν l M (leftLine α j) (rightLine α j) g)
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hw : Tendsto ν atTop (𝓝 (irrationalMeasure hα hi))) :
    Tendsto g atTop (𝓝 (targetRow α l M j)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/3 := by positivity
  obtain ⟨r,hg,hl,hr⟩ := ((h _ hd).and
    ((rectangle_squeeze hα hi hw l M (leftLine α j) hd).and
      (rectangle_squeeze hα hi hw l M (rightLine α j) hd))).exists
  filter_upwards [hg,hl,hr] with n hn hl' hr'
  obtain ⟨x,y,hx,hy,hg'⟩ := hn
  rw [Real.dist_eq,← candidate_line_targetRow hα hi,abs_lt]
  have hx' := abs_lt.mp (hl' x hx.1 hx.2)
  have hy' := abs_lt.mp (hr' y hy.1 hy.2)
  have hd' := abs_lt.mp hg'
  constructor <;> linarith

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

theorem occupation_of_rectangles (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {ν : ∀ n, Ω n → FiniteMeasure Cylinder} {count : WindowCounts Ω}
    {E : ∀ n, Finset (Ω n)} (hE : Tendsto (fun n => fraction (E n)) atTop (𝓝 0))
    (hw : ∀ m : ℕ → ℕ, StrictMono m → ∀ ω : ∀ i, Ω (m i), (∀ i, ω i ∉ E (m i)) →
      Tendsto (fun i => ν (m i) (ω i)) atTop (𝓝 (irrationalMeasure hα hi)))
    (ha : ∀ k l M, 0 < k → 0 < l → l < M → ∀ j < k,
      ∀ m : ℕ → ℕ, StrictMono m → ∀ ω : ∀ i, Ω (m i), (∀ i, ω i ∉ E (m i)) →
        RectangleAssignment (fun i => ν (m i) (ω i)) l M (leftLine α j) (rightLine α j)
          (fun i => (count k l M (m i) (ω i) j : ℝ) / m i)) :
    Occupation α count := by
  intro k l M hk hl hM j hj ε hε
  refine ⟨E,hE,?_⟩
  by_contra! hn
  obtain ⟨m,hm,hu⟩ := extraction_of_frequently_atTop hn
  choose ω hω hbad using hu
  have ht := (ha k l M hk hl hM j hj m hm ω hω).tendsto hα hi (hw m hm ω hω)
  obtain ⟨i,hg⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [Real.dist_eq] at hg
  exact (hbad i).not_gt hg

end XXZ.Step70.Angles

