import XXZ.PhaseFourPhysical
/-! The matrix product identity on a punctured neighbourhood
uses representatives with regular values at the central parameter. -/
noncomputable section
open Filter Polynomial Matrix Complex Finset
open scoped Topology
namespace XXZ.Step65.Physical
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det Ray Arithmetic
variable {n : ℕ} {α : ℂ} {a : ℝ}

variable {x : ℝ}
theorem regular_lines (hp : Pivots n α) (hx : (x:ℂ) = 2*cosh α) :
    ∃ O H w, AtReal n x α O H w ∧
      (∀ i j, AnalyticAt ℂ (fun z => w i z j) α) ∧
      (∀ i j, EvalAt α (Step61.Site.column H i α) (fun p => p.w j) (w i α j)) ∧
      (∀ i, site n (cosh α) (w i α) = X^(2*n)) ∧
      (∀ i, (B (w i α)).det ≠ 0) := by
  obtain ⟨O,H,w,hr⟩ := at_real n hx
  obtain ⟨U,hU⟩ := hp.coordinates
  obtain ⟨hf,hl⟩ := real_frame hr.physical hx
  choose f hf' ht he using fun i j => read_analytic (hl i) (hr.coordinates i j) (hU j)
  let b := fun i z j => f i j z
  have hb (i) : Coordinates α (Step61.Site.column H i) (b i) := ht i
  have hb' (i) (j) : EvalAt α (Step61.Site.column H i α) (fun p => p.w j) (b i α j) := he i j
  exact ⟨O,H,b,⟨hx,hr.physical,hb,eventually_all.mpr fun i => (hb i).site_eq (hl i),
      punctured hf hb⟩,hf',he,fun i => EvalAt.homogeneous (hb' i) (hl i).ne,
      fun i => EvalAt.unit (hb' i) (hl i).ne hp.sinh_ne⟩

end XXZ.Step65.Physical
end
