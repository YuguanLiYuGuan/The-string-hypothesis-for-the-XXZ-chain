import XXZ.PhaseThreePrimitiveExtract

/-! A common subsequence for the finitely many coefficients in Step 26 §3.
The index α may contain both the column label and the selected row.
Below and at the top the supplied limits are preserved. Above the top
only boundedness is required, so the limits there are unspecified. -/

noncomputable section
open Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {α : Type*} [Fintype α] {n : ℕ}

theorem subseq_finite (x : ℕ → α → ℂ)
    (h : ∀ a, ∃ C : ℝ, ∀ᶠ i in atTop, ‖x i a‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (y : α → ℂ), StrictMono φ ∧
      ∀ a, Tendsto (fun i => x (φ i) a) atTop (𝓝 (y a)) := by
  choose C hC using h
  let S := Set.univ.pi fun a => Metric.closedBall (0:ℂ) (C a)
  have hs : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hx : ∀ᶠ i in atTop, x i ∈ S := by
    filter_upwards [eventually_all.mpr hC] with i hi
    intro a _
    simpa only [Metric.mem_closedBall,dist_zero_right] using hi a
  obtain ⟨y,_,φ,hφ,ht⟩ := hs.tendsto_subseq' hx.frequently
  exact ⟨φ,y,hφ,tendsto_pi_nhds.mp ht⟩

/-- The exponent is kept as an integer power to match the column weighting. -/
theorem test_subseq (p : ℕ → α → Line n) (j J H : α → ℕ) (D : α → List Factor)
    (B : α → Polynomial ℂ)
    (hH : ∀ a, J a < j a → H a = 0)
    (hl : ∀ a, j a ≤ J a → ∀ k : Fin (4*(2*n)+1),
      Tendsto (fun i => (p i a).q ^ (-(H a : ℤ)) * test (p i a) (j a) (D a) k)
        atTop (𝓝 (shifted (B a) (H a) ((k:ℤ)-↑(2*n)))))
    (hb : ∀ a, J a < j a → ∀ k : Fin (4*(2*n)+1),
      ∃ C : ℝ, ∀ᶠ i in atTop, ‖test (p i a) (j a) (D a) k‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (V : α → Fin (4*(2*n)+1) → ℂ), StrictMono φ ∧
      (∀ a, j a ≤ J a → ∀ k, V a k = shifted (B a) (H a) ((k:ℤ)-↑(2*n))) ∧
      ∀ a k, Tendsto (fun i => (p (φ i) a).q ^ (-(H a : ℤ)) *
        test (p (φ i) a) (j a) (D a) k) atTop (𝓝 (V a k)) := by
  let x (i : ℕ) (r : α × Fin (4*(2*n)+1)) :=
    (p i r.1).q ^ (-(H r.1 : ℤ)) * test (p i r.1) (j r.1) (D r.1) r.2
  have hx : ∀ r, ∃ C : ℝ, ∀ᶠ i in atTop, ‖x i r‖ ≤ C := by
    rintro ⟨a,k⟩
    rcases le_or_gt (j a) (J a) with h | h
    · exact ⟨_, ((hl a h k).norm.eventually (ge_mem_nhds (lt_add_one _)))⟩
    simpa [x,hH a h] using hb a h k
  obtain ⟨φ,y,hφ,hy⟩ := subseq_finite x hx
  refine ⟨φ,fun a k => y (a,k),hφ,?_,fun a k => hy (a,k)⟩
  intro a h k
  exact tendsto_nhds_unique (hy (a,k)) ((hl a h k).comp hφ.tendsto_atTop)

end XXZ.Step61.Fixed.Comparison.Fused
