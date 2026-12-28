import XXZ.ArithmeticAtoms
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! Persistence of each atomic mass along the chosen subsequence (§5). -/
variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.subseq (d : RootLimit P μ) {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop) :
    RootLimit (P ∘ φ) μ := by
  refine ⟨fun n => d.positive (φ n), ?_, d.small.comp ht, d.weak.comp ht⟩
  obtain ⟨R,hR,h⟩ := d.radiusBound
  exact ⟨R,hR,fun n => h (φ n)⟩

theorem RootLimit.diagonal_tendsto (d : RootLimit P μ) :
    Tendsto (fun n => (pairMeasure (rootLaw (P n) (d.positive n))).real diagonal)
      atTop (𝓝 ((pairMeasure μ).real diagonal)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    by_contra hn
    have hf := not_eventually.mp (by simpa using hn :
      ¬∀ᶠ n in atTop, b < (pairMeasure (rootLaw (P n) (d.positive n))).real diagonal)
    obtain ⟨φ,hφ,hb'⟩ := exists_seq_forall_of_frequently hf
    apply hb.not_ge
    apply (d.subseq hφ).diagonal_le
    intro ε he
    exact Eventually.of_forall (fun n => (le_of_not_gt (hb' n)).trans (le_add_of_nonneg_right he.le))
  · intro b hb
    filter_upwards [d.closed_bound closed_diagonal (half_pos (sub_pos.mpr hb))] with n hn
    linarith

private theorem pair_point (ν : ProbabilityMeasure ℂ) (z : ℂ) :
    (pairMeasure ν).real {(z,z)} = (ν : Measure ℂ).real {z} ^ 2 := by
  rw [Measure.real_def, pairMeasure, ← Set.singleton_prod_singleton,
      Measure.prod_prod, ENNReal.toReal_mul, pow_two, Measure.real_def]

theorem RootLimit.point_pair_tendsto (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n)) (z : ℂ) :
    Tendsto (fun n => (pairMeasure (rootLaw (P n) (d.positive n))).real {(z,z)})
      atTop (𝓝 ((pairMeasure μ).real {(z,z)})) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    let ε := ((pairMeasure μ).real {(z,z)} - b)/4
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨S,hs,_,hh⟩ := d.heavy hr he
    let T := diag (S \ {2*z})
    have hT : IsClosed T := diag_closed hs.sdiff.isClosed
    have hd : Disjoint T {(z,z)} := by
      rw [Set.disjoint_singleton_right]
      exact fun h => h.2.2 rfl
    have hsub : T ∪ {(z,z)} ⊆ diagonal := by
      rintro y (hy|hy)
      · exact hy.1
      · cases Set.mem_singleton_iff.mp hy
        rfl
    have hu := measureReal_mono (μ := pairMeasure μ) hsub
    rw [measureReal_union hd (measurableSet_singleton _)] at hu
    have hsub' : diag S ⊆ T ∪ {(z,z)} := by
      rintro ⟨x,y⟩ ⟨hxy,hx⟩
      change x = y at hxy
      subst y
      by_cases h : x = z
      · exact Or.inr (by subst x; rfl)
      · exact Or.inl ⟨rfl, hx, fun e => h (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e)⟩
    have eq : diag Set.univ = diagonal := by ext p; simp [diag,diagonal]
    filter_upwards [hh, d.closed_bound hT he,
      d.diagonal_tendsto.eventually_const_lt (sub_lt_self _ he)] with n hn ht hl
    let ν := pairMeasure (rootLaw (P n) (d.positive n))
    have ha := (measureReal_mono (μ := ν) hsub').trans (measureReal_union_le _ _)
    change ν.real (diag Set.univ) ≤ ν.real (diag S) + ε at hn
    rw [eq] at hn
    change ν.real T ≤ _ at ht
    change _ < ν.real diagonal at hl
    change b < ν.real {(z,z)}
    have heq : 4 * ε = (pairMeasure μ).real {(z,z)} - b := by unfold ε; ring
    linarith
  · intro b hb
    filter_upwards [d.closed_bound (S := {(z,z)}) isClosed_singleton (half_pos (sub_pos.mpr hb))] with n hn
    linarith

/-- Positive mass forces positive relative multiplicity at the same point. -/
theorem RootLimit.relative_multiplicity (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    (z : ℂ) :
    Tendsto (fun n => ((polyC (P n)).rootMultiplicity (2*z) : ℝ) / (P n).natDegree)
      atTop (𝓝 ((μ : Measure ℂ).real {z})) := by
  have ht := (d.point_pair_tendsto hr z).sqrt
  simp only [pair_point, Real.sqrt_sq measureReal_nonneg] at ht
  simp only [rootLaw_point] at ht
  exact ht

end XXZ.Arithmetic

