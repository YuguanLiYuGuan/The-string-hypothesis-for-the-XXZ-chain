import XXZ.PhaseFourGAngleCylinder

/-! Step 70 §5.2. For the uniqueness argument it is enough to know invariance of the
difference on Borel subsets of single angular lines under one irrational rotation. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace XXZ.Step70.Angles

abbrev Direction := AddCircle (2*π)
def stepRotation (α : ℝ) : Direction := ((2*π*α : ℝ) : Direction)
def line (S : Set ℝ) (θ : Direction) : Set Cylinder := S ×ˢ {θ}

def LineInvariant (α : ℝ) (μ ν : Measure Cylinder) : Prop :=
  ∀ S : Set ℝ, MeasurableSet S → ∀ θ : Direction,
    μ.real (line S (θ + stepRotation α)) - ν.real (line S (θ + stepRotation α)) =
      μ.real (line S θ) - ν.real (line S θ)

variable {α : ℝ} {μ ν : Measure Cylinder}

theorem injective_orbit (hi : Irrational α) :
    Function.Injective (fun n : ℕ => n • stepRotation α) := by
  let : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
  rw [injective_nsmul_iff_not_isOfFinAddOrder,stepRotation,
    AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q h
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h
  exact hi ⟨q,h⟩

theorem line_eq_of_invariant [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hi : Irrational α)
    (hr : LineInvariant α μ ν) (S : Set ℝ) (hS : MeasurableSet S) (θ : Direction) :
    μ (line S θ) = ν (line S θ) := by
  let f (n : ℕ) := line S (θ + n • stepRotation α)
  have hm (i : ℕ) : MeasurableSet (f i) := hS.prod (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (injective_orbit hi ?_)
    exact add_left_cancel ((mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hy.2))
  have ht := ((summable_measure_toReal (μ:=μ) hm hd).sub
    (summable_measure_toReal (μ:=ν) hm hd)).tendsto_atTop_zero
  have hc (n : ℕ) : μ.real (f n) - ν.real (f n) = μ.real (line S θ) - ν.real (line S θ) := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      unfold f
      rw [succ_nsmul,← add_assoc,hr S hS]
      exact ih
  have hl : Tendsto (fun n : ℕ => μ.real (f n) - ν.real (f n)) atTop
      (𝓝 (μ.real (line S θ) - ν.real (line S θ))) := by
    simp_rw [hc]
    exact tendsto_const_nhds
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (sub_eq_zero.mp (tendsto_nhds_unique hl ht))

theorem le_of_line_eq {T : Set Direction} (hc : T.Countable)
    (hn : ν (Prod.snd ⁻¹' T)ᶜ = 0)
    (heq : ∀ S : Set ℝ, MeasurableSet S → ∀ θ : Direction, μ (line S θ) = ν (line S θ)) :
    ν ≤ μ := by
  refine Measure.le_iff.mpr fun E hE => ?_
  let : Countable T := hc.to_subtype
  let f (θ : T) : Set Cylinder := E ∩ Prod.snd ⁻¹' {(θ : Direction)}
  have hm (θ : T) : MeasurableSet (f θ) :=
    hE.inter ((measurableSet_singleton _).preimage measurable_snd)
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (Subtype.ext ?_)
    exact (mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hy.2)
  have hs : E ∩ (Prod.snd ⁻¹' T) = ⋃ θ : T, f θ := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx => ⟨⟨x.2,hx.2⟩,hx.1,rfl⟩,?_⟩
    rintro ⟨θ,hx,hy⟩
    refine ⟨hx,?_⟩
    change x.2 ∈ T
    rw [show x.2 = (θ : Direction) from hy]
    exact θ.property
  have hh (θ : T) : ν (f θ) = μ (f θ) := by
    let S := (fun x : ℝ => (x,(θ : Direction))) ⁻¹' E
    have hhS : MeasurableSet S := hE.preimage (by fun_prop)
    have he : f θ = line S θ := by
      ext ⟨x,y⟩
      by_cases h : y = θ
      · subst y
        simp [f,line,S]
      · simp [f,line,S,h]
    rw [he,heq S hhS]
  have hae : ∀ᵐ x ∂ν, x ∈ Prod.snd ⁻¹' T := ae_iff.mpr hn
  have hcongr : E =ᵐ[ν] E ∩ (Prod.snd ⁻¹' T) := by
    filter_upwards [hae] with x hx
    simp [hx]
  rw [measure_congr hcongr,hs,measure_iUnion hd hm,tsum_congr hh,← measure_iUnion hd hm,← hs]
  exact measure_mono inter_subset_left

theorem candidate_unique (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hμ : μ univ ≤ 2) (hr : LineInvariant α μ (candidate α)) :
    μ = candidate α := by
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt (by norm_num)⟩
  let := candidate_finite hα hi
  have hle := le_of_line_eq (memberAngles_countable α) (candidate_concentrated α)
    (line_eq_of_invariant hi hr)
  exact (Measure.eq_of_le_of_measure_univ_eq hle
    (le_antisymm (hle univ) (hμ.trans_eq (candidate_univ hα hi).symm))).symm

end XXZ.Step70.Angles
