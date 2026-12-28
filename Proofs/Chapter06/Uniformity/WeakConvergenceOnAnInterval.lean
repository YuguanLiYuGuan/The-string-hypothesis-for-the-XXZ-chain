import AFQPrefix
/-! The two measures of 6.3(3) on a fixed interval in the regular region. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
 {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ} {a b : ℝ}

theorem position_diff (μ : FiniteMeasure ℝ) {x y : ℝ} (h : x ≤ y) :
    (μ (Ioc x y) : ℝ) = (μ (Iic y) : ℝ) - (μ (Iic x) : ℝ) := by
  have he : Ioc x y = Iic y \ Iic x := by
    ext z
    simp only [Set.mem_sdiff,mem_Iic,mem_Ioc,not_le,and_comm]
  rw [he]
  exact measureReal_sdiff (μ := (μ : Measure ℝ)) (Iic_subset_Iic.mpr h) measurableSet_Iic

theorem HasDensity.weak_positions (h : HasDensity R P e A T)
    (hab : a ≤ b) (hk : Icc a b ⊆ R.inner e) (hi : IntegrableOn T (Ioc a b))
    (hp : 0 ≤ᵐ[volume.restrict (Ioc a b)] T) :
    Tendsto (positionMeasure e A a b) (Raw.likely P) (𝓝 (target T a b hi hp)) := by
  apply weak_any_filter
  · rw [← NNReal.tendsto_coe]
    have hv : ((target T a b hi hp).mass:ℝ) = ∫ x in Ioc a b, T x := by
      simpa only [FiniteMeasure.mass,univ_inter] using target_apply hi hp MeasurableSet.univ
    rw [hv]
    apply (h.subcount hk le_rfl).congr'
    filter_upwards [h.finite hab hk] with p hq
    exact (counting_mass hq (show 0 < ((e.r*(p.1+2):ℕ):ℝ) by
      cases e <;> simp only [Bdry.r] <;> positivity)).symm
  intro x y
  rcases le_total x y with hxy|hxy
  · rw [← NNReal.tendsto_coe,position_diff _ hxy]
    exact ((h.prefix hab hk hi hp y).sub (h.prefix hab hk hi hp x)).congr
      fun i => (position_diff _ hxy).symm
  · simp only [Ioc_eq_empty_of_le hxy]
    simp
    exact tendsto_const_nhds

theorem HasDensity.interval_tests (h : HasDensity R P e A T)
    (hab : a ≤ b) (hk : Icc a b ⊆ R.inner e) (hi : IntegrableOn T (Ioc a b))
    (hp : 0 ≤ᵐ[volume.restrict (Ioc a b)] T) (U : Set (FiniteMeasure ℝ))
    (hU : U ∈ 𝓝 (target T a b hi hp)) :
    Tendsto (fun n => P n {ω | ¬ ((A n ω ∩ Icc a b).Finite ∧
      positionMeasure e A a b ⟨n,ω⟩ ∈ U)}) atTop (𝓝 0) :=
  (h.finite hab hk).and ((h.weak_positions hab hk hi hp).eventually hU)

#print axioms HasDensity.weak_positions
#print axioms HasDensity.interval_tests
end XXZ.AnnalsGibbs.TBA.Bridge.Six
