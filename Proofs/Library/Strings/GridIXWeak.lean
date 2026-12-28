import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Set.Card

/-! A finite measure version of the π-system criterion. Half-open
intervals suffice, together with convergence of the total mass. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


theorem finite_weak {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hm : Tendsto (fun i => (μ i).mass) atTop (𝓝 ν.mass))
    (h : ∀ x y : ℝ, x < y → Tendsto (fun i => μ i (Ioc x y)) atTop (𝓝 (ν (Ioc x y)))) :
    Tendsto μ atTop (𝓝 ν) := by
  by_cases hz : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hp := (ν.mass_ne_zero_iff).mpr hz
  have ht := hm.eventually (eventually_ne_nhds hp)
  refine (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp ⟨?_,hm⟩
  apply (isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨x,y,_,rfl⟩
    exact measurableSet_Ioc
  · intro V ho x hx
    obtain ⟨a,d,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨b,hb,hd⟩ := exists_between hx'.2
    refine ⟨Ioc a b,⟨a,b,hx'.1.trans hb,rfl⟩,Ioc_mem_nhds hx'.1 hb,?_⟩
    exact fun y hy => hsub ⟨hy.1,hy.2.trans_lt hd⟩
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [ν.normalize_eq_of_ne_zero hz]
  apply ((hm.inv₀ hp).mul (h x y hxy)).congr'
  filter_upwards [ht] with i hi
  exact ((μ i).normalize_eq_of_ne_zero ((μ i).mass_ne_zero_iff.mp hi) _).symm

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {S : Set X} {n : ℝ}

/-- Outside the finite case set the measure to zero. In applications
the grid is proved finite for every sufficiently large n. -/
def counting (S : Set X) (n : ℝ) : FiniteMeasure X :=
  if hs : S.Finite then
    ⟨ENNReal.ofReal (n⁻¹) • Measure.count.restrict S,by
      constructor
      rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Measure.count_apply_finite _ hs]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)⟩
  else 0

theorem counting_measure (hs : S.Finite) (n : ℝ) :
    (counting S n : Measure X) = ENNReal.ofReal (n⁻¹) • Measure.count.restrict S := by
  simp [counting,hs]

theorem counting_apply (hs : S.Finite) (hn : 0 < n) (A : Set X) :
    (counting S n A : ℝ) = ((A ∩ S).ncard:ℝ) / n := by
  have ht : (A ∩ S).Finite := hs.subset inter_subset_right
  change (counting S n : Measure X).real A = _
  rw [counting_measure hs,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hn.le),measureReal_restrict_apply' hs.measurableSet,
    measureReal_def,Measure.count_apply_finite _ ht,ENNReal.toReal_natCast,
    ncard_eq_toFinset_card _ ht,div_eq_inv_mul]

theorem counting_mass (hs : S.Finite) (hn : 0 < n) :
    ((counting S n).mass:ℝ) = (S.ncard:ℝ) / n := by
  simpa only [FiniteMeasure.mass,univ_inter] using counting_apply hs hn univ

theorem counting_ae (hs : S.Finite) (n : ℝ) :
    ∀ᵐ x ∂(counting S n : Measure X), x ∈ S := by
  rw [counting_measure hs]
  exact Measure.ae_smul_measure (ae_restrict_mem hs.measurableSet) _

#print axioms XXZ.StringsIX.GridIX.finite_weak
#print axioms XXZ.StringsIX.GridIX.counting_measure
#print axioms XXZ.StringsIX.GridIX.counting_apply
#print axioms XXZ.StringsIX.GridIX.counting_mass
#print axioms XXZ.StringsIX.GridIX.counting_ae
end XXZ.StringsIX.GridIX
end
