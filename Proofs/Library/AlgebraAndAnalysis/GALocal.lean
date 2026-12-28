import XXZ.Paper93BGASaturation

/-! Saturation over the holomorphic local ring, in the coordinate η.
The nonzero derivative of X at the point makes this a local parameter.
A fixed finite family of polynomials in Q,T suffices for every germ. -/
noncomputable section
open Polynomial Matrix Complex Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step61.Site Step65.Det Bethe Arithmetic.Axis
variable {n : ℕ} {α : ℂ}

theorem local_pivots (h : Pivots n α) : ∀ᶠ z in 𝓝 α, Pivots n z := by
  have hs (i : Fin n) : ∀ᶠ z in 𝓝 α, sinh (((i.val+1:ℕ):ℂ)*z) ≠ 0 :=
    (show ContinuousAt (fun z => sinh (((i.val+1:ℕ):ℂ)*z)) α by fun_prop).eventually_ne
      (h.nonzero _ (by omega) (by omega))
  filter_upwards [continuous_sinh.continuousAt.eventually_ne h.sinh_ne,
    eventually_all.mpr hs] with z hz hq
  refine ⟨hz,?_⟩
  rintro (_|k) hk hn
  · omega
  exact hq ⟨k,by omega⟩

theorem local_source (h : Pivots n α) (Q : Inputs n) :
    ∀ᶠ z in 𝓝 α, ∀ hz : Pivots n z, h.source Q z = hz.representation Q := by
  have ha := h.source_action Q
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (ha.2 i j).eventually_analyticAt] with z hz p
  exact (AtCenter.eq ⟨ha.1,hz⟩ (p.source_action Q))

set_option maxHeartbeats 650000 in
theorem local_saturation (h : Pivots n α) :
    ∃ Q : Word n → Inputs n,
    ∀ M : ℂ → FcMat n, Entry M α →
      (∀ᶠ z in 𝓝[≠] α, M z ∈ Algebra.adjoin ℂ
        (Set.range (inhomogeneousSectorTransfer (2*n) n z 0))) →
      ∃ c : ℂ → Word n → ℂ, (∀ i, AnalyticAt ℂ (fun z => c z i) α) ∧
        ∀ᶠ z in 𝓝 α, M z = ∑ i, c z i • h.source (Q i) z := by
  let p := Projection.actual n
  have hm (i) : p.member α i ∈ h.representation.range :=
    (image h p _).mpr (by
      unfold Projection.InBasis
      rw [p.coefficients]
      simp [Pi.single_apply,ite_smul])
  choose Q hQ using hm
  let B := fun z i => h.source (Q i) z
  let W := fun z => Matrix.of fun i j => p.coefficient z (B z j) i
  have hx : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) α := by fun_prop
  have ha : AnalyticAt ℂ W α := by
    apply matrix_analyticAt_of_entries
    exact fun i j => coord_analytic hx (p.forms i) (h.source_action (Q j)).2
  have h1 : W α = 1 := by
    ext i j
    change p.coefficient α (h.representation.toRingHom (Q j)) i = _
    rw [hQ,p.coefficients]
    simp [Pi.single_apply,Matrix.one_apply]
  have hu : IsUnit (W α) := by rw [h1];exact isUnit_one
  have hw : ∀ᶠ z in 𝓝 α, IsUnit (W z) :=
    ha.continuousAt.tendsto.eventually (show ∀ᶠ M in 𝓝 (W α), IsUnit M from
      Units.isOpen.mem_nhds hu)
  have hi : AnalyticAt ℂ (fun z => (W z)⁻¹) α := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜:=ℂ) hu.unit).comp_of_eq (f:=W) ha rfl
  refine ⟨Q,fun M hM hh => ?_⟩
  let c := fun z => (W z)⁻¹ *ᵥ p.coefficient z (M z)
  have hc (i) : AnalyticAt ℂ (fun z => c z i) α := by
    unfold c
    simp only [mulVec,dotProduct]
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hi).mul
      (coord_analytic hx (p.forms j) hM)
  refine ⟨c,hc,?_⟩
  have hB : ∀ᶠ z in 𝓝 α, ∀ i, p.InBasis z (B z i) := by
    filter_upwards [local_pivots h,eventually_all.mpr (fun i => local_source h (Q i))]
      with z hz hq i
    exact (image hz p _).mp ⟨Q i,(hq i hz).symm⟩
  have he : ∀ᶠ z in 𝓝[≠] α, p.InBasis z (M z) := by
    filter_upwards [hh,(local_pivots h).filter_mono nhdsWithin_le_nhds] with z hm hz
    rw [generators hz] at hm
    exact (image hz p _).mp hm
  have he' : ∀ᶠ z in 𝓝 α, p.InBasis z (M z) := by
    rw [eventually_nhdsWithin_iff] at he
    have hc' : ContinuousAt (fun z => ∑ i, p.coefficient z (M z) i • p.member z i) α := by
      apply AnalyticAt.continuousAt (𝕜 := ℂ)
      apply Finset.analyticAt_fun_sum
      intro i _
      have ht : AnalyticAt ℂ (fun z => p.member z i) α := matrix_analyticAt_of_entries
        (fun j k => (Step61.RealPoint.analytic (Step61.Fixed.Comparison.matrices p.basis i) _ j k).comp hx)
      exact (coord_analytic hx (p.forms i) hM).smul ht
    have he0 : p.InBasis α (M α) := by
      exact tendsto_nhds_unique_of_eventuallyEq
        (hc'.tendsto.mono_left nhdsWithin_le_nhds)
        ((matrix_analyticAt_of_entries hM).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_iff.mpr he)
    filter_upwards [he] with z hz
    by_cases eq : z = α
    · exact eq.symm ▸ he0
    exact hz eq
  filter_upwards [hw,hB,he',local_pivots h] with z hu hb hm hz
  have eq : W z *ᵥ c z = p.coefficient z (M z) := by
    unfold c
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu),one_mulVec]
  have hr : p.coefficient z (∑ i, c z i • B z i) = p.coefficient z (M z) := by
    funext i
    rw [p.coefficient_sum,←eq]
    rfl
  have ht : p.realize z (p.coefficient z (∑ i, c z i • B z i)) = ∑ i, c z i • B z i := by
    exact (image hz p _).mp (hz.representation.range.sum_mem fun i _ =>
      hz.representation.range.smul_mem ((image hz p _).mpr (hb i)) _)
  rw [hr] at ht
  exact (show p.realize z (p.coefficient z (M z)) = M z from hm).symm.trans ht

end XXZ.Paper93B.GA
