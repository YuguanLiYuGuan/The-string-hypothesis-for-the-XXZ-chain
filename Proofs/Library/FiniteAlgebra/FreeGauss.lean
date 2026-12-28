import XXZ.PhaseThreeFreeProduct

/-! Step 60, free point §5. Work in integral-basis coordinates, so
that Gauss's lemma can be used over ℤ without any principality
hypothesis on the ring of integers of the field. -/
noncomputable section
open Polynomial Finset NumberField Module
namespace XXZ.Step60.Free
open Arithmetic Step37

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

private def coordPoly (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (g : K[X]) : ℚ[X] :=
  ∑ j ∈ g.support, monomial j ((integralBasis K).repr (g.coeff j) i)

private theorem coeff_coordPoly (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (g : K[X]) (k : ℕ) :
    (coordPoly i g).coeff k = (integralBasis K).repr (g.coeff k) i := by
  rw [coordPoly,finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply, sum_ite_eq']
  split
  · rfl
  · next hk => simp [notMem_support_iff.mp hk]

private theorem coordPoly_mul (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (f : ℤ[X]) (g : K[X]) :
    coordPoly i (f.map (algebraMap ℤ K) * g) =
      f.map (algebraMap ℤ ℚ) * coordPoly i g := by
  ext k
  rw [coeff_coordPoly,coeff_mul,coeff_mul,map_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_map,coeff_map,coeff_coordPoly]
  have he : algebraMap ℤ K (f.coeff p.1) * g.coeff p.2 =
      (f.coeff p.1 : ℤ) • g.coeff p.2 := by rw [zsmul_eq_mul,algebraMap_int_eq]; rfl
  rw [he,map_zsmul,Finsupp.smul_apply,zsmul_eq_mul,algebraMap_int_eq]
  rfl

theorem integral_quotient {f : ℤ[X]} (hf : f.IsPrimitive) {g : K[X]}
    (h : f.map (algebraMap ℤ K) * g ∈ lifts (algebraMap (𝓞 K) K)) :
    g ∈ lifts (algebraMap (𝓞 K) K) := by
  classical
  have hi (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
      coordPoly i g ∈ lifts (algebraMap ℤ ℚ) := by
    rw [← hf.map_mul_mem_lifts_iff, ← coordPoly_mul]
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp h k
    rw [coeff_coordPoly,←hx,integralBasis_repr_apply]
    exact ⟨_,rfl⟩
  apply (lifts_iff_coeff_lifts _).mpr
  intro k
  have hcoord (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
      ∃ z : ℤ, algebraMap ℤ ℚ z = (integralBasis K).repr (g.coeff k) i := by
    rw [←coeff_coordPoly]
    exact (lifts_iff_coeff_lifts _).mp (hi i) k
  choose a ha using hcoord
  refine ⟨∑ i, (a i) • RingOfIntegers.basis K i, ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ ((integralBasis K).sum_repr (g.coeff k))
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul,←ha,integralBasis_apply,algebraMap_int_eq]
  simp [Algebra.smul_def]

/-- Here T is the trace determinant of (8) before removing its initial
power of X. Its lowest nonzero coefficient is the product in (9). -/
theorem productAt_of_dvd {T : K[X]} (ht : T ≠ 0) (hz : T ∈ lifts (algebraMap (𝓞 K) K))
    (hd : (xxzPoly n).map (algebraMap ℤ K) ∣ T)
    (hprod : ∀ σ : K →+* ℂ, Tables n C (σ T.trailingCoeff)) : ProductAt n C := by
  obtain ⟨g,rfl⟩ := hd
  obtain ⟨_,_,hp,_,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  have h := integral_quotient (f := xxzPoly n) hp hz
  obtain ⟨u,hu⟩ := (lifts_iff_coeff_lifts _).mp h g.natTrailingDegree
  change algebraMap (𝓞 K) K u = g.trailingCoeff at hu
  have hu0 : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact (trailingCoeff_ne_zero.mpr (right_ne_zero_of_mul ht)) hu.symm
  refine ⟨K, inferInstance, inferInstance, u, hu0, ?_⟩
  intro σ
  have h0 : ((xxzPoly n).map (algebraMap ℤ K)).coeff 0 ≠ 0 := by
    rw [coeff_map,coeff_zero_eq_eval_zero]
    exact Int.cast_ne_zero.mpr (eval_pos n 0).ne'
  have he := hprod σ
  rw [trailingCoeff_mul, trailingCoeff_eq_coeff_zero h0, coeff_map,coeff_zero_eq_eval_zero,
    ←hu,algebraMap_int_eq] at he
  exact he

end XXZ.Step60.Free
