import XXZ.PhaseFourDetShiftAction

/-! Step 60 isotropic §4. Invert the augmented derivative and
extract the analytic change acting on the original 2n columns.
For inversion in a normed algebra compare PhaseFourSiteDirections.solve_diff. -/
noncomputable section
open Polynomial Filter Matrix Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Chart Step37.FcWronskian

variable {n m : ℕ} {c : ℂ[X]} {a : ℂ} {w : Domain n m} {f : ℂ → Domain n m}

theorem D_injective (hm : m ≤ n) (c : ℂ[X]) (a : ℂ) (hs : Simple w.1)
    (hL : Large.Solution (n-m) (coordV w) (coordR w)) :
    Function.Injective (D c a 0 w) := by
  apply Jac.partial_inj (equations_analytic hm hL.constant c a)
  intro v hv
  have he := (center_deriv hm c a w hL.constant v).unique hv
  refine Prod.ext ?_ ?_
  · have h1 : fderiv ℂ rationalMap w.1 v.1 = 0 := congrArg Prod.fst he
    exact hs (h1.trans (map_zero (fderiv ℂ rationalMap w.1)).symm)
  have h2 : fderiv ℂ (mapCoeff (n-m) 1) w.2 v.2 = 0 := congrArg Prod.snd he
  exact center_injective hL (h2.trans (map_zero _).symm)

theorem analytic_inverse_op {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {A : ℂ → E →L[ℂ] E}
    (ha : AnalyticAt ℂ A 0) (hi : Function.Injective (A 0)) :
    AnalyticAt ℂ (fun z => Ring.inverse (A z)) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), ∀ y, A z (Ring.inverse (A z) y) = y := by
  have hb : Function.Bijective (A 0).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let e := (LinearEquiv.ofBijective (A 0).toLinearMap hb).toContinuousLinearEquiv
  have hu : IsUnit (A 0) := by
    refine ⟨⟨A 0,e.symm.toContinuousLinearMap,?_,?_⟩,rfl⟩
    · ext x
      exact e.apply_symm_apply x
    · ext x
      exact e.symm_apply_apply x
  refine ⟨(analyticAt_inverse (𝕜:=ℂ) hu.unit).comp_of_eq (f:=A) ha rfl,?_⟩
  filter_upwards [ha.continuousAt.eventually (Units.isOpen.eventually_mem hu)] with z hz
  intro y
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel (A z) hz) y

theorem analytic_apply_op {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A : ℂ → E →L[ℂ] F} {u : ℂ → E}
    (ha : AnalyticAt ℂ A 0) (hu : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (fun z => A z (u z)) 0 :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear _).comp (ha.prod hu)

theorem analytic_response (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n))
    (hf : AnalyticAt ℂ f 0)
    (hs : Simple (f 0).1) (hL : Large.Solution (n-m) (coordV (f 0)) (coordR (f 0)))
    (he : ∀ᶠ z in 𝓝 (0:ℂ), equations c a (z,f z) = 0) :
    ∃ M : ℂ → Square n, AnalyticAt ℂ (fun z => (M z).det) 0 ∧ (M 0).det ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),
        J (cosh z) (original z (f z)) * change hm z (f z) * M z = basis z (f z) := by
  let A := fun z => D c a z (f z)
  have ha := equations_analytic hm (w:=f 0) hL.constant c a
  have hp : AnalyticAt ℂ (fun z => (z,f z)) 0 := analyticAt_id.prod hf
  have hA : AnalyticAt ℂ A 0 := by
    let L := ContinuousLinearMap.compL ℂ (Domain n m) (ℂ × Domain n m) (Domain n m)
    exact (L.analyticAt_bilinear _).comp ((ha.fderiv.comp (f:=fun z => (z,f z)) (x:=0) hp).prod
      (analyticAt_const (v:=ContinuousLinearMap.inr ℂ ℂ (Domain n m))))
  obtain ⟨hI,hi⟩ := analytic_inverse_op hA (D_injective hm c a hs hL)
  let Z (z : ℂ) := (Ring.inverse (A z)).toLinearMap.comp (prescribe hm)
  have hz : ∀ᶠ z in 𝓝 (0:ℂ), ∀ b : Vec n, D c a z (f z) (Z z b) = prescribe hm b :=
    hi.mono fun _ h b => h (prescribe hm b)
  let L (z : ℂ) := (fderiv ℂ collect (f z)).toLinearMap.comp (Z z)
  let M (z : ℂ) := LinearMap.toMatrix' (L z)
  refine ⟨M,?_,?_,?_⟩
  · apply Step22.analytic_det
    intro i j
    have hC := (collect_analytic (w:=f 0) hL.constant).fderiv.comp hf
    have hZ : AnalyticAt ℂ (fun z => Z z (Pi.single j 1)) 0 :=
      analytic_apply_op hI (show AnalyticAt ℂ (fun _ : ℂ => prescribe hm (Pi.single j 1)) 0
        from analyticAt_const)
    simp only [M,LinearMap.toMatrix'_apply]
    exact analyticAt_pi_iff.mp (analytic_apply_op hC hZ) i
  · have hL' : Function.Injective (L 0) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro b hb
      exact center_kernel hc hL.constant _ (hz.self_of_nhds b) hb
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    simp only [M,LinearMap.toMatrix'_mulVec] at hxy
    exact hL' hxy
  have h0 := (families hf hL.constant).2.1
  have hnear := (h0.value (a:=fun _ => 0) analyticAt_const).continuousAt.eventually_ne hL.constant
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds,
    (hp.continuousAt.eventually ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z ht hx hv hy hn
  have h (b : Vec n) :
      (J (cosh z) (original z (f z)) * change hm z (f z) * M z) *ᵥ b =
        basis z (f z) *ᵥ b := by
    rw [←mulVec_mulVec,←mulVec_mulVec,show M z *ᵥ b = L z b by
      unfold M;rw [LinearMap.toMatrix'_mulVec]]
    exact response hc hv hn hy hx _ (ht b)
  apply Matrix.ext
  intro i j
  simpa only [mulVec_single_one,col_apply] using congrFun (h (Pi.single j 1)) i

theorem basis_eq (z : ℂ) (w : Domain n m) :
    basis z w = outputBasis n m (divisor m (cosh z) (scaledU z w)) (z^2) := by
  rw [scaledU,divisor_eq (scaled_monic (coordU_monic w) (z^2)) _]
  rfl

theorem regular (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n))
    (hf : AnalyticAt ℂ f 0)
    (hs : Simple (f 0).1) (hL : Large.Solution (n-m) (coordV (f 0)) (coordR (f 0)))
    (he : ∀ᶠ z in 𝓝 (0:ℂ), equations c a (z,f z) = 0)
    (hb : Branch n m (fun z => original z (f z)) (fun z => coordU (f z))
      (fun z => coordP (f z)) (fun z => coordV (f z)) (fun z => coordR (f z))) :
    Regular hb ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), (J (cosh z) (original z (f z))).det ≠ 0 := by
  obtain ⟨M,hM,h0,h⟩ := analytic_response hm hc hf hs hL he
  constructor
  · refine ⟨fun z => (M z)⁻¹,?_,?_,?_⟩
    · simp only [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
      exact hM.inv h0
    · rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_ne_zero h0
    filter_upwards [h,(hM.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds]
      with z hz hn
    have ht := congrArg (fun A => A * (M z)⁻¹) hz
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.mul_one,basis_eq] at ht
    exact ht
  filter_upwards [h,self_mem_nhdsWithin] with z hz hn
  have ht := congrArg Matrix.det hz
  rw [basis_eq,det_outputBasis hm (divisor_monic _ _ _),Matrix.det_mul,Matrix.det_mul] at ht
  intro h0
  rw [h0,zero_mul,zero_mul] at ht
  exact pow_ne_zero _ (pow_ne_zero 2 (show z ≠ 0 from hn)) ht.symm

end XXZ.Step65.Det.Isotropic.Rational
