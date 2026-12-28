import XXZ.PhaseFourDetFull
import XXZ.FcReadFull

/-! Positive real η. The section on homogeneous specialization gives
a signed cycle for each separate coefficient. We retain the surjectivity
of the differential in fcRead_local (FcReadFull.lean) before applying the
inverse function theorem, and use the same recovered coordinates and
eigenvectors throughout. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
variable {n : ℕ} {η : ℝ}

set_option maxHeartbeats 650000 in
theorem recovered_det (hη : 0 < η) (p : FcRead n)
    (hp : closure {θ | fcReadGood n η p θ} ∈ 𝓝 0)
    {r : Word n → ℂ} {x : Index n → ℂ} (hr : r ≠ 0)
    (he : ∀ j, fcRead n η p 0 j *ᵥ r = x j • r) :
    (J (cosh η) x).det ≠ 0 := by
  let P := expressions n (cosh η)
  have hf : mapCoeff n (cosh η) = fcValues P :=
    funext fun b => funext (mapCoeff_eq n _ b)
  obtain ⟨l,h0,hl⟩ := fc_common_left n (2 * Real.cosh η) (fcRead n η p 0)
    (fcRead_mem hη p) r x hr he
  have h (i : Index n) : ∃ v, fderiv ℂ (mapCoeff n (cosh η)) x v = Pi.single i (-1) := by
    rw [hf]
    obtain ⟨d,ζ,θ,U,hd,hζ,ha,hz,hc,hU,hU0,hcy⟩ := fcRead_cycle hη p i
    refine (fc_jet_direction P (fun t => fcRead n η p (θ t)) i d ζ U hd hζ hU hU0
      (fcRead_analytic n η p ha) hcy ?_ x l r h0 (by simpa only [hz] using hl)
      (by simpa only [hz] using he)).2
    have ht : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
    filter_upwards [ht hp] with t ht'
    intro j
    simpa only [hc] using fcRead_identity p (θ t) ht' j
  choose b hb using h
  rw [det_J]
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  refine ⟨∑ i, (-v i) • b i,?_⟩
  rw [← fderiv_mapCoeff,map_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := fun i => Pi.single i (v i)) ?_)
    (Finset.univ_sum_single v)
  intro i _
  rw [map_smul,hb]
  ext j
  by_cases h : j = i <;> simp [h]

/-- The regularity statement uses the homogeneous specialization of the
actual shift operators, on the very same basis
whose transfer eigenvalues define the scalar power series. -/
theorem recovered (n : ℕ) (hη : 0 < η) :
    ∃ (d : Data n η) (p : FcRead n),
      (∀ i j, fcRead n η p 0 j *ᵥ d.basis i = d.x i j • d.basis i) ∧
      (∀ i, (J (cosh η) (d.x i)).det ≠ 0) := by
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hη (paired_physical n hη)
  have hg : closure {θ | fcReadGood n η p θ} ∈ 𝓝 0 := by
    refine Filter.mem_of_superset hp (closure_mono ?_)
    rintro θ ⟨v,w,τ,hv,hw,hs,_,_,he⟩
    exact ⟨v,w,hv,hw,hs,he⟩
  obtain ⟨b,hb⟩ := fc_real_basis n (2*Real.cosh η)
  choose x hx using fun i j => hb _ (fcRead_mem hη p j) i
  rw [ofReal_mul,ofReal_ofNat,ofReal_cosh] at hb
  have hm (k : ℕ) : (transferCoeff n k).map (Series.eval (2*cosh η)) ∈
      fcAlgebra n (2*cosh η) := Algebra.subset_adjoin ⟨k,rfl⟩
  choose e he using fun i k => hb _ (hm k) i
  have ht (u : FcParameter) : Step60.Fusion.T n η u.val ∈ fcAlgebra n (2*cosh η) :=
    fc_homogeneous_complex_mem n (Ray.sn hη) u.val
  choose τ hτ using fun i u => hb _ (ht u) i
  have hs (i) : site n (cosh η) (x i) = Polynomial.X^(2*n) := by
    have hm : mapCoeff n (cosh η) (x i) = fcSiteCoordinates n 0 := by
      funext j
      have h := ((expressions n (cosh η) j).eigen (l := 0) (by intro; simp) (hx i)).2
      rw [fcRead_identity p 0 (mem_of_mem_nhds hg) j,smul_mulVec,one_mulVec,
        ← mapCoeff_eq] at h
      exact (smul_left_injective ℂ (b.ne_zero i) h).symm
    simpa using (fcSiteCoordinates_iff n 0 (cosh η) _).mp hm
  exact ⟨⟨b,x,e,τ,hs,he,hτ,fun i => read_solve hη (mem_of_mem_nhds hp)
    (b.ne_zero i) (hτ i) (hx i)⟩,p,hx,fun i => recovered_det hη p hg (b.ne_zero i) (hx i)⟩

theorem nonvanishing (n : ℕ) (hη : 0 < η) :
    Series.eval (2*cosh η) (Series.matrix n).det ≠ 0 := by
  obtain ⟨d,_,_,hJ⟩ := recovered n hη
  have hj : d.spinJ.det ≠ 0 := by
    rw [Data.spinJ,(blocks_action _ _).det (W_ne _)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hJ i
  apply left_ne_zero_of_mul (b := d.spinB.det)
  rw [d.det hη]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ray.z_ne hη))) hj

theorem det_polynomial_ne (n : ℕ) : (Series.matrix n).det ≠ 0 := by
  intro h
  exact nonvanishing n (show (0:ℝ) < 1 by norm_num) (by rw [h,map_zero])

end XXZ.Step65.Det
