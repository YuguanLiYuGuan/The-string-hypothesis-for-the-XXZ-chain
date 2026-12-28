import AnnalsGibbs.DVIIIRatDen

/-! Positive definite rational metric. The unscaled R matrix may vanish in the limit. First extract the common power of the angle and divide by the vacuum matrix element. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (flipD)
variable {m : ℕ} {w : ℂ} {t x : ℝ}

open Line
open PassNorm (weight)
variable {X : Type} [TopologicalSpace X] {y : X → ℝ}

theorem vacuum_ne (m : ℕ) (h : |t| < 1) :
    restricted m 0 (t*I) (0,0) (0,0) ≠ 0 := by
  intro hz
  have hu := invertible m h
  have he := congrArg (fun X : PairMatrix m m => X (0,0) (0,0))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  have hr (j) : restricted m 0 (t*I) (0,0) j = 0 := by
    by_cases e : j = (0,0)
    · rw [e,hz]
    apply at_zero (f:=fun z => restricted m z (t*I) (0,0) j) (g:=fun _ => 0)
      ((restricted_cont m _).matrix_elem _ _) continuous_const
    filter_upwards [eventual_scale] with a ha
    rw [restricted_ne m ha.1 ha.2,Matrix.smul_apply,PassNorm.vacuum_row,ite_eq_right e,smul_zero]
  simp [Matrix.mul_apply,hr] at he

theorem pair_unit (h : |t| < 1) : IsUnit (metricPair m t) := by
  have hu := invertible m h
  have hn := vacuum_ne m h
  have hf : IsUnit (flipD m (den m)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro f g e
    funext i
    have he := congrFun e i.swap
    have hp (k : Fin (m+1)) : (den m k.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((balance m).positive _ (by omega)).ne'
    simp only [Matrix.mulVec,dotProduct,flipD,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,mem_univ,ite_true,Prod.swap_swap] at he
    exact mul_left_cancel₀ (show weight (den m) i.swap ≠ 0 from
      mul_ne_zero (inv_ne_zero (hp _)) (inv_ne_zero (hp _))) he
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g e
  rw [metricPair,Matrix.smul_mulVec,Matrix.smul_mulVec] at e
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (hu.mul hf))
    (smul_right_injective _ (inv_ne_zero hn) e)

theorem pair_cont (hy : Continuous y) (h : ∀ z, |y z| < 1) :
    Continuous fun z => metricPair m (y z) := by
  have hr : Continuous (fun z => restricted m 0 (y z*I)) :=
    (restricted_arg_cont m).comp ((continuous_ofReal.comp hy).mul continuous_const)
  have hv := hr.matrix_elem (0,0) (0,0)
  exact (hv.inv₀ (fun z => vacuum_ne m (h z))).smul (hr.mul continuous_const)

theorem flip_limit (m : ℕ) :
    Tendsto (fun a : ℝ => flipD m (density m false a)) (𝓝[>] 0) (𝓝 (flipD m (den m))) := by
  have hd (i : Fin (m+1)) : Tendsto (fun a : ℝ => (density m false a i.val : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 (den m i.val : ℂ)⁻¹) :=
    (continuous_ofReal.continuousAt.tendsto.comp (den_limit m i.val (by omega))).inv₀
      (ofReal_ne_zero.mpr ((balance m).positive _ (by omega)).ne')
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases e : i.swap=j
  · simp only [flipD,Matrix.of_apply,e,ite_true,weight]
    exact (hd i.1).mul (hd i.2)
  simp only [flipD,Matrix.of_apply,e,ite_false]
  exact tendsto_const_nhds

theorem pair_limit (m : ℕ) (h : |t| < 1) :
    Tendsto (fun a : ℝ => PassNorm.T m false a (a*t)) (𝓝[>] 0) (𝓝 (metricPair m t)) := by
  have hc : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hr := ((restricted_cont m (t*I)).tendsto 0).comp hc
  have hv := (((restricted_cont m (t*I)).matrix_elem (0,0) (0,0)).tendsto 0).comp hc
  apply ((hv.inv₀ (vacuum_ne m h)).smul (hr.mul (flip_limit m))).congr'
  filter_upwards [eventual_scale] with a ha
  dsimp only [Function.comp_apply]
  rw [restricted_ne m ha.1 ha.2,Matrix.smul_apply,smul_eq_mul,smul_mul_assoc,
    _root_.mul_inv_rev,mul_smul,inv_smul_smul₀ (pow_ne_zero _ (inv_ne_zero ha.1)),
    PassNorm.T,PassNorm.rad,anisotropy,anisotropy,ofReal_mul,mul_assoc]

theorem pair_pos (h : |t| < 1) : (metricPair m t).PosDef := by
  have hp : (metricPair m t).PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto
    (pair_limit m h) ((valid_near m h).mono fun _ ha => (PassNorm.T_pos ha).posSemidef)
  exact hp.posDef_iff_isUnit.mpr (pair_unit h)

#print axioms vacuum_ne
#print axioms pair_unit
#print axioms pair_cont
#print axioms flip_limit
#print axioms pair_limit
#print axioms pair_pos
end XXZ.AnnalsGibbs.Product.Rational
end