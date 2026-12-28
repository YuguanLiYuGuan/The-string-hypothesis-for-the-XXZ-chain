import XXZ.Paper93BHRRegular
import XXZ.PhaseFourSiteJacSite
import XXZ.PhaseFourDetFixedLog

/-! The full-size remainder equation is the original Wronskian map.
We identify its differential in Euclidean coefficient coordinates. -/
noncomputable section
open Polynomial Matrix
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
open Step37.FcWronskian Step61.Auxiliary Step65.Det Step65.Orbits.Rational
open Step65.Orbits.Nodes
open Step70.Volume.Window (site_output site_W)
variable {n M : ℕ} {η : ℂ} {w : Index n → ℂ}

theorem full_remainder (hm : M = n) (hs : Complex.sinh η ≠ 0) :
    E n M η = mapCoeff M (Complex.cosh η) := by
  subst M
  funext w
  have hq : Step61.Chart.monic (w ∘ Sum.inl) = Q n w := by
    have hh := Step61.Chart.monic_take (Q_leading n w).1 (Q_leading n w).2
    have ht : Step61.Chart.take n (Q n w) = w ∘ Sum.inl :=
      funext fun i => input_low n 1 _ i
    rwa [ht] at hh
  have ht : lower (w ∘ Sum.inr) = T n w := by
    have hh := lower_take (T_degree_lt n w)
    have hl : Step61.Chart.take n (T n w) = w ∘ Sum.inr :=
      funext fun i => input_low n 0 _ i
    rwa [hl] at hh
  let P := normPoly η (Q n w)
  have hp : P.IsMonicOfDegree (2*n) := norm_monic η ⟨(Q_leading n w).2,(Q_leading n w).1⟩
  let u := mapCoeff n (Complex.cosh η) w
  have hd : (Step61.Chart.basePoly n u).degree < P.degree := by
    rw [degree_eq_natDegree hp.2.ne_zero,hp.1]
    exact base_degree _
  have he : (Step60.Fusion.W η (T n w) (Q n w) - X^(2*n)) %ₘ P = Step61.Chart.basePoly n u := by
    conv_rhs => rw [←(modByMonic_eq_self_iff hp.2).mpr hd]
    apply modByMonic_eq_of_dvd_sub hp.2
    refine ⟨-1,?_⟩
    unfold u P normPoly
    rw [site_output,site_W hs]
    ring
  unfold E
  simp only [hq,ht]
  exact (congrArg (trim n) he).trans (trim_base _)

private theorem reindex_norm (v : Index n → ℂ) :
    ‖WithLp.toLp 2 (v ∘ finSumFinEquiv.symm)‖ = length₂ v := by
  rw [EuclideanSpace.norm_eq,length₂]
  exact congrArg Real.sqrt (Equiv.sum_comp finSumFinEquiv.symm (fun i => ‖v i‖^2))

theorem action_norm (z : ℂ) (v : Index n → ℂ) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (J z w) (WithLp.toLp 2 (v ∘ finSumFinEquiv.symm)) =
      WithLp.toLp 2 (fderiv ℂ (mapCoeff n z) w v ∘ finSumFinEquiv.symm) := by
  rw [Matrix.toEuclideanCLM_toLp,Step65.Det.J,Matrix.reindex_apply,fderiv_mapCoeff,
    Matrix.submatrix_mulVec_equiv]
  have he : (v ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = v := by
    funext i
    simp
  simp only [Equiv.symm_symm,he]

theorem companion_length (v : Index n → ℂ) :
    Step65.Orbits.Annulus.euclidean (T n v) = length₂ (v ∘ Sum.inr) := by
  unfold Step65.Orbits.Annulus.euclidean length₂
  apply congrArg Real.sqrt
  refine (Polynomial.sum_fin (fun _ c => ‖c‖^2) (by simp) (T_degree_lt n v)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [T,input_low]

theorem derivative_lengths (z : ℂ) (hj : (J z w).det ≠ 0) (v : Index n → ℂ) :
    length₂ (fderiv ℂ (mapCoeff n z) w v) ≤
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (J z w)‖*length₂ v ∧
    length₂ v ≤ ‖Matrix.toEuclideanCLM (𝕜:=ℂ) ((J z w)⁻¹)‖*
      length₂ (fderiv ℂ (mapCoeff n z) w v) := by
  rw [← reindex_norm,← reindex_norm v,← action_norm]
  refine ⟨ContinuousLinearMap.le_opNorm _ _,?_⟩
  have h := (Matrix.toEuclideanCLM (𝕜:=ℂ) ((J z w)⁻¹)).le_opNorm
    (Matrix.toEuclideanCLM (𝕜:=ℂ) (J z w) (WithLp.toLp 2 (v ∘ finSumFinEquiv.symm)))
  conv_lhs at h =>
    rw [Matrix.toEuclideanCLM_toLp,Matrix.toEuclideanCLM_toLp,mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj),one_mulVec]
  exact h

end XXZ.Paper93B.HR
