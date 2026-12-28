import XXZ.PhaseThreePrimitiveRealLine
import XXZ.FcWronskianSign

/-! Use the coefficients read by the homogeneous transfer algebra,
including the Wronskian companion. The same limiting argument as for
the maximal minors gives a linear identity for the particular monic Q.
This keeps the endpoint normalization of (F). -/

noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℝ}

def qExpr (j : Fin (n+1)) : FcExpr (Index n) :=
  if h : j.val < n then .var (.inl ⟨j.val,h⟩) else .const 1

theorem qExpr_eval (j : Fin (n+1)) (w : Index n → ℂ) :
    (qExpr j).eval w = (Q n w).coeff j.val := by
  unfold qExpr
  split
  · next h => exact (input_low n 1 (w ∘ Sum.inl) ⟨j.val,h⟩).symm
  · next h =>
    rw [show j.val = n by omega]
    exact (input_top n 1 (w ∘ Sum.inl)).symm

def readRow (η : ℝ) (p : FcRead n) (u : FcParameter) (θ : FcSite n) :=
  ∑ j, siteRow θ η u.val j * (qExpr j).matrix (fcRead n η p θ)

theorem readRow_apply {p : FcRead n} (u : FcParameter) {θ : FcSite n}
    {v : Word n → ℂ} {τ : ℂ} {x : Index n → ℂ}
    (he : Bethe.inhomogeneousSectorTransfer (2*n) n η θ u.val *ᵥ v = τ • v)
    (hr : ∀ j, fcRead n η p θ j *ᵥ v = x j • v) :
    readRow η p u θ *ᵥ v =
      (∑ j : Fin (n+1), rowValue η u.val (normDen n η u.val * τ)
        (numeratorA θ η u.val) (numeratorD θ η u.val) j.val * (Q n x).coeff j.val) • v := by
  rw [readRow,sum_mulVec,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  have hq := ((qExpr j).eigen (l := 0) (by intro; simp) hr).2
  rw [← mulVec_mulVec,hq,qExpr_eval,mulVec_smul,siteRow,
    rowOp_eigen _ _ _ _ _ _ _ (by rw [smul_mulVec, he, smul_smul]) _,
    smul_smul,mul_comm]

theorem readRow_zero (hη : 0 < η) {p : FcRead n}
    (hp : 0 ∈ closure {θ | fcReadEigen n η p θ}) (u : FcParameter) :
    readRow η p u 0 = 0 := by
  have hc : Continuous (readRow η p u) := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul
    · have hT := fcTransfer_continuous (L := 2*n) n η u.val
      unfold siteRow rowOp numeratorA numeratorD sitePower s
      fun_prop
    · apply continuous_iff_continuousAt.mpr
      intro θ
      exact (qExpr j).continuous_over (fun i => (fcRead_continuous n η p i).continuousAt)
  refine (isClosed_eq hc continuous_const).closure_subset_iff.mpr ?_ hp
  rintro θ ⟨v,w,τ,hv,hw,hs,ht,he,hr⟩
  apply zero_of_span _ v (fc_joint_basis _ v w hv hw hr)
  intro k
  rw [readRow_apply u (he k u) (hr k),eigen_recurrence hη (hs k) _ _ (ht k u),zero_smul]

theorem read_solve (hη : 0 < η) {p : FcRead n}
    (hp : 0 ∈ closure {θ | fcReadEigen n η p θ})
    {v : Word n → ℂ} (hv : v ≠ 0) {τ : FcParameter → ℂ} {x : Index n → ℂ}
    (he : ∀ u : FcParameter, Step60.Fusion.T n η u.val *ᵥ v = τ u • v)
    (hr : ∀ j, fcRead n η p 0 j *ᵥ v = x j • v) :
    SolvesOnRay n η τ (Q n x) := by
  intro u
  let c := fun j : Fin (n+1) => (Q n x).coeff j.val
  have hc (z : ℂ) : evalCoeffs c z = (Q n x).eval z := by
    rw [eval_eq_sum_range' (show (Q n x).natDegree < n+1 by
      rw [(Q_leading n x).2]; omega), ← Fin.sum_univ_eq_sum_range]
    rfl
  have h := readRow_apply u (he u) hr
  rw [readRow_zero hη hp,zero_mulVec] at h
  have hh := (smul_eq_zero.mp h.symm).resolve_right hv
  rw [row_sum _ _ _ _ _ c,sub_eq_zero,hc,hc,hc] at hh
  rw [mul_comm (τ u)]
  exact hh

end XXZ.Step61.Fixed.Comparison
