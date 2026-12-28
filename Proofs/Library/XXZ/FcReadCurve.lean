import XXZ.FcRecoverSites
import XXZ.FcSiteAnalyticTransfer
import XXZ.FcDirections
import XXZ.FcPermuteCycle

/-! Polynomial identities and signed cyclic covariance on actual shifts. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37
open FcWronskian Step33

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

theorem FcExpr.intertwine (p : FcExpr κ) {A B : κ → Matrix ι ι ℂ} {U : Matrix ι ι ℂ}
    (h : ∀ j, A j * U = U * B j) : p.matrix A * U = U * p.matrix B := by
  induction p with
  | const _ => simp [matrix]
  | var j => exact h j
  | add p q hp hq => rw [matrix,matrix,add_mul,mul_add,hp,hq]
  | mul p q hp hq => rw [matrix,matrix,mul_assoc,hq,← mul_assoc,hp,mul_assoc]

theorem FcExpr.analytic (p : FcExpr κ) {X : ℂ → κ → Matrix ι ι ℂ}
    (h : ∀ j, AnalyticAt ℂ (fun t => X t j) 0) :
    AnalyticAt ℂ (fun t => p.matrix (X t)) 0 := by
  induction p with
  | const _ => exact analyticAt_const
  | var j => exact h j
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

variable {n : ℕ} {η : ℝ}
theorem fcRead_mem (hη : 0 < η) (p : FcRead n) (i : Index n) :
    fcRead n η p 0 i ∈ fcAlgebra n ((2 * Real.cosh η : ℝ) : ℂ) := by
  apply (p i).matrix_mem
  rintro (j | u)
  · exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  exact fc_homogeneous_mem n hη u.property

theorem FcExpr.continuous_over (p : FcExpr κ) {X : Type*} [TopologicalSpace X]
    {B : X → κ → Matrix ι ι ℂ} {y : X}
    (hB : ∀ j, ContinuousAt (fun a => B a j) y) :
    ContinuousAt (fun a => p.matrix (B a)) y := by
  induction p with
  | const _ => exact continuousAt_const
  | var j => exact hB j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem fcRead_continuous (n : ℕ) (η : ℝ) (p : FcRead n) (i : Index n) :
    Continuous (fun θ => fcRead n η p θ i) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply (p i).continuous_over (B := fcInput n η)
  rintro (j|u)
  · exact (tendsto_pi_nhds.mp (fcSiteCoordinates_analyticAt n θ).continuousAt.tendsto j).smul
      tendsto_const_nhds
  exact (fcTransfer_continuous n η u.val).continuousAt

theorem fcRead_identity (p : FcRead n) (θ : FcSite n)
    (hθ : θ ∈ closure {φ | fcReadGood n η p φ}) (i : Index n) :
    (expressions n (Complex.cosh η) i).matrix (fcRead n η p θ) =
      fcSiteCoordinates n θ i • (1 : FcMat n) := by
  let P := expressions n (Complex.cosh η)
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp hθ
  have hB := (P i).continuous_over (B := fcRead n η p) (y := θ)
    (fun j => (fcRead_continuous n η p j).continuousAt)
  have he : Tendsto (fun m => fcSiteCoordinates n (c m) i • (1:FcMat n)) atTop
      (𝓝 (fcSiteCoordinates n θ i • (1:FcMat n))) :=
    (tendsto_pi_nhds.mp ((fcSiteCoordinates_analyticAt n θ).continuousAt.tendsto.comp ht) i).smul
      tendsto_const_nhds
  apply tendsto_nhds_unique (hB.tendsto.comp ht)
  apply he.congr'
  exact Eventually.of_forall fun m => (fc_identity_regular _ P (mapCoeff_eq n _)
    (fun _ => fcRead n η p (c m)) (hc m) i).symm

theorem fcRead_analytic (n : ℕ) (η : ℝ) (p : FcRead n) {θ : ℂ → FcSite n}
    (ht : AnalyticAt ℂ θ 0) (i : Index n) :
    AnalyticAt ℂ (fun t => fcRead n η p (θ t) i) 0 := by
  apply (p i).analytic (X := fun t => fcInput n η (θ t))
  rintro (j|u)
  · have hh : AnalyticAt ℂ (fun t => fcSiteCoordinates n (θ t) j) 0 :=
      analyticAt_pi_iff.mp ((fcSiteCoordinates_analyticAt n _).comp ht) j
    exact hh.smul analyticAt_const
  exact fcTransfer_analyticAt n η ht (u := fun _ => u.val) analyticAt_const

theorem fcRead_cycle (hη : 0 < η) (p : FcRead n) (i : Index n) :
    ∃ (d : ℕ) (ζ : ℂ) (θ : ℂ → FcSite n) (U : ℂ → FcMat n),
      0 < d ∧ IsPrimitiveRoot ζ d ∧ AnalyticAt ℂ θ 0 ∧ θ 0 = 0 ∧
      (∀ t, fcSiteCoordinates n (θ t) = Pi.single i (-(t^d))) ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      ∀ᶠ t : ℂ in 𝓝 0, ∀ j, fcRead n η p (θ (ζ*t)) j * U t = U t * fcRead n η p (θ t) j := by
  have hs : Complex.sinh (η:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  obtain ⟨hd,ζ,hζ,θ,ha,h0,hc,hcy⟩ := fcDirections i
  obtain ⟨U,hU,hUa,he⟩ := Bethe.inhomogeneousSectorTransfer_cycle n
    (fcDirectionStart i) hs θ (analyticAt_pi_iff.mp ha) (fun j => by simp [h0])
  refine ⟨_,ζ,θ,U,hd,hζ,ha,h0,hc,hUa,hU,?_⟩
  filter_upwards [hcy] with t ht
  intro j
  apply (p j).intertwine
  rintro (k|u)
  · simp only [fcInput,Sum.elim_inl,hc,mul_pow,hζ.pow_eq_one,one_mul,smul_mul_assoc,
      mul_smul_comm,mul_one]
  simp only [fcInput,Sum.elim_inr,ht]
  exact he _ _

end XXZ.Step37
