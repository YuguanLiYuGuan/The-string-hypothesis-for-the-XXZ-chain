import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import AnnalsGibbs.QAnalytic

/-! Lemma 2.1. From vanishing of the full column minors and preservation
of the kernel by conjugation to an analytic choice of a real solution. -/
noncomputable section
open Filter Matrix
open scoped Topology Classical ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- All choices of rows are allowed. Repeated rows give zero automatically. -/
def MinorsVanish (A : Matrix I J ℂ) : Prop :=
  ∀ r : J → I, (A.submatrix r id).det = 0

omit [Fintype I] in
theorem minors_of_kernel {A : Matrix I J ℂ} {q : J → ℂ} (hq : q ≠ 0)
    (he : A *ᵥ q = 0) : MinorsVanish A := by
  intro r
  by_contra hd
  apply hq
  apply mulVec_injective_of_det_ne_zero hd
  rw [mulVec_zero]
  exact funext fun i => congrFun he (r i)

/-- The determinant expansion by rows is also used in
`XXZ/PhaseThreeFreeMonomials.lean`. Here it is applied to a hypothetical
left inverse, without a hypothesis on the number of equations. -/
theorem kernel_of_minors {A : Matrix I J ℂ} (h : MinorsVanish A) :
    ∃ q, q ≠ 0 ∧ A *ᵥ q = 0 := by
  by_contra! hn
  have hk : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    apply bot_unique
    intro q hq
    exact show q = 0 by by_contra he; exact hn q he hq
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let B := LinearMap.toMatrix' f
  have he : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',hf]
  have hs : (Matrix.of fun j => ∑ i, B j i • A i) = B * A := by
    ext j k
    simp [Matrix.mul_apply,Finset.sum_apply]
  have hd : (Matrix.of fun j => ∑ i, B j i • A i).det = 0 := by
    have hu := (Matrix.detRowAlternating (n := J) (R := ℂ)).toMultilinearMap.map_sum
      (α := fun _ => I) (fun j i => B j i • A i)
    refine hu.trans (Finset.sum_eq_zero fun r _ => ?_)
    exact (Matrix.det_mul_column (fun j => B j (r j)) (A.submatrix r id)).trans
      (by rw [h r,mul_zero])
  rw [hs,he,Matrix.det_one] at hd
  exact one_ne_zero hd

/-- The physical conjugation on the chosen coefficient basis. -/
def RealKernel (A : Matrix I J ℂ) : Prop :=
  ∀ v, A *ᵥ v = 0 → A *ᵥ (fun j => conj (v j)) = 0

/-- In a chart where a coefficient is nonzero, first set it to one.
Averaging with the conjugate then preserves the value one. -/
def realChart (j : J) (v : J → ℂ) : J → ℂ := fun k =>
  (2 : ℂ)⁻¹ * ((v j)⁻¹ * v k + conj ((v j)⁻¹ * v k))

omit [Fintype J] [DecidableEq J] in
theorem realChart_one {j : J} {v : J → ℂ} (hv : v j ≠ 0) :
    realChart j v j = 1 := by
  simp only [realChart,inv_mul_cancel₀ hv,map_one,one_add_one_eq_two]
  exact inv_mul_cancel₀ two_ne_zero

omit [Fintype J] [DecidableEq J] in
theorem realChart_fixed (j : J) (v : J → ℂ) (k : J) :
    conj (realChart j v k) = realChart j v k := by
  have hc : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp [realChart,add_comm,hc]

omit [Fintype I] [DecidableEq J] in
theorem realChart_kernel {A : Matrix I J ℂ} (hr : RealKernel A)
    (j : J) {v : J → ℂ} (hv : A *ᵥ v = 0) : A *ᵥ realChart j v = 0 := by
  let w := (v j)⁻¹ • v
  have hw : A *ᵥ w = 0 := by unfold w; rw [mulVec_smul,hv,smul_zero]
  change A *ᵥ ((2 : ℂ)⁻¹ • (w + (fun k => conj (w k)))) = 0
  rw [mulVec_smul,mulVec_add,hw,hr _ hw,add_zero,smul_zero]

omit [DecidableEq J] in
theorem realChart_analytic {x : ℝ} {v : ℝ → J → ℂ} {j : J}
    (hv : AnalyticAt ℝ v x) (hj : v x j ≠ 0) :
    AnalyticAt ℝ (fun t => realChart j (v t)) x := by
  have hc (k : J) : AnalyticAt ℝ (fun t => v t k) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) k).analyticAt _).comp hv
  apply AnalyticAt.pi (f := fun k t => realChart j (v t) k)
  intro k
  have h := ((hc j).inv hj).mul (hc k)
  exact analyticAt_const.mul (h.add ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp h))

theorem real_solution {A : Matrix I J ℂ} (hm : MinorsVanish A) (hr : RealKernel A) :
    ∃ q, q ≠ 0 ∧ A *ᵥ q = 0 ∧ ∀ k, conj (q k) = q k := by
  obtain ⟨v,hv,he⟩ := kernel_of_minors hm
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h; exact hv (funext h)
  refine ⟨realChart j v,?_,realChart_kernel hr j he,realChart_fixed j v⟩
  intro hz
  exact one_ne_zero ((realChart_one hj).symm.trans (congrFun hz j))

theorem analytic_real_solution {x : ℝ} {A : ℝ → Matrix I J ℂ}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) x)
    (hm : ∀ᶠ t in 𝓝[≠] x, MinorsVanish (A t))
    (hr : ∀ᶠ t in 𝓝 x, RealKernel (A t)) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 x,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ A t *ᵥ q t = 0 ∧ ∀ k, conj (q t k) = q t k := by
  obtain ⟨v,hv,hx,hk⟩ := analytic_kernel hA (hm.mono fun _ => kernel_of_minors)
  obtain ⟨j,hj⟩ : ∃ j, v x j ≠ 0 := by
    by_contra! h; exact hx (funext h)
  have hc : ContinuousAt (fun t => v t j) x := (continuous_apply j).continuousAt.comp hv.continuousAt
  refine ⟨j,fun t => realChart j (v t),?_⟩
  filter_upwards [hr,hk,hc.eventually_ne hj,(realChart_analytic hv hj).eventually_analyticAt]
    with t hrt hkt hjt hat
  exact ⟨hat,realChart_one hjt,realChart_kernel hrt j hkt,realChart_fixed j _⟩

end XXZ.AnnalsGibbs.Q
