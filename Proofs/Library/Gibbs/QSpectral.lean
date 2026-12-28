import AnnalsGibbs.QRows

/-! Lemma 2.1. Use every spectral evaluation as a row, thus avoiding
assumptions on interpolation or extraction of Laurent coefficients.
The common denominator, when present, is included in both the transfer
matrix T and its eigenvalue τ. -/
noncomputable section
open Filter Matrix
open scoped Topology Classical ComplexConjugate
namespace XXZ.AnnalsGibbs.Q

variable {J N : Type} [Fintype J] [Fintype N] [DecidableEq N]

def Equation.rows (D : Equation J) : Matrix ℂ J ℂ :=
  Matrix.of fun u => D.τ u • D.P (2*u + D.η) -
    (D.a u • D.P (2*u - D.η) + D.d u • D.P (2*u + 3*D.η))

def Equation.withEigenvalue (D : Equation J) (τ : ℂ → ℂ) : Equation J :=
  { D with τ := τ }

def Equation.operators (D : Equation J) (T : ℂ → Matrix N N ℂ) (u : ℂ) (j : J) :=
  D.P (2*u + D.η) j • T u -
    (D.a u * D.P (2*u - D.η) j + D.d u * D.P (2*u + 3*D.η) j) • (1 : Matrix N N ℂ)

/-- The generic spectral input, without a prescribed interpolation space. -/
def BetheBasis (D : Equation J) (T : ℂ → Matrix N N ℂ) : Prop :=
  ∃ b : Module.Basis N ℂ (N → ℂ), ∀ k, ∃ (τ : ℂ → ℂ) (q : J → ℂ),
    (∀ u, T u *ᵥ b k = τ u • b k) ∧ q ≠ 0 ∧
      (D.withEigenvalue τ).TQ (D.eval q)

variable {D : Equation J} {T : ℂ → Matrix N N ℂ} {τ : ℂ → ℂ}

theorem rows_iff (q : J → ℂ) : D.rows *ᵥ q = 0 ↔ D.TQ (D.eval q) := by
  rw [funext_iff]
  apply forall_congr'
  intro u
  simp only [Matrix.mulVec,Equation.rows,Matrix.of_apply,sub_dotProduct,add_dotProduct,
    smul_dotProduct,Pi.zero_apply,sub_eq_zero]
  rfl

omit [Fintype J] in
theorem operators_joint {v : N → ℂ} (hv : ∀ u, T u *ᵥ v = τ u • v) :
    Joint (D.operators T) (D.withEigenvalue τ).rows v := by
  intro u j
  simp only [Equation.operators,Equation.rows,Equation.withEigenvalue,Matrix.of_apply,
    Matrix.sub_mulVec,Matrix.smul_mulVec,hv,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,sub_smul,mul_smul]
  rw [smul_comm (D.P (2*u + D.η) j) (τ u)]

theorem complete_of_BetheBasis (h : BetheBasis D T) : CompleteAt (D.operators T) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun k => ?_⟩
  obtain ⟨τ,q,hv,hq,he⟩ := hb k
  exact ⟨_,q,operators_joint hv,hq,(rows_iff (D := D.withEigenvalue τ) q).mpr he⟩

theorem rows_real (hp : Physical D) : RealKernel D.rows :=
  fun _ h => (rows_iff _).mpr (conjugate_TQ hp ((rows_iff _).mp h))

theorem rows_solution (hi : ∀ q, D.eval q = 0 → q = 0)
    (hp : Physical D) {j : J} {v : J → ℂ} (hj : v j ≠ 0) (hv : D.rows *ᵥ v = 0) :
    D.RealSolution (realChart j v) := by
  refine ⟨fun hz => ?_,(rows_iff _).mp (realChart_kernel (rows_real hp) j hv),fun w => ?_⟩
  · exact one_ne_zero ((realChart_one hj).symm.trans (congrFun (hi _ hz) j))
  · rw [conjugate_eval hp,show (fun k => conj (realChart j v k)) = realChart j v from
      funext (realChart_fixed j v)]

variable [DecidableEq J] {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {E : X → Equation J} {H : X → ℂ → Matrix N N ℂ} {U : Set X} {x y : X}

/-- The operator identity obtained on the generic set suffices even
when the target joint eigenvalue is degenerate. -/
theorem rows_minors (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (ha : ∀ t ∈ U, ∀ u j m n, AnalyticAt ℂ (fun z => (E z).operators (H z) u j m n) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t))
    {v : N → ℂ} (hne : v ≠ 0) (hv : ∀ u, H y u *ᵥ v = τ u • v) :
    MinorsVanish ((E y).withEigenvalue τ).rows :=
  specialize_minors (A := fun z => (E z).operators (H z)) hU hx hy ha
    (h.mono fun _ => complete_of_BetheBasis) hne (operators_joint hv)

/-- Lemma 2.1, fixed-parameter assertion under the transfer-matrix
analyticity, generic Bethe basis, scalar reflection and basis conditions. -/
theorem real_TQ (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (ha : ∀ t ∈ U, ∀ u j m n, AnalyticAt ℂ (fun z => (E z).operators (H z) u j m n) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t))
    {v : N → ℂ} (hne : v ≠ 0) (hv : ∀ u, H y u *ᵥ v = τ u • v)
    (hi : ∀ q, (E y).eval q = 0 → q = 0) (hp : Physical ((E y).withEigenvalue τ)) :
    ∃ q, ((E y).withEigenvalue τ).RealSolution q := by
  obtain ⟨w,hw,hk⟩ := kernel_of_all_minors (rows_minors hU hx hy ha h hne hv)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by by_contra! hz; exact hw (funext hz)
  exact ⟨_,rows_solution (D := (E y).withEigenvalue τ) hi hp hj hk⟩

/-- Lemma 2.1, one real parameter. The joint vectors may vary
arbitrarily. The chart and its neighbourhood work for every spectral u. -/
theorem analytic_TQ (hU : IsPreconnected U) (hx : x ∈ U)
    (ha : ∀ t ∈ U, ∀ u j m n, AnalyticAt ℂ (fun z => (E z).operators (H z) u j m n) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t))
    {s : ℝ} {p : ℝ → X} {f : ℝ → ℂ → ℂ}
    (hl : ∀ᶠ t in 𝓝[≠] s, p t ∈ U ∧ ∃ v ≠ 0, ∀ u, H (p t) u *ᵥ v = f t u • v)
    (hr : ∀ᶠ t in 𝓝 s, ∀ u j, AnalyticAt ℝ
      (fun z => ((E (p z)).withEigenvalue (f z)).rows u j) t)
    (hi : ∀ᶠ t in 𝓝 s, ∀ q, (E (p t)).eval q = 0 → q = 0)
    (hp : ∀ᶠ t in 𝓝 s, Physical ((E (p t)).withEigenvalue (f t))) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 s,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ ((E (p t)).withEigenvalue (f t)).RealSolution (q t) := by
  let A := fun t => ((E (p t)).withEigenvalue (f t)).rows
  have hm : ∀ᶠ t in 𝓝[≠] s, MinorsVanish (A t) := by
    filter_upwards [hl] with t ht
    obtain ⟨hy,v,hv,he⟩ := ht
    exact rows_minors hU hx hy ha h hv he
  obtain ⟨v,hv,hne,hk⟩ := analytic_kernel_all (A := A) hr hm
  obtain ⟨j,hj⟩ : ∃ j, v s j ≠ 0 := by by_contra! hz; exact hne (funext hz)
  have hc : ContinuousAt (fun t => v t j) s :=
    (continuous_apply j).continuousAt.comp hv.continuousAt
  refine ⟨j,fun t => realChart j (v t),?_⟩
  filter_upwards [hi,hp,hk,hc.eventually_ne hj,(realChart_analytic hv hj).eventually_analyticAt]
    with t hit hpt hkt hjt hat
  exact ⟨hat,realChart_one hjt,rows_solution (D := (E (p t)).withEigenvalue (f t)) hit hpt hjt hkt⟩

end XXZ.AnnalsGibbs.Q
