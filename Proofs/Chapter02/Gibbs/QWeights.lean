import AnnalsGibbs.QSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Lemma 2.1. The three choices of s, c = s' and η from the Gibbs
ensemble, and the passage from adjoints to scalar reflection on a joint
line. For open ends the transfer matrix includes the common denominator. -/
noncomputable section
open Filter Matrix
open scoped Topology ComplexConjugate ComplexOrder
namespace XXZ.AnnalsGibbs.Q

structure Weights where
  s : ℂ → ℂ
  c : ℂ → ℂ
  η : ℂ
  symm : Functions s c η
  deriv : ∀ u, HasDerivAt s (c u) u
  analytic_s : AnalyticAt ℂ s 0
  analytic_c : AnalyticAt ℂ c 0
  zero : s 0 = 0
  one : c 0 = 1

def hyperbolic (t : ℝ) : Weights where
  s := Complex.sinh
  c := Complex.cosh
  η := Complex.I * (t : ℂ)
  symm := ⟨by simp,Complex.sinh_conj,Complex.cosh_conj,Complex.sinh_neg,Complex.cosh_neg⟩
  deriv := Complex.hasDerivAt_sinh
  analytic_s := Complex.analyticAt_sinh
  analytic_c := Complex.analyticAt_cosh
  zero := Complex.sinh_zero
  one := Complex.cosh_zero

def trigonometric (t : ℝ) : Weights where
  s := Complex.sin
  c := Complex.cos
  η := Complex.I * (t : ℂ)
  symm := ⟨by simp,Complex.sin_conj,Complex.cos_conj,Complex.sin_neg,Complex.cos_neg⟩
  deriv := Complex.hasDerivAt_sin
  analytic_s := Complex.analyticAt_sin
  analytic_c := Complex.analyticAt_cos
  zero := Complex.sin_zero
  one := Complex.cos_zero

def rational : Weights where
  s := id
  c := fun _ => 1
  η := Complex.I
  symm := ⟨by simp,fun _ => rfl,fun _ => (map_one _).symm,fun _ => rfl,fun _ => rfl⟩
  deriv := hasDerivAt_id
  analytic_s := analyticAt_id
  analytic_c := analyticAt_const
  zero := rfl
  one := rfl

theorem rational_limit (v : ℂ) :
    Tendsto (fun t : ℂ => Complex.sin (t*v) / t) (𝓝[≠] 0) (𝓝 (rational.s v)) ∧
    Tendsto (fun t : ℂ => Complex.cos (t*v)) (𝓝[≠] 0) (𝓝 (rational.c v)) := by
  have hd := (Complex.hasDerivAt_sin (0 * v)).comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).mul_const v)
  constructor
  · simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm,rational] using
      hd.tendsto_slope_zero
  · have hc : ContinuousAt (fun t : ℂ => Complex.cos (t * v)) 0 :=
      Complex.continuous_cos.continuousAt.comp (continuousAt_id.mul continuousAt_const)
    simpa [rational] using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))

/-- Rational limits of the actual degree-M basis elements, including
the two end coordinates and the degree-zero sector. -/
theorem rational_basis_limit (v : ℂ) (M : ℕ) (j : Fin (M+1)) :
    Tendsto (fun t : ℂ => (Complex.sin (t*v) / t) ^ j.val *
      Complex.cos (t*v) ^ (M-j.val)) (𝓝[≠] 0) (𝓝 (v ^ j.val)) ∧
    Tendsto (fun t : ℂ => ((Complex.sin (t*v) / t)^2)^j.val)
      (𝓝[≠] 0) (𝓝 ((v^2)^j.val)) := by
  obtain ⟨hs,hc⟩ := rational_limit v
  exact ⟨by simpa [rational] using (hs.pow j.val).mul (hc.pow (M-j.val)),
    (hs.pow 2).pow j.val⟩

theorem Weights.nonzero (W : Weights) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), W.s w ≠ 0 := by
  have h := (W.deriv 0).tendsto_slope_zero
  rw [W.one] at h
  filter_upwards [h.eventually_ne one_ne_zero] with w hw
  intro hz
  simp [W.zero,hz] at hw

theorem Weights.periodic_indep (W : Weights) (L M : ℕ) (τ : ℂ → ℂ) (z : ℂ)
    (q : Fin (M+1) → ℂ) (he : (periodic L M W.s W.c τ W.η z).eval q = 0) : q = 0 :=
  periodic_independent W.analytic_s W.analytic_c W.zero (by rw [W.one]; exact one_ne_zero)
    W.nonzero L M q he

theorem Weights.open_indep (W : Weights) (L M : ℕ) (τ : ℂ → ℂ) (g h : ℝ)
    (q : Fin (M+1) → ℂ) (he : (openEnds L M W.s W.c τ W.η g h).eval q = 0) : q = 0 :=
  open_independent W.analytic_s W.zero W.nonzero L M g h q he

variable {N : Type} [Fintype N]

theorem reflection_of_adjoint {T : ℂ → Matrix N N ℂ} {τ : ℂ → ℂ} {v : N → ℂ}
    {η b : ℂ} (hn : v ≠ 0) (hv : ∀ u, T u *ᵥ v = τ u • v)
    (ha : ∀ u, (T (conj u - η))ᴴ = b • T u) (u : ℂ) :
    conj (τ (conj u - η)) = b * τ u := by
  have h : star v ⬝ᵥ v ≠ 0 := fun hz => hn (dotProduct_star_self_eq_zero.mp hz)
  apply mul_right_cancel₀ h
  change star (τ (conj u - η)) • (star v ⬝ᵥ v) = (b * τ u) • (star v ⬝ᵥ v)
  rw [← smul_dotProduct,← star_smul,← hv,star_mulVec,← dotProduct_mulVec,
    ha,smul_mulVec,hv,smul_smul,dotProduct_smul]


variable {J : Type} [Fintype J]

/-- The scalar hypotheses needed to use the adjoint relation at a point. -/
structure ScalarData (D : Equation J) (b : ℂ) : Prop where
  independent : ∀ q, D.eval q = 0 → q = 0
  reflect : ∀ τ : ℂ → ℂ, (∀ u, conj (τ (conj u - D.η)) = b * τ u) →
    Physical (D.withEigenvalue τ)

/-- The physical twist is exp(-iφ). -/
def twist (φ : ℝ) := Complex.exp (-Complex.I * (φ : ℂ))

theorem Weights.periodic_data (W : Weights) (L M : ℕ) (τ : ℂ → ℂ) (φ : ℝ) :
    ScalarData (periodic L M W.s W.c τ W.η (twist φ)) (twist φ)⁻¹ := by
  have hz : conj (twist φ) = (twist φ)⁻¹ := by
    simp [twist,← Complex.exp_conj,← Complex.exp_neg]
  refine ⟨W.periodic_indep L M τ _,fun f hf => ?_⟩
  exact periodic_physical (τ := f) W.symm L M hz (Complex.exp_ne_zero _) hf

theorem Weights.open_data (W : Weights) (L M : ℕ) (τ : ℂ → ℂ) (g h : ℝ) :
    ScalarData (openEnds L M W.s W.c τ W.η g h) 1 := by
  let f := W.symm
  have base := open_physical (τ := fun _ => 0) f L M g h (fun _ => map_zero _)
  refine ⟨W.open_indep L M τ g h,fun r hr => ⟨f.imaginary,base.basis,?_⟩⟩
  intro u
  have he : conj (conj u - W.η) = u + W.η := by
    rw [map_sub,starRingEnd_self_apply,f.imaginary,sub_neg_eq_add]
  have h₁ : conj (2 * (conj u - W.η) + 2 * W.η) = 2*u := by
    rw [map_add,map_mul,map_mul,conjugate_two,he,f.imaginary]; ring
  have h₂ : conj (2 * (conj u - W.η)) = 2*u + 2*W.η := by
    rw [map_mul,conjugate_two,he,mul_add]
  have h₃ : -conj (-(conj u - W.η) - W.η) = u := by
    rw [map_sub,map_neg,he,f.imaginary]; ring
  refine ⟨1,one_ne_zero,hr u,?_,?_⟩
  · simp only [Equation.withEigenvalue,openEnds,map_mul,← f.real_s,h₁,ends_reflect f,he,
      neg_add,map_pow,sub_add_cancel,starRingEnd_self_apply,one_mul]
    rw [sub_eq_add_neg (-u)]
  · simp only [Equation.withEigenvalue,openEnds,map_mul,← f.real_s,h₂,ends_reflect f,h₃,
      map_pow,he,one_mul]


/-- Scalar factors in a row, separated from the transfer matrix. -/
structure AnalyticFactors {K X : Type} [NontriviallyNormedField K]
    [NormedAlgebra K ℂ] [NormedAddCommGroup X] [NormedSpace K X]
    (E : X → Equation J) (x : X) : Prop where
  centre : ∀ u j, AnalyticAt K (fun t => (E t).P (2*u + (E t).η) j) x
  shifts : ∀ u j, AnalyticAt K (fun t =>
    (E t).a u * (E t).P (2*u - (E t).η) j +
    (E t).d u * (E t).P (2*u + 3*(E t).η) j) x

variable [DecidableEq J] [DecidableEq N]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {E : X → Equation J} {H : X → ℂ → Matrix N N ℂ} {U : Set X} {x y : X}

omit [DecidableEq J] [Fintype J] [Fintype N] in
theorem analytic_operators (hf : AnalyticFactors (K := ℂ) E x)
    (ha : ∀ u m n, AnalyticAt ℂ (fun t => H t u m n) x)
    (u : ℂ) (j : J) (m n : N) :
    AnalyticAt ℂ (fun t => (E t).operators (H t) u j m n) x := by
  simp only [Equation.operators,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((hf.centre u j).mul (ha u m n)).sub ((hf.shifts u j).mul analyticAt_const)

/-- Fixed parameter. Reflection of the eigenvalue is deduced from the
matrix adjoint at the target only. -/
theorem real_TQ_adjoint (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t))
    {τ : ℂ → ℂ} {v : N → ℂ} (hne : v ≠ 0) (hv : ∀ u, H y u *ᵥ v = τ u • v)
    {b : ℂ} (hw : ScalarData (E y) b)
    (hadj : ∀ u, (H y (conj u - (E y).η))ᴴ = b • H y u) :
    ∃ q, ((E y).withEigenvalue τ).RealSolution q :=
  real_TQ hU hx hy (fun t ht => analytic_operators (hf t ht) (ha t ht))
    h hne hv hw.independent (hw.reflect τ (reflection_of_adjoint hne hv hadj))

/-- One-parameter assertion with the matrix adjoint and pointwise
analyticity of the transfer eigenvalues on a common neighbourhood. -/
theorem analytic_TQ_adjoint [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    (hU : IsPreconnected U) (hx : x ∈ U)
    (hf : ∀ t ∈ U, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t ∈ U, ∀ u m n, AnalyticAt ℂ (fun z => H z u m n) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t))
    {s : ℝ} {p : ℝ → X} {f : ℝ → ℂ → ℂ}
    (hl : ∀ᶠ t in 𝓝 s, p t ∈ U ∧ ∃ v ≠ 0, ∀ u, H (p t) u *ᵥ v = f t u • v)
    (hp : AnalyticAt ℝ p s)
    (hev : ∀ᶠ t in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => f z u) t)
    (hw : ∀ᶠ t in 𝓝 s, ∃ b, ScalarData (E (p t)) b ∧
      ∀ u, (H (p t) (conj u - (E (p t)).η))ᴴ = b • H (p t) u) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ t in 𝓝 s,
      AnalyticAt ℝ q t ∧ q t j = 1 ∧ ((E (p t)).withEigenvalue (f t)).RealSolution (q t) := by
  refine analytic_TQ hU hx (fun t ht => analytic_operators (hf t ht) (ha t ht)) h
    (hl.filter_mono nhdsWithin_le_nhds) ?_ ?_ ?_
  · filter_upwards [hl,hp.eventually_analyticAt,hev] with t ht hp' he u j
    have h₁ := ((hf _ ht.1).centre u j).restrictScalars (𝕜 := ℝ)
    have h₂ := ((hf _ ht.1).shifts u j).restrictScalars (𝕜 := ℝ)
    exact ((he u).mul (h₁.comp hp')).sub (h₂.comp hp')
  · filter_upwards [hw] with t ht
    obtain ⟨b,hb,_⟩ := ht
    exact hb.independent
  · filter_upwards [hl,hw] with t ht he
    obtain ⟨_,v,hv,heq⟩ := ht
    obtain ⟨b,hb,hadj⟩ := he
    exact hb.reflect _ (reflection_of_adjoint hv heq hadj)

end XXZ.AnnalsGibbs.Q
