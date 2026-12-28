import AnnalsGibbs.ClaudeTBARes
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Removal of a perturbation of a boundary parameter: the general facts

The facts of linear algebra used at a resonant value of the boundary parameter (11_resonance.tex:214-257).

* `IsPol d X`: X(λ) is a polynomial in λ of degree at most d with coefficients in a vector space.  `lagr_deriv` expresses its
  derivative at λ₀ by the values at d+1 distinct nodes, `interp_le` and `interp_tendsto` are the resulting estimate and limit in
  seminorms that depend on the length, and `interp_den` is the version with a common denominator.
* `eig_deriv`: if N(λ)ψ(λ) = (1-m(λ))v(λ)ψ(λ), ψ(λ) → ψ, v(λ) → v, m(λ₀) = 1 and N(λ₀) = 0, then N'(λ₀)ψ = -m'(λ₀) v ψ.
  `eig_zero`: N(λ₀) = 0 follows from the relation at the other values if the limits ψ span the space.
* `trN`, `wN`: the trace norm ‖X‖₁ = tr|X| on a finite-dimensional space and ‖X‖_ρ = ‖ρ^{1/2} X ρ^{1/2}‖₁.  `wN_diag`: for a
  common orthonormal eigenbasis of ρ and X it is the mean of the absolute eigenvalues of X.  `sand`: (3.6).
* `resonance_mean`: the argument at a resonant value for operators E_L(λ) on spaces that depend on the length L.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Res

/-! ### Interpolation -/

section Interp
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The polynomial Σ_{j≤d} λ^j x_j with coefficients in V. -/
def polV (d : ℕ) (x : ℕ → V) (l : ℂ) : V := ∑ j ∈ Finset.range (d+1), l^j • x j

/-- The derivative Σ_{j≤d} j λ^{j-1} x_j. -/
def polD (d : ℕ) (x : ℕ → V) (l : ℂ) : V := ∑ j ∈ Finset.range (d+1), ((j:ℂ) * l^(j-1)) • x j

/-- ℓ_i'(λ₀) for the Lagrange polynomials ℓ_i of the nodes v_i. -/
def lagD {d : ℕ} (v : Fin (d+1) → ℂ) (l₀ : ℂ) (i : Fin (d+1)) : ℂ :=
  (Polynomial.derivative (Lagrange.basis Finset.univ v i)).eval l₀

/-- The derivative at λ₀ of a polynomial of degree at most d in terms of its values at d+1 distinct nodes. -/
theorem lagr_deriv {d : ℕ} (x : ℕ → V) {v : Fin (d+1) → ℂ} (hv : Function.Injective v) (l₀ : ℂ) :
    polD d x l₀ = ∑ i, lagD v l₀ i • polV d x (v i) := by
  have h1 : ∀ j ∈ Finset.range (d+1), (j:ℂ) * l₀^(j-1) = ∑ i, lagD v l₀ i * v i ^ j := fun j hj => by
    have h2 : (Polynomial.X ^ j : Polynomial ℂ).degree < ((Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Finset.mem_range.1 hj
    have h3 := congrArg (fun f => (Polynomial.derivative f).eval l₀) (Lagrange.eq_interpolate (hv.injOn) h2)
    simp only [Lagrange.interpolate_apply, Polynomial.derivative_sum, Polynomial.eval_finsetSum, Polynomial.derivative_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold polD polV
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => by rw [h1 j hj, Finset.sum_smul]

/-- X is a polynomial of degree at most d with coefficients in V. -/
def IsPol (d : ℕ) (X : ℂ → V) : Prop := ∃ x : ℕ → V, ∀ l, X l = polV d x l

theorem IsPol.add {d : ℕ} {X Y : ℂ → V} (h : IsPol d X) (h' : IsPol d Y) : IsPol d fun l => X l + Y l := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨fun j => x j + y j, fun l => ?_⟩
  beta_reduce
  rw [hx, hy]
  unfold polV
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (smul_add _ _ _).symm

theorem IsPol.monomial {d k : ℕ} (h : k ≤ d) (y : V) : IsPol d fun l => l^k • y := by
  classical
  refine ⟨fun j => if j = k then y else 0, fun l => ?_⟩
  unfold polV
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun hk => (hk (Finset.mem_range.2 (by omega))).elim)]
  simp

theorem IsPol.sum {κ : Type*} (S : Finset κ) {d : ℕ} {X : κ → ℂ → V} (h : ∀ i ∈ S, IsPol d (X i)) :
    IsPol d fun l => ∑ i ∈ S, X i l := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun l => by simp [polV]⟩
  | insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).imp fun x hx l => ?_
    rw [← hx]
    beta_reduce
    rw [Finset.sum_insert hi]

/-- The product of a polynomial of degree at most n and a polynomial of degree at most d with coefficients in V. -/
theorem IsPol.smul {n d : ℕ} {f : Polynomial ℂ} (hf : f.natDegree ≤ n) {X : ℂ → V} (h : IsPol d X) :
    IsPol (n+d) fun l => f.eval l • X l := by
  obtain ⟨x, hx⟩ := h
  have h1 : IsPol (n+d) fun l => ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (d+1), l^(i+j) • (f.coeff i • x j) :=
    IsPol.sum _ fun i hi => IsPol.sum _ fun j hj =>
      IsPol.monomial (by have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj; omega) _
  refine h1.imp fun y hy l => ?_
  rw [← hy]
  beta_reduce
  rw [hx, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  unfold polV
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem IsPol.mono {d d' : ℕ} (h : d ≤ d') {X : ℂ → V} (hX : IsPol d X) : IsPol d' X := by
  have h1 := hX.smul (n := d' - d) (f := 1) (by simp)
  rw [Nat.sub_add_cancel h] at h1
  simpa using h1

theorem IsPol.const (y : V) : IsPol 0 fun _ => y := by simpa using IsPol.monomial (d := 0) (k := 0) le_rfl y

/-- The estimate of the derivative by interpolation at d+1 distinct nodes (11_resonance.tex:235-243). -/
theorem interp_le {d : ℕ} (x : ℕ → V) {v : Fin (d+1) → ℂ} (hv : Function.Injective v) (l₀ : ℂ) (p : Seminorm ℂ V) :
    p (polD d x l₀) ≤ ∑ i, ‖lagD v l₀ i‖ * p (polV d x (v i)) := by
  rw [lagr_deriv x hv]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => map_smul_eq_mul p _ _

/-- If polynomials of degree at most d tend to zero at d+1 distinct nodes, then so does their derivative at every point.  The
spaces and the seminorms may depend on the length. -/
theorem interp_tendsto {𝔉 : Filter ℕ} {V : ℕ → Type*} [∀ L, AddCommGroup (V L)] [∀ L, Module ℂ (V L)]
    (p : ∀ L, Seminorm ℂ (V L)) {d : ℕ} (x : ∀ L, ℕ → V L) {v : Fin (d+1) → ℂ} (hv : Function.Injective v)
    (h : ∀ i, Tendsto (fun L => p L (polV d (x L) (v i))) 𝔉 (𝓝 0)) (l₀ : ℂ) :
    Tendsto (fun L => p L (polD d (x L) l₀)) 𝔉 (𝓝 0) := by
  have h1 : Tendsto (fun L => ∑ i, ‖lagD v l₀ i‖ * p L (polV d (x L) (v i))) 𝔉 (𝓝 0) := by
    have h2 := tendsto_finsetSum Finset.univ fun i _ => (h i).const_mul ‖lagD v l₀ i‖
    simpa using h2
  exact squeeze_zero (fun L => apply_nonneg (p L) _) (fun L => interp_le (x L) hv l₀ (p L)) h1

end Interp

section Deriv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem polV_deriv (d : ℕ) (x : ℕ → V) (l : ℂ) : HasDerivAt (polV d x) (polD d x l) l := by
  unfold polV polD
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j l).smul_const (x j)

/-- **The version with a common denominator** (11_resonance.tex:227-243).  Let D(λ)E(λ) be a polynomial of degree at most d for
the values λ in Λ near λ₀, let D be continuous at λ₀ and D(λ₀) ≠ 0, and let E(λ₀) = 0.  Then E has the derivative
X'(λ₀)/D(λ₀) at λ₀ within Λ, and p(E'(λ₀)) ≤ Σ_i |ℓ_i'(λ₀)D(λ_i)/D(λ₀)| p(E(λ_i)) for d+1 distinct nodes λ_i. -/
theorem interp_den {Λ : Set ℂ} {l₀ : ℂ} (hl : l₀ ∈ Λ) {D : ℂ → ℂ} (hD : ContinuousWithinAt D Λ l₀) (D0 : D l₀ ≠ 0) {E : ℂ → V}
    (E0 : E l₀ = 0) {d : ℕ} {x : ℕ → V} (h : ∀ᶠ l in 𝓝[Λ] l₀, D l • E l = polV d x l) :
    HasDerivWithinAt E ((D l₀)⁻¹ • polD d x l₀) Λ l₀ ∧
      ∀ {v : Fin (d+1) → ℂ}, Function.Injective v → (∀ i, D (v i) • E (v i) = polV d x (v i)) → ∀ p : Seminorm ℂ V,
        p ((D l₀)⁻¹ • polD d x l₀) ≤ ∑ i, ‖lagD v l₀ i * D (v i) / D l₀‖ * p (E (v i)) := by
  have x0 : polV d x l₀ = 0 := by rw [← h.self_of_nhdsWithin hl, E0, smul_zero]
  constructor
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have h1 := ((polV_deriv d x l₀).hasDerivWithinAt (s := Λ))
    rw [hasDerivWithinAt_iff_tendsto_slope] at h1
    have h2 : Tendsto D (𝓝[Λ \ {l₀}] l₀) (𝓝 (D l₀)) := hD.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
    refine ((h2.inv₀ D0).smul h1).congr' ?_
    filter_upwards [nhdsWithin_mono _ sdiff_subset h, h2.eventually_ne D0] with l h3 h4
    rw [slope_def_module, slope_def_module, x0, E0, sub_zero, sub_zero, ← h3, smul_smul, smul_smul]
    congr 1
    field_simp
  · intro v hv hE p
    rw [map_smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (interp_le x hv l₀ p) (norm_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hE i, map_smul_eq_mul, norm_div, norm_mul, norm_inv]
    ring

/-! ### The derivative of an eigenvalue relation -/

theorem clm_tendsto {α : Type*} {𝔊 : Filter α} {f : α → V →L[ℂ] V} {g : α → V} {A : V →L[ℂ] V} {x : V}
    (hf : Tendsto f 𝔊 (𝓝 A)) (hg : Tendsto g 𝔊 (𝓝 x)) : Tendsto (fun a => f a (g a)) 𝔊 (𝓝 (A x)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).continuous.tendsto (A, x)).comp (hf.prodMk_nhds hg)

/-- **The derivative of the eigenvalue relation** (11_resonance.tex:245-255).  Let N(λ)ψ(λ) = (1-m(λ))v(λ)ψ(λ) along a filter that
converges to λ₀ within Λ, let ψ(λ) → ψ₀, v(λ) → v₀, and let m(λ₀) = 1, N(λ₀) = 0.  Then N'(λ₀)ψ₀ = -m'(λ₀)v₀ψ₀. -/
theorem eig_deriv {Λ : Set ℂ} {l₀ : ℂ} {𝔊 : Filter ℂ} [NeBot 𝔊] (h𝔊 : 𝔊 ≤ 𝓝[Λ \ {l₀}] l₀) {N : ℂ → V →L[ℂ] V}
    {N' : V →L[ℂ] V} (hN : HasDerivWithinAt N N' Λ l₀) (N0 : N l₀ = 0) {m : ℂ → ℂ} {m' : ℂ}
    (hm : HasDerivWithinAt m m' Λ l₀) (m0 : m l₀ = 1) {ψ : ℂ → V} {ψ₀ : V} (hψ : Tendsto ψ 𝔊 (𝓝 ψ₀)) {v : ℂ → ℂ} {v₀ : ℂ}
    (hv : Tendsto v 𝔊 (𝓝 v₀)) (h : ∀ᶠ l in 𝔊, N l (ψ l) = ((1 - m l) * v l) • ψ l) : N' ψ₀ = -(m' * v₀) • ψ₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hN hm
  have h1 : Tendsto (fun l => slope N l₀ l (ψ l)) 𝔊 (𝓝 (N' ψ₀)) := clm_tendsto (hN.mono_left h𝔊) hψ
  have h2 : Tendsto (fun l => (-(slope m l₀ l * v l)) • ψ l) 𝔊 (𝓝 (-(m' * v₀) • ψ₀)) :=
    (((hm.mono_left h𝔊).mul hv).neg).smul hψ
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [h] with l hl
  rw [slope_def_module, slope_def_module, N0, m0, sub_zero, smul_apply, hl, smul_smul]
  congr 1
  rw [smul_eq_mul]; ring

/-- If the relation N(λ)ψ_i(λ) = (1-m(λ))v_i(λ)ψ_i(λ) holds near λ₀ and the limits of the eigenvectors span the space, then
N(λ₀) = 0. -/
theorem eig_zero {ι : Type*} {Λ : Set ℂ} {l₀ : ℂ} {𝔊 : Filter ℂ} [NeBot 𝔊] (h𝔊 : 𝔊 ≤ 𝓝[Λ \ {l₀}] l₀) {N : ℂ → V →L[ℂ] V}
    (hN : ContinuousWithinAt N Λ l₀) {m : ℂ → ℂ} (hm : ContinuousWithinAt m Λ l₀) (m0 : m l₀ = 1) {ψ : ι → ℂ → V} {ψ₀ : ι → V}
    (hψ : ∀ i, Tendsto (ψ i) 𝔊 (𝓝 (ψ₀ i))) (span : Submodule.span ℂ (range ψ₀) = ⊤) {v : ι → ℂ → ℂ} {v₀ : ι → ℂ}
    (hv : ∀ i, Tendsto (v i) 𝔊 (𝓝 (v₀ i))) (h : ∀ i, ∀ᶠ l in 𝔊, N l (ψ i l) = ((1 - m l) * v i l) • ψ i l) : N l₀ = 0 := by
  have g1 : 𝔊 ≤ 𝓝[Λ] l₀ := h𝔊.trans (nhdsWithin_mono _ sdiff_subset)
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on_range span fun i => ?_)
  have h1 : Tendsto (fun l => N l (ψ i l)) 𝔊 (𝓝 (N l₀ (ψ₀ i))) := clm_tendsto (hN.tendsto.mono_left g1) (hψ i)
  have h2 : Tendsto (fun l => ((1 - m l) * v i l) • ψ i l) 𝔊 (𝓝 (((1 - m l₀) * v₀ i) • ψ₀ i)) :=
    ((tendsto_const_nhds.sub (hm.tendsto.mono_left g1)).mul (hv i)).smul (hψ i)
  rw [m0, sub_self, zero_mul, zero_smul] at h2
  exact tendsto_nhds_unique h1 (h2.congr' ((h i).mono fun l hl => hl.symm))

end Deriv

/-! ### Operators that are diagonal in an orthonormal basis -/

section Trace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The operator with the eigenvalues c_i in the orthonormal basis b_i. -/
def diagB (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) : V →L[ℂ] V := ∑ i, c i • InnerProductSpace.rankOne ℂ (b i) (b i)

theorem diagB_apply (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) (i : ι) : diagB b c (b i) = c i • b i := by
  classical
  unfold diagB
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, b.inner_eq_ite]
  simp

theorem ext_basis (b : OrthonormalBasis ι ℂ V) {X Y : V →L[ℂ] V} (h : ∀ i, X (b i) = Y (b i)) : X = Y :=
  ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by simpa using h i)

theorem eq_diagB (b : OrthonormalBasis ι ℂ V) {X : V →L[ℂ] V} {c : ι → ℂ} (h : ∀ i, X (b i) = c i • b i) : X = diagB b c :=
  ext_basis b fun i => by rw [h, diagB_apply]

theorem diagB_mul (b : OrthonormalBasis ι ℂ V) (c c' : ι → ℂ) : diagB b c * diagB b c' = diagB b fun i => c i * c' i :=
  eq_diagB b fun i => by rw [mul_apply_eq_comp, diagB_apply, map_smul, diagB_apply, smul_smul, mul_comm]

/-- tr X. -/
def trC (X : V →L[ℂ] V) : ℂ := LinearMap.trace ℂ V (X : V →ₗ[ℂ] V)

theorem trC_basis (b : OrthonormalBasis ι ℂ V) (X : V →L[ℂ] V) : trC X = ∑ i, ⟪b i, X (b i)⟫_ℂ :=
  LinearMap.trace_eq_sum_inner _ b

theorem trC_diagB (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) : trC (diagB b c) = ∑ i, c i := by
  rw [trC_basis b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagB_apply, inner_smul_right, b.inner_eq_one, mul_one]

theorem trC_comm (X Y : V →L[ℂ] V) : trC (X * Y) = trC (Y * X) := LinearMap.trace_mul_comm ℂ _ _

theorem trC_add (X Y : V →L[ℂ] V) : trC (X + Y) = trC X + trC Y := map_add (LinearMap.trace ℂ V) _ _

theorem trC_smul (c : ℂ) (X : V →L[ℂ] V) : trC (c • X) = c * trC X := map_smul (LinearMap.trace ℂ V) c _

theorem diagB_norm_le (b : OrthonormalBasis ι ℂ V) {c : ι → ℂ} (h : ∀ i, ‖c i‖ ≤ 1) : ‖diagB b c‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [← b.sum_sq_norm_inner_right (diagB b c x), ← b.sum_sq_norm_inner_right x]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ⟪b i, diagB b c x⟫_ℂ = c i * ⟪b i, x⟫_ℂ := by
    classical
    unfold diagB
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
      b.inner_eq_ite]
    simp
  rw [h1, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (h i))

theorem diagB_star [CompleteSpace V] (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) :
    star (diagB b c) = diagB b fun i => starRingEnd ℂ (c i) := by
  classical
  refine eq_diagB b fun i => InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
  rw [b.coe_toBasis, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, diagB_apply, inner_smul_left,
    inner_smul_right, b.inner_eq_ite]
  split_ifs with h
  · rw [h]
  · simp

theorem diagB_nonneg [CompleteSpace V] (b : OrthonormalBasis ι ℂ V) {c : ι → ℝ} (h : ∀ i, 0 ≤ c i) :
    0 ≤ diagB b fun i => (c i : ℂ) := by
  have h1 : diagB b (fun i => (c i : ℂ)) = star (diagB b fun i => (√(c i) : ℂ)) * diagB b fun i => (√(c i) : ℂ) := by
    rw [diagB_star, diagB_mul]
    congr 1
    funext i
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (h i)]
  rw [h1]
  exact star_mul_self_nonneg _

end Trace

/-! ### The trace norm -/

section Norm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The trace norm ‖X‖₁ = tr|X|, |X| = (X†X)^{1/2}. -/
def trN (X : V →L[ℂ] V) : ℝ := (trC (CFC.abs X)).re

/-- ‖X‖_ρ = ‖ρ^{1/2} X ρ^{1/2}‖₁ (11_resonance.tex:219). -/
def wN (ρ X : V →L[ℂ] V) : ℝ := trN (CFC.sqrt ρ * X * CFC.sqrt ρ)

theorem abs_diagB {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) :
    CFC.abs (diagB b c) = diagB b fun i => (‖c i‖ : ℂ) := by
  refine CFC.sqrt_unique ?_ (diagB_nonneg b fun i => norm_nonneg _)
  rw [diagB_star, diagB_mul, diagB_mul]
  congr 1
  funext i
  rw [Complex.conj_mul']
  ring

theorem trN_diagB {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (c : ι → ℂ) : trN (diagB b c) = ∑ i, ‖c i‖ := by
  unfold trN
  rw [abs_diagB, trC_diagB, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- **In a common orthonormal eigenbasis ψ_a of ρ and X the norm ‖X‖_ρ is the mean Σ_a ρ_a|x_a| of the absolute eigenvalues**
(03_gibbs.tex:184-185, 11_resonance.tex:256-257). -/
theorem wN_diag {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) {ρ X : V →L[ℂ] V} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hρ : ∀ i, ρ (b i) = (p i : ℂ) • b i) {c : ι → ℂ} (hX : ∀ i, X (b i) = c i • b i) : wN ρ X = ∑ i, p i * ‖c i‖ := by
  have h1 : CFC.sqrt ρ = diagB b fun i => (√(p i) : ℂ) := by
    refine CFC.sqrt_unique ?_ (diagB_nonneg b fun i => Real.sqrt_nonneg _)
    rw [diagB_mul, eq_diagB b hρ]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  unfold wN
  rw [h1, eq_diagB b hX, diagB_mul, diagB_mul, trN_diagB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linear_combination ‖c i‖ * Real.mul_self_sqrt (hp i)

section Dual
variable [FiniteDimensional ℂ V]

/-- An orthonormal eigenbasis of |Y|. -/
theorem abs_eigen (Y : V →L[ℂ] V) : ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V) (t : Fin (Module.finrank ℂ V) → ℝ),
    (∀ k, 0 ≤ t k) ∧ (∀ k, CFC.abs Y (e k) = (t k : ℂ) • e k) ∧ ∀ x y, ⟪Y x, Y y⟫_ℂ = ⟪CFC.abs Y x, CFC.abs Y y⟫_ℂ := by
  have h0 := ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.abs_nonneg Y)
  have h1 : ((CFC.abs Y : V →L[ℂ] V) : V →ₗ[ℂ] V).IsPositive := h0
  refine ⟨h1.isSymmetric.eigenvectorBasis rfl, h1.isSymmetric.eigenvalues rfl, h1.nonneg_eigenvalues rfl,
    fun k => h1.isSymmetric.apply_eigenvectorBasis rfl k, fun x y => ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, ← CFC.abs_mul_abs,
    mul_apply_eq_comp]
  exact (h1.isSymmetric x _).symm

theorem trN_eigen {Y : V →L[ℂ] V} {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℂ V} {t : ι → ℝ}
    (h : ∀ k, CFC.abs Y (e k) = (t k : ℂ) • e k) : trN Y = ∑ k, t k := by
  unfold trN
  rw [eq_diagB e h, trC_diagB, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- |tr(UY)| ≤ ‖U‖ ‖Y‖₁. -/
theorem tr_le (U Y : V →L[ℂ] V) : ‖trC (U * Y)‖ ≤ ‖U‖ * trN Y := by
  obtain ⟨e, t, h0, h1, h2⟩ := abs_eigen Y
  have h3 : ∀ k, ‖Y (e k)‖ = t k := fun k => by
    have h4 := h2 (e k) (e k)
    rw [h1, inner_smul_left, inner_smul_right, e.inner_eq_one, Complex.conj_ofReal, mul_one, ← Complex.ofReal_mul] at h4
    have h5 : ‖Y (e k)‖ ^ 2 = t k ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h4, sq]; exact Complex.ofReal_re _
    exact (sq_eq_sq₀ (norm_nonneg _) (h0 k)).1 h5
  rw [trC_basis e, trN_eigen h1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_apply_eq_comp]
  calc ‖⟪e k, U (Y (e k))⟫_ℂ‖ ≤ ‖e k‖ * ‖U (Y (e k))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖U‖ * ‖Y (e k)‖) := by
        rw [e.norm_eq_one]; exact mul_le_mul_of_nonneg_left (U.le_opNorm _) zero_le_one
    _ = ‖U‖ * t k := by rw [one_mul, h3]

/-- The bound is attained for some U with ‖U‖ ≤ 1 (the polar decomposition). -/
theorem tr_att (Y : V →L[ℂ] V) : ∃ U : V →L[ℂ] V, ‖U‖ ≤ 1 ∧ trC (U * Y) = (trN Y : ℂ) := by
  classical
  obtain ⟨e, t, h0, h1, h2⟩ := abs_eigen Y
  have h3 : ∀ k l, ⟪Y (e k), Y (e l)⟫_ℂ = if k = l then (t k : ℂ) ^ 2 else 0 := fun k l => by
    rw [h2, h1, h1, inner_smul_left, inner_smul_right, e.inner_eq_ite, Complex.conj_ofReal]
    split_ifs with h
    · rw [h]; ring
    · simp
  let f : Fin (Module.finrank ℂ V) → V := fun k => (t k : ℂ)⁻¹ • Y (e k)
  have h4 : Orthonormal ℂ fun k : {k // t k ≠ 0} => f k := by
    rw [orthonormal_iff_ite]
    intro k l
    have hk := k.2
    have hl := l.2
    change ⟪(t k : ℂ)⁻¹ • Y (e k), (t l : ℂ)⁻¹ • Y (e l)⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, h3, map_inv₀, Complex.conj_ofReal]
    by_cases h : k = l
    · subst h
      have : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
      rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp
    · rw [ite_eq_right (fun h5 => h (Subtype.ext h5)), ite_eq_right h]; simp
  let U : V →L[ℂ] V := ∑ k, InnerProductSpace.rankOne ℂ (e k) (f k)
  have h5 : ∀ x k, ⟪e k, U x⟫_ℂ = ⟪f k, x⟫_ℂ := fun x k => by
    simp only [U, sum_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right, e.inner_eq_ite]
    simp
  refine ⟨U, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_, ?_⟩
  · rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [← e.sum_sq_norm_inner_right (U x)]
    simp only [h5]
    refine le_trans (le_of_eq ?_) (h4.sum_inner_products_le (x := x) (s := Finset.univ))
    have h6 : ∑ k ∈ Finset.univ.filter (fun k => t k ≠ 0), ‖⟪f k, x⟫_ℂ‖ ^ 2 = ∑ k, ‖⟪f k, x⟫_ℂ‖ ^ 2 :=
      Finset.sum_filter_of_ne fun k _ hk h => hk (by simp [f, h])
    rw [← h6, Finset.sum_subtype (p := fun k => t k ≠ 0) _ (by simp)]
  · rw [trC_basis e, trN_eigen h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, h5]
    change ⟪(t k : ℂ)⁻¹ • Y (e k), Y (e k)⟫_ℂ = _
    rw [inner_smul_left, h3, ite_eq_left rfl, map_inv₀, Complex.conj_ofReal]
    by_cases h : t k = 0
    · simp [h]
    · have : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      field_simp

theorem trN_nonneg (Y : V →L[ℂ] V) : 0 ≤ trN Y := by
  obtain ⟨e, t, h0, h1, -⟩ := abs_eigen Y
  rw [trN_eigen h1]; exact Finset.sum_nonneg fun k _ => h0 k

theorem trN_add_le (X Y : V →L[ℂ] V) : trN (X + Y) ≤ trN X + trN Y := by
  obtain ⟨U, h1, h2⟩ := tr_att (X + Y)
  have h3 : trN (X + Y) = ‖trC (U * (X + Y))‖ := by
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (trN_nonneg _)]
  rw [h3, mul_add, trC_add]
  have h4 : ∀ Z : V →L[ℂ] V, ‖trC (U * Z)‖ ≤ trN Z := fun Z =>
    (tr_le U Z).trans (mul_le_of_le_one_left (trN_nonneg Z) h1)
  exact (norm_add_le _ _).trans (add_le_add (h4 X) (h4 Y))

theorem trN_smul (c : ℂ) (X : V →L[ℂ] V) : trN (c • X) = ‖c‖ * trN X := by
  obtain ⟨e, t, h0, h1, -⟩ := abs_eigen X
  have h2 : ∀ k, CFC.abs (c • X) (e k) = ((‖c‖ * t k : ℝ) : ℂ) • e k := fun k => by
    rw [CFC.abs_smul, smul_apply, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    simp
  rw [trN_eigen h2, trN_eigen h1, Finset.mul_sum]

/-- X ↦ ‖X‖_ρ is a seminorm. -/
def wS (ρ : V →L[ℂ] V) : Seminorm ℂ (V →L[ℂ] V) :=
  Seminorm.of (wN ρ) (fun X Y => by unfold wN; rw [mul_add, add_mul]; exact trN_add_le _ _)
    fun c X => by unfold wN; rw [mul_smul_comm, smul_mul_assoc, trN_smul]

/-- **(3.6).**  If ρ ≤ Cρ' for two positive operators, ρ' invertible, then ‖ρ^{1/2}Aρ^{1/2}‖₁ ≤ C‖ρ'^{1/2}Aρ'^{1/2}‖₁
(03_gibbs.tex:177-183). -/
theorem sand {ρ ρ' : V →L[ℂ] V} (h0 : 0 ≤ ρ) (h0' : 0 ≤ ρ') (hu : IsUnit ρ') {C : ℝ} (hC : 0 ≤ C) (h : ρ ≤ (C : ℂ) • ρ')
    (A : V →L[ℂ] V) : wN ρ A ≤ C * wN ρ' A := by
  set R := CFC.sqrt ρ with hR
  set R' := CFC.sqrt ρ' with hR'
  have R0 : IsSelfAdjoint R := (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have R0' : IsSelfAdjoint R' := (CFC.sqrt_nonneg ρ').isSelfAdjoint
  have R1 : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ h0
  have R1' : R' * R' = ρ' := CFC.sqrt_mul_sqrt_self ρ' h0'
  obtain ⟨u, hu'⟩ : IsUnit R' := (CFC.isUnit_sqrt_iff ρ' h0').2 hu
  set S : V →L[ℂ] V := ↑u⁻¹ with hS
  have s1 : S * R' = 1 := by rw [← hu', hS]; exact u.inv_mul
  have s2 : R' * S = 1 := by rw [← hu', hS]; exact u.mul_inv
  have S0 : star S = S := by
    have h1 : star S * R' = 1 := by
      have := congrArg star s2
      rwa [star_mul, R0'.star_eq, star_one] at this
    calc star S = star S * (R' * S) := by rw [s2, mul_one]
      _ = S := by rw [← mul_assoc, h1, one_mul]
  have sq : ∀ {T : V →L[ℂ] V} (_ : IsSelfAdjoint T) (y : V), ‖T y‖ ^ 2 = (⟪(T * T) y, y⟫_ℂ).re := fun {T} hT y => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    rfl
  -- the operator K = ρ^{1/2} ρ'^{-1/2}
  have K1 : ‖R * S‖ ≤ √C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun x => ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))
    have h1 := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_left (S x)
    rw [sub_apply, inner_sub_left, map_sub, smul_apply, inner_smul_left, Complex.conj_ofReal] at h1
    have h2 : ‖R' (S x)‖ ^ 2 = ‖x‖ ^ 2 := by rw [← mul_apply_eq_comp, s2, one_apply_eq_self]
    rw [mul_pow, Real.sq_sqrt hC, mul_apply_eq_comp, sq R0, R1, ← h2, sq R0', R1']
    have h3 : RCLike.re ((C:ℂ) * ⟪ρ' (S x), S x⟫_ℂ) = C * (⟪ρ' (S x), S x⟫_ℂ).re := Complex.re_ofReal_mul _ _
    rw [h3] at h1
    exact sub_nonneg.1 h1
  have K2 : R * A * R = (R * S) * (R' * A * R') * star (R * S) := by
    rw [star_mul, S0, R0.star_eq]
    calc R * A * R = R * (S * R') * A * (R' * S) * R := by rw [s1, s2, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]
  obtain ⟨U, h1, h2⟩ := tr_att (R * A * R)
  have h3 : trC (U * (R * A * R)) = trC (star (R * S) * U * (R * S) * (R' * A * R')) := by
    rw [K2, ← mul_assoc, trC_comm]
    simp only [mul_assoc]
  have h4 : wN ρ A = ‖trC (U * (R * A * R))‖ := by
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (trN_nonneg _)]
    rfl
  rw [h4, h3]
  refine (tr_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (trN_nonneg _))
  calc ‖star (R * S) * U * (R * S)‖ ≤ ‖star (R * S)‖ * ‖U‖ * ‖R * S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ √C * 1 * √C := by
        rw [norm_star]
        exact mul_le_mul (mul_le_mul K1 h1 (norm_nonneg _) (Real.sqrt_nonneg C)) K1 (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg C) zero_le_one)
    _ = C := by rw [mul_one, Real.mul_self_sqrt hC]

end Dual

end Norm

/-! ### The argument at a resonant value -/

/-- A set that has points in every punctured neighbourhood of λ₀ contains d+1 distinct points. -/
theorem exists_nodes {Λ : Set ℂ} {l₀ : ℂ} {S : Set ℂ} (hS : ∃ᶠ l in 𝓝[Λ \ {l₀}] l₀, l ∈ S) (d : ℕ) :
    ∃ v : Fin (d+1) → ℂ, Function.Injective v ∧ ∀ i, v i ∈ S := by
  have h1 : S.Infinite := by
    intro hf
    have h2 : (S \ {l₀})ᶜ ∈ 𝓝 l₀ := (hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    refine hS ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with l h5 h6 h4
    exact h5 ⟨h4, h6.2⟩
  exact ⟨fun i => h1.natEmbedding S i, fun i j h => Fin.ext ((h1.natEmbedding S).injective (Subtype.ext h)),
    fun i => (h1.natEmbedding S i).2⟩

/-- **The argument at a resonant value λ₀** (11_resonance.tex:214-257).  The operators E_L(λ) = N_*(λ)/(rL) - (1-m(λ))𝒫 act on
finite-dimensional spaces V_L, and L runs through a set S of lengths.  Let

* D(λ)E_L(λ) be a polynomial of degree at most d for the values λ ≠ λ₀ in Λ near λ₀, with D and d independent of L, D(λ₀) ≠ 0;
* E_L(λ)ψ_a(λ) = (1-m(λ))v_a(λ)ψ_a(λ), where, as λ → λ₀ along a filter for each L, ψ_a(λ) tends to an orthonormal basis b_a
  and v_a(λ) → v_a;  m(λ₀) = 1, m'(λ₀) ≠ 0;
* the state ρ₀ be diagonal in the basis b_a with the eigenvalues p_a;
* ‖E_L(λ)‖_{ρ₀} → 0 as L → ∞ for values λ ≠ λ₀ in Λ arbitrarily close to λ₀.

Then Σ_a p_a|v_a| → 0. -/
theorem resonance_mean {𝔉 : Filter ℕ} {V : ℕ → Type*} [∀ L, NormedAddCommGroup (V L)] [∀ L, InnerProductSpace ℂ (V L)]
    [∀ L, CompleteSpace (V L)] [∀ L, FiniteDimensional ℂ (V L)] {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    (b : ∀ L, OrthonormalBasis (ι L) ℂ (V L)) {S : Set ℕ} (h𝔉 : S ∈ 𝔉) {Λ : Set ℂ} {l₀ : ℂ}
    {ρ₀ : ∀ L, V L →L[ℂ] V L} {p : ∀ L, ι L → ℝ} (hp : ∀ L a, 0 ≤ p L a)
    (hρ : ∀ L ∈ S, ∀ a, ρ₀ L (b L a) = (p L a : ℂ) • b L a)
    {E : ∀ L, ℂ → V L →L[ℂ] V L} {D : ℂ → ℂ} (hD : ContinuousWithinAt D Λ l₀) (D0 : D l₀ ≠ 0) {d : ℕ}
    {x : ∀ L, ℕ → V L →L[ℂ] V L} (hx : ∀ᶠ l in 𝓝[Λ \ {l₀}] l₀, ∀ L ∈ S, D l • E L l = polV d (x L) l)
    {m : ℂ → ℂ} {m' : ℂ} (hm : HasDerivWithinAt m m' Λ l₀) (m0 : m l₀ = 1) (hm' : m' ≠ 0)
    {𝔊 : ℕ → Filter ℂ} (hb : ∀ L ∈ S, NeBot (𝔊 L)) (h𝔊 : ∀ L ∈ S, 𝔊 L ≤ 𝓝[Λ \ {l₀}] l₀) {ψ : ∀ L, ι L → ℂ → V L}
    (hψ : ∀ L ∈ S, ∀ a, Tendsto (ψ L a) (𝔊 L) (𝓝 (b L a))) {v : ∀ L, ι L → ℂ → ℂ} {v₀ : ∀ L, ι L → ℂ}
    (hv : ∀ L ∈ S, ∀ a, Tendsto (v L a) (𝔊 L) (𝓝 (v₀ L a)))
    (he : ∀ L ∈ S, ∀ a, ∀ᶠ l in 𝔊 L, E L l (ψ L a l) = ((1 - m l) * v L a l) • ψ L a l)
    (hE : ∃ᶠ l in 𝓝[Λ \ {l₀}] l₀, Tendsto (fun L => wN (ρ₀ L) (E L l)) 𝔉 (𝓝 0)) :
    Tendsto (fun L => ∑ a, p L a * ‖v₀ L a‖) 𝔉 (𝓝 0) := by
  obtain ⟨u, hu, hS⟩ := exists_nodes (S := {l | (∀ L ∈ S, D l • E L l = polV d (x L) l) ∧
    Tendsto (fun L => wN (ρ₀ L) (E L l)) 𝔉 (𝓝 0)}) ((hE.and_eventually hx).mono fun l h => ⟨h.2, h.1⟩) d
  have h1 : ∀ i, Tendsto (fun L => wS (ρ₀ L) (polV d (x L) (u i))) 𝔉 (𝓝 0) := fun i => by
    have h2 := (hS i).2.const_mul ‖D (u i)‖
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h𝔉] with L hL
    rw [← (hS i).1 L hL, map_smul_eq_mul]
    rfl
  have h2 := interp_tendsto (fun L => wS (ρ₀ L)) x hu h1 l₀
  have h3 : ∀ᶠ L in 𝔉, wS (ρ₀ L) (polD d (x L) l₀) = ‖m' * D l₀‖ * ∑ a, p L a * ‖v₀ L a‖ := by
    filter_upwards [h𝔉] with L hL
    have := hb L hL
    have hD' : Tendsto D (𝔊 L) (𝓝 (D l₀)) := hD.tendsto.mono_left ((h𝔊 L hL).trans (nhdsWithin_mono _ sdiff_subset))
    have h4 : ∀ a, ∀ᶠ l in 𝔊 L, polV d (x L) l (ψ L a l) = ((1 - m l) * (D l * v L a l)) • ψ L a l := fun a => by
      filter_upwards [he L hL a, h𝔊 L hL hx] with l h5 h6
      rw [← h6 L hL, smul_apply, h5, smul_smul]
      congr 1
      ring
    have hv' : ∀ a, Tendsto (fun l => D l * v L a l) (𝔊 L) (𝓝 (D l₀ * v₀ L a)) := fun a => hD'.mul (hv L hL a)
    have span : Submodule.span ℂ (range fun a => b L a) = ⊤ := by
      have := (b L).toBasis.span_eq
      rwa [(b L).coe_toBasis] at this
    have hN := (polV_deriv d (x L) l₀).hasDerivWithinAt (s := Λ)
    have N0 : polV d (x L) l₀ = 0 := eig_zero (h𝔊 L hL) hN.continuousWithinAt hm.continuousWithinAt m0 (hψ L hL) span hv' h4
    have h7 : ∀ a, polD d (x L) l₀ (b L a) = -(m' * (D l₀ * v₀ L a)) • b L a := fun a =>
      eig_deriv (h𝔊 L hL) hN N0 hm m0 (hψ L hL a) (hv' a) (h4 a)
    have h8 := wN_diag (b L) (hp L) (hρ L hL) h7
    change wN (ρ₀ L) (polD d (x L) l₀) = _
    rw [h8, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul]
    ring
  have h4 : ‖m' * D l₀‖ ≠ 0 := norm_ne_zero_iff.2 (mul_ne_zero hm' D0)
  have h5 := (h2.congr' h3).const_mul ‖m' * D l₀‖⁻¹
  rw [mul_zero] at h5
  exact h5.congr fun L => by rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]

#print axioms interp_tendsto
#print axioms interp_den
#print axioms eig_deriv
#print axioms eig_zero
#print axioms wN_diag
#print axioms tr_att
#print axioms sand
#print axioms resonance_mean

end XXZ.AnnalsGibbs.TBA.Res
