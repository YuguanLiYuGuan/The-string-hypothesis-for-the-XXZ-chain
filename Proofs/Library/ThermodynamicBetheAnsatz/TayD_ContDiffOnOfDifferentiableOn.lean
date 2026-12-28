import AnnalsGibbs.ClaudeTBATayA
import AnnalsGibbs.ClaudeTBAElimA
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
The mixed derivative on the left side of (3.19) is the usual one.

`Taylor.mixed` differentiates in β_1 at β_1 = 0, then in β_2, and so on.  For a function with n continuous derivatives at 0 this
is the n-th Fréchet derivative at 0 evaluated on the coordinate vectors; the last argument of `iteratedFDeriv` is the direction
of the first differentiation, so the vectors appear in the order e_n, …, e_1.  A complex differentiable function on an open subset
of a finite-dimensional space has continuous derivatives of every order.  The function log Λ of (3.20) is complex differentiable
near zero displacements if the reduced transfer eigenvalues are holomorphic in the displacements, because Λ = 2 cosh(z/2) at zero.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA
namespace Taylor

section Standard
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The inclusion β ↦ (0, β) as a bounded linear map. -/
def consL (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ) : (Fin n → 𝕜) →L[𝕜] (Fin (n+1) → 𝕜) :=
  ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i)

theorem consL_apply {n : ℕ} (β : Fin n → 𝕜) : consL 𝕜 n β = (Fin.cons 0 β : Fin (n+1) → 𝕜) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem consL_single {n : ℕ} (i : Fin n) : consL 𝕜 n (Pi.single i 1) = Pi.single i.succ 1 := by
  rw [consL_apply]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [Fin.cons_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
  · rw [Fin.cons_succ]
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.succ_injective _ h')]

/-- The n-th derivative at a point of the composition with a bounded linear map, for a function with n continuous derivatives at
the image point. -/
theorem iteratedFDeriv_comp_clm {V V' : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
    (g : V →L[𝕜] V') {f : V' → E} {x : V} {n : ℕ} (hf : ContDiffAt 𝕜 n f (g x)) :
    iteratedFDeriv 𝕜 n (f ∘ g) x = (iteratedFDeriv 𝕜 n f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, hu, hxu, h⟩ := ContDiffWithinAt.contDiffOn' (s := univ) le_rfl (by simp) hf.contDiffWithinAt
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at h
  have hu' := hu.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hu hxu, ← iteratedFDerivWithin_of_isOpen n hu' hxu]
  exact g.iteratedFDerivWithin_comp_right h hu.uniqueDiffOn hu'.uniqueDiffOn hxu le_rfl

/-- **The mixed derivative is the usual one.**  If F has n continuous derivatives at 0, then `mixed n F` is the n-th derivative of
F at 0 on the coordinate vectors, with the derivative in the first variable taken first. -/
theorem mixed_eq_iteratedFDeriv : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, ContDiffAt 𝕜 n F 0 →
    mixed n F = iteratedFDeriv 𝕜 n F 0 fun i => Pi.single i.rev 1
  | 0, F, _ => by rw [iteratedFDeriv_zero_apply]; rfl
  | n+1, F, h => by
    have h1 : ContDiffAt 𝕜 n (fderiv 𝕜 F) 0 := h.fderiv_right (by simp)
    have h2 : ContDiffAt 𝕜 n (fun y => fderiv 𝕜 F y (Pi.single 0 1)) (consL 𝕜 n 0) := by
      rw [map_zero]; exact h1.clm_apply contDiffAt_const
    have h3 : d1 F =ᶠ[𝓝 0] (fun y => fderiv 𝕜 F y (Pi.single 0 1)) ∘ consL 𝕜 n := by
      have h4 : ∀ᶠ y in 𝓝 0, DifferentiableAt 𝕜 F y :=
        (h.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
      filter_upwards [tendsto_cons.eventually h4] with β hβ
      have h5 : HasDerivAt (fun s : 𝕜 => (Fin.cons s β : Fin (n+1) → 𝕜)) (Pi.single 0 1) 0 := by
        refine hasDerivAt_pi.2 fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hasDerivAt_id' (0:𝕜)
        · simpa using hasDerivAt_const (0:𝕜) (β i)
      rw [Function.comp_apply, consL_apply]
      exact (hβ.hasFDerivAt.comp_hasDerivAt (0:𝕜) h5).deriv
    have h5 : ContDiffAt 𝕜 n (d1 F) 0 := (h2.comp 0 (consL 𝕜 n).contDiff.contDiffAt).congr_of_eventuallyEq h3
    have h7 : iteratedFDeriv 𝕜 n (d1 F) 0 = iteratedFDeriv 𝕜 n ((fun y => fderiv 𝕜 F y (Pi.single 0 1)) ∘ consL 𝕜 n) 0 :=
      (Filter.EventuallyEq.iteratedFDeriv (𝕜 := 𝕜) h3 n).self_of_nhds
    have h6 : iteratedFDeriv 𝕜 n (fun y => fderiv 𝕜 F y (Pi.single 0 1)) 0 = _ :=
      (ContinuousLinearMap.apply 𝕜 E (Pi.single 0 1 : Fin (n+1) → 𝕜)).iteratedFDeriv_comp_left h1 le_rfl
    calc mixed (n+1) F = iteratedFDeriv 𝕜 n (d1 F) 0 fun i => Pi.single i.rev 1 := mixed_eq_iteratedFDeriv h5
      _ = iteratedFDeriv 𝕜 n (fun y => fderiv 𝕜 F y (Pi.single 0 1)) 0 fun i => Pi.single i.rev.succ 1 := by
        rw [h7, iteratedFDeriv_comp_clm _ h2, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
        simp only [consL_single]
      _ = _ := by
        rw [h6, iteratedFDeriv_succ_apply_right, Fin.rev_last]
        refine congrArg (fun m => iteratedFDeriv 𝕜 n (fderiv 𝕜 F) 0 m (Pi.single 0 1)) ?_
        funext i
        rw [Fin.init, Fin.rev_castSucc]

end Standard

section Holomorphic
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℂ W] [CompleteSpace W]

/-- A complex differentiable function on an open subset of a finite-dimensional space, with values in a Banach space, has
continuous derivatives of every order. -/
theorem contDiffOn_of_differentiableOn {U : Set V} (hU : IsOpen U) :
    ∀ (m : ℕ) {f : V → W}, DifferentiableOn ℂ f U → ContDiffOn ℂ m f U
  | 0, _, h => by rw [Nat.cast_zero]; exact contDiffOn_zero.2 h.continuousOn
  | m+1, f, h => by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨h, by simp, contDiffOn_clm_apply.2 fun v => ?_⟩
    refine contDiffOn_of_differentiableOn hU m ((differentiableOn_line hU h v).congr fun z hz => ?_)
    have h1 : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add z
    have h2 : HasFDerivAt f (fderiv ℂ f z) (z + (0:ℂ) • v) := by
      rw [zero_smul, add_zero]; exact (h.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    exact (h2.comp_hasDerivAt (0:ℂ) h1).deriv.symm

/-- For a function that is complex differentiable near 0 the mixed derivative is the usual one. -/
theorem mixed_eq_of_differentiable {n : ℕ} {F : (Fin n → ℂ) → W} (h : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β) :
    mixed n F = iteratedFDeriv ℂ n F 0 fun i => Pi.single i.rev 1 := by
  obtain ⟨U, hU, hUo, h0⟩ := _root_.eventually_nhds_iff.1 h
  exact mixed_eq_iteratedFDeriv
    ((contDiffOn_of_differentiableOn hUo n fun β hβ => (hU β hβ).differentiableWithinAt).contDiffAt (hUo.mem_nhds h0))

end Holomorphic
end Taylor

namespace Column
open Raw Taylor

/-- log Λ is complex differentiable near zero displacements if the reduced transfer eigenvalues are holomorphic in them. -/
theorem FusionData.logΛ_diff {ι : Type*} [Fintype ι] {ϕ : ℂ → ℂ} {k : ι → ℕ} {c : ι → ℝ} {t z : ℝ} {U : Set (ι → ℂ)}
    {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ} (H : FusionData ϕ t z k c U T Tr) (hd : Differentiable ℂ ϕ)
    (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t) (hk : ∀ ν, 1 ≤ k ν)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) :
    ∀ᶠ lam in 𝓝 0, DifferentiableAt ℂ (fun lam => Complex.log (LamV ϕ (t * Complex.I) k c Tr lam)) lam := by
  have h0 : LamV ϕ (t * Complex.I) k c Tr = fun lam => Tr 2 lam 0 *
      (∏ ν, ϕ (c ν + (k ν + 1 : ℕ) * (t * Complex.I)) * ϕ (c ν - (k ν + 1 : ℕ) * (t * Complex.I)))⁻¹ := by
    funext lam; exact div_eq_mul_inv _ _
  have h1 : ∀ᶠ lam in 𝓝 0, DifferentiableAt ℂ (LamV ϕ (t * Complex.I) k c Tr) lam := by
    filter_upwards [eventually_mem_nhds_iff.2 H.nhds] with lam h
    rw [h0]; exact ((hA 2 (by omega) 0).differentiableAt h).mul_const _
  have h2 : LamV ϕ (t * Complex.I) k c Tr 0 ∈ Complex.slitPlane := by
    rw [H.Lam_zero hd hz hk ht]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  filter_upwards [h1, h1.self_of_nhds.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h2)] with lam h h'
  exact h.clog h'

section Models
variable {z : ℝ} {n : ℕ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

/-- The left side of (3.19) at Δ = 1: log Λ is complex differentiable in β near 0, and its mixed derivative is the usual one. -/
theorem mixed_logΛ_isotropic (H : FusionData phiR 1 z (fun _ => 1) (fun _ => 0) U T Tr)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) {F : (Fin n → ℂ) → ℂ}
    (hF : F = fun β => Complex.log (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * β i)) :
    (∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β) ∧ mixed n F = iteratedFDeriv ℂ n F 0 fun i => Pi.single i.rev 1 := by
  have h1 := H.logΛ_diff phiR_diff phiR_im one_pos (fun _ => le_rfl) hA
  rw [show ((1:ℝ):ℂ) * Complex.I = Complex.I by simp] at h1
  have h2 : Differentiable ℂ fun β : Fin n → ℂ => fun i => 2 * Complex.I * β i :=
    differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  have h3 : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β := by
    rw [hF]
    filter_upwards [(h2.continuous.tendsto' 0 0 (by funext i; simp)).eventually h1] with β hβ
    exact DifferentiableAt.comp (g := fun lam => Complex.log (LamV phiR Complex.I (fun _ => 1) (fun _ => 0) Tr lam)) β hβ
      h2.differentiableAt
  exact ⟨h3, mixed_eq_of_differentiable h3⟩

/-- The left side of (3.19) for Δ > 1, with t = arcosh Δ and g = sinh t. -/
theorem mixed_logΛ_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (H : FusionData phiT (Real.arcosh Δ) z (fun _ => 1) (fun _ => 0) U T Tr)
    (hA : ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) {F : (Fin n → ℂ) → ℂ}
    (hF : F = fun β => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) Tr
      fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i)) :
    (∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β) ∧ mixed n F = iteratedFDeriv ℂ n F 0 fun i => Pi.single i.rev 1 := by
  have h1 := H.logΛ_diff phiT_diff phiT_im (Real.arcosh_pos hΔ) (fun _ => le_rfl) hA
  have h2 : Differentiable ℂ fun β : Fin n → ℂ => fun i => 2 * Complex.I * Real.sinh (Real.arcosh Δ) * β i :=
    differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  have h3 : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β := by
    rw [hF]
    filter_upwards [(h2.continuous.tendsto' 0 0 (by funext i; simp)).eventually h1] with β hβ
    exact DifferentiableAt.comp
      (g := fun lam => Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) (fun _ => 1) (fun _ => 0) Tr lam)) β hβ
      h2.differentiableAt
  exact ⟨h3, mixed_eq_of_differentiable h3⟩

end Models
end Column

#print axioms Taylor.mixed_eq_iteratedFDeriv
#print axioms Taylor.contDiffOn_of_differentiableOn
#print axioms Column.FusionData.logΛ_diff
#print axioms Column.mixed_logΛ_isotropic
#print axioms Column.mixed_logΛ_easyAxis
end XXZ.AnnalsGibbs.TBA
end
