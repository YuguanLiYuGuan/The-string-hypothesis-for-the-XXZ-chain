import AnnalsGibbs.ClaudeTBATayP5
import AnnalsGibbs.ClaudeTBATayD

/-!
The left side of (3.19) at rational angles is the usual mixed derivative (05_column.tex:50-65, 08_easyplane.tex:307-325).

By the exact relations of the elimination log Λ(λ) = f(Σ_ν S_ν(λ_ν)) near zero displacements, where f is analytic near 0 and
S_ν(λ_ν) is the source of the pair ν.  The sources are holomorphic in the uniform norm, so log Λ is holomorphic near λ = 0.  This
uses only the properties `FusionP`: at a rational angle no condition on the dependence of the reduced eigenvalues on λ is added.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction Metric
open scoped Topology Real Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Taylor

namespace Tay
variable {α : ℝ} {J : ℕ}

/-- The source of one pair is holomorphic in its displacement near zero, in the uniform norm. -/
theorem srcP_diff (hC : Complete α J) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) (x₀ : ℝ) :
    ∀ᶠ lam in 𝓝 (0:ℂ), DifferentiableAt ℂ (srcP α J k x₀) lam := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (pair_good hC hk1 hk2 x₀)
  have h1 : ∀ i : Fin J, ∀ᶠ lam in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun l => RC α J k x₀ l i) lam := fun i =>
    eventually_toB hr (fun l hl => (h l hl i).1.1) (fun l hl x => ((h l hl i).1.2 x).1)
      fun x l hl => ((h l hl i).1.2 x).2.differentiableWithinAt
  have h2 : ∀ i : Fin J, ∀ᶠ lam in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun l => BC α J k x₀ l i) lam := fun i =>
    eventually_toB hr (fun l hl => (h l hl i).2.1) (fun l hl x => ((h l hl i).2.2 x).1)
      fun x l hl => ((h l hl i).2.2 x).2.differentiableWithinAt
  filter_upwards [Filter.eventually_all.2 h1, Filter.eventually_all.2 h2] with lam h3 h4
  have h5 : DifferentiableAt ℂ (RC α J k x₀) lam := differentiableAt_pi.2 h3
  have h6 : DifferentiableAt ℂ (BC α J k x₀) lam := differentiableAt_pi.2 h4
  exact (h6.sub ((KC α J).differentiableAt.comp lam h5)).prodMk ((ellC α J).differentiableAt.comp lam h5)

section Family
variable {ι : Type*} [Fintype ι] {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {L : (ι → ℂ) → ℂ} {X : (ι → ℂ) → TabC J}
  {S : ι → ℂ → TabC J × ℂ}

/-- If the sources of the pairs are holomorphic near zero, then log Λ is holomorphic in all displacements near zero. -/
theorem Family.diff (hC : Complete α J) (F : Family α J z k x₀ L X S)
    (hS : ∀ ν, ∀ᶠ l in 𝓝 (0:ℂ), DifferentiableAt ℂ (S ν) l) : ∀ᶠ lam in 𝓝 0, DifferentiableAt ℂ L lam := by
  obtain ⟨f, hf, h1, -, -⟩ := exists_table hC z
  have h3 : ∀ᶠ lam : ι → ℂ in 𝓝 0, ∀ ν, DifferentiableAt ℂ (S ν) (lam ν) :=
    Filter.eventually_all.2 fun ν => ((continuous_apply ν).tendsto' 0 0 rfl).eventually (hS ν)
  have h4 : Tendsto (fun lam : ι → ℂ => ∑ ν, S ν (lam ν)) (𝓝 0) (𝓝 0) := by
    have h5 : ∀ ν, Tendsto (fun lam : ι → ℂ => S ν (lam ν)) (𝓝 0) (𝓝 0) := fun ν => by
      obtain ⟨s, hs, -⟩ := F.deriv ν
      have h6 := hs.continuousAt.tendsto
      rw [F.zero ν] at h6
      exact h6.comp ((continuous_apply ν).tendsto' 0 0 rfl)
    simpa using tendsto_finsetSum Finset.univ fun ν _ => h5 ν
  filter_upwards [(F.map h1).eventually_nhds, h3, h4.eventually (hf.eventually (by simp))] with lam a1 a2 a3
  have a4 : DifferentiableAt ℂ (fun lam : ι → ℂ => ∑ ν, S ν (lam ν)) lam :=
    DifferentiableAt.fun_sum fun ν _ => (a2 ν).comp lam (differentiable_apply ν).differentiableAt
  exact ((a3.differentiableAt (by simp)).comp lam a4).congr_of_eventuallyEq a1

end Family
end Tay

section Mixed
variable {α : ℝ} {J p : ℕ} {z : ℝ}

/-- **log Λ is holomorphic near zero displacements at a rational angle**, for any finite family of pairs, by the exact relations
of the elimination. -/
theorem FusionP.logΛ_diff {ι : Type*} [Fintype ι] {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}
    (H : FusionP α J p z k x₀ U T Tr) (hC : Complete α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) :
    ∀ᶠ lam in 𝓝 0, DifferentiableAt ℂ (fun lam => Complex.log (LamP α k x₀ Tr lam)) lam :=
  (Tay.family_plane H hC hp hk).diff hC fun ν => Tay.srcP_diff hC (hk ν).1 (hk ν).2 (x₀ ν)

/-- **The left side of the first line of (3.19) at a rational angle**: log Λ is complex differentiable in β near 0, and its mixed
derivative is the usual one, the n-th derivative at 0 on the coordinate vectors. -/
theorem mixed_logΛ_rational (hC : Complete α J) (hp : dimD α J * α = p) {n : ℕ} {U : Set (Fin n → ℂ)}
    {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ} (H : FusionP α J p z (fun _ => 1) (fun _ => 0) U T Tr) {F : (Fin n → ℂ) → ℂ}
    (hF : F = fun β => Complex.log (LamP α (fun _ => 1) (fun _ => 0) Tr fun i => 2 * Complex.I * Real.sin (π * α) * β i)) :
    (∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β) ∧ mixed n F = iteratedFDeriv ℂ n F 0 fun i => Pi.single i.rev 1 := by
  have h2 : Differentiable ℂ fun β : Fin n → ℂ => fun i => 2 * Complex.I * Real.sin (π * α) * β i :=
    differentiable_pi.2 fun i => (differentiable_apply i).const_mul _
  have h3 : ∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β := by
    rw [hF]
    filter_upwards [(h2.continuous.tendsto' 0 0 (by funext i; simp)).eventually
      (H.logΛ_diff hC hp fun _ => ⟨le_rfl, hC.one_le⟩)] with β hβ
    exact DifferentiableAt.comp (g := fun lam => Complex.log (LamP α (fun _ => 1) (fun _ => 0) Tr lam)) β hβ h2.differentiableAt
  exact ⟨h3, mixed_eq_of_differentiable h3⟩

/-- **The left side of the second line of (3.19) at a rational angle**, for one pair of dimension D_k with the displacement λ and
n temperature pairs with the displacements 2i sin(πα) β_i: log Λ is complex differentiable in (λ, β) near 0, and its mixed
derivative is the usual one. -/
theorem mixed_pair_rational (hC : Complete α J) (hp : dimD α J * α = p) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) (x₀ : ℝ) {n : ℕ}
    {U : Set (Fin (n+1) → ℂ)} {T Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ}
    (H : FusionP α J p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U T Tr) {F : (Fin (n+1) → ℂ) → ℂ}
    (hF : F = fun w => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) Tr
      (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) :
    (∀ᶠ w in 𝓝 0, DifferentiableAt ℂ F w) ∧ mixed (n+1) F = iteratedFDeriv ℂ (n+1) F 0 fun i => Pi.single i.rev 1 := by
  have hk : ∀ ν : Fin (n+1), 1 ≤ (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν ∧
      (Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν ≤ J := by
    refine Fin.cases ⟨hk1, hk2⟩ fun i => ?_
    simpa using hC.one_le
  let g : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ) := fun w => Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ
  have h2 : Differentiable ℂ g := by
    refine differentiable_pi.2 fun ν => ?_
    refine Fin.cases ?_ (fun i => ?_) ν
    · simp only [g, Fin.cons_zero]; exact differentiable_apply _
    · simp only [g, Fin.cons_succ]; exact (differentiable_apply _).const_mul _
  have h0 : g 0 = 0 := by
    funext ν
    refine Fin.cases ?_ (fun i => ?_) ν
    · simp [g]
    · simp [g]
  have h3 : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ F w := by
    rw [hF]
    filter_upwards [(h2.continuous.tendsto' 0 0 h0).eventually (H.logΛ_diff hC hp hk)] with w hw
    exact DifferentiableAt.comp (g := fun lam => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) Tr lam))
      (f := g) w hw h2.differentiableAt
  exact ⟨h3, mixed_eq_of_differentiable h3⟩

end Mixed

#print axioms Tay.srcP_diff
#print axioms Tay.Family.diff
#print axioms FusionP.logΛ_diff
#print axioms mixed_logΛ_rational
#print axioms mixed_pair_rational

end XXZ.AnnalsGibbs.TBA.Plane
end
