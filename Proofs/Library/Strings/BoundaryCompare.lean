import StringsIX.BoundaryProjection
import AnnalsGibbs.BondOrder

/-! Exact comparison at fixed particle number for the two physical end
fields and real twists. The constant depends on the bounds for the
parameters, never on the chain length or the sector. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset WithLp Inversion.Reorder Product Bond
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {x : I → Inversion.Reorder.State n} {e : I → ℝ} {K : Physical n}
  {y : J → Inversion.Reorder.State n} {f : J → ℝ} {H : Physical n} {C : ℝ}

theorem compare_projection
    (hk : IsSelfAdjoint K) (hh : IsSelfAdjoint H)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i))
    (hx : ∀ i, ‖x i‖ = 1)
    (hq : sector n m = ∑ j, ket (y j))
    (hf : ∀ j, H *ᵥ ofLp (y j) = (f j : ℂ) • ofLp (y j))
    (hy : ∀ j, ‖y j‖ = 1)
    (hr : Relative (half K) (half H) C) :
    density (boltzmann e) x ≤ (((C^2)^2:ℝ):ℂ) • density (boltzmann f) y := by
  have hrel : Relative (sector n m * half K) (sector n m * half H) C := by
    obtain ⟨F,G,ha,hb,hc,hd⟩ := hr
    exact ⟨F,G,by rw [ha, Matrix.mul_assoc],by rw [hb,Matrix.mul_assoc],hc,hd⟩
  obtain ⟨ha,ha'⟩ := sector_normal hk hp he hx
  obtain ⟨hb,hb'⟩ := sector_normal hh hq hf hy
  rw [← ha',← hb']
  exact (relative_bound rfl rfl ha hb hrel).1

theorem compare_ends (b z Δ gl gr φ gl' gr' φ' : ℝ) (r r' : Bool)
    (h : bound b z Δ gl gr ≤ C) (h' : bound b z Δ gl' gr' ≤ C)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, exponent b z Δ gl gr φ r n *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i))
    (hx : ∀ i, ‖x i‖ = 1)
    (hq : sector n m = ∑ j, ket (y j))
    (hf : ∀ j, exponent b z Δ gl' gr' φ' r' n *ᵥ ofLp (y j) = (f j : ℂ) • ofLp (y j))
    (hy : ∀ j, ‖y j‖ = 1) :
    density (boltzmann e) x ≤
      (((((Real.exp (uniformCost C/2))^2)^2)^2:ℝ):ℂ) • density (boltzmann f) y := by
  apply compare_projection (exponent_self _ _ _ _ _ _ _ _) (exponent_self _ _ _ _ _ _ _ _)
    hp he hx hq hf hy
  apply relative_twice (relative_single (boundary_local b z Δ gl gr φ r n h))
  obtain ⟨F,G,ha,hb,hc,hd⟩ := relative_single (boundary_local b z Δ gl' gr' φ' r' n h')
  exact ⟨G,F,hb,ha,hd,hc⟩

#print axioms compare_projection
#print axioms compare_ends
end XXZ.AnnalsGibbs.Gibbs
end
