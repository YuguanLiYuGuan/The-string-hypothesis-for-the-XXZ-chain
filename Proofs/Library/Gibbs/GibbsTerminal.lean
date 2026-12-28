import AnnalsGibbs.GibbsInterval
import AnnalsGibbs.GibbsConcrete
import AnnalsGibbs.EndpointCompact

/-! Subintervals at the terminal auxiliary dimension. Interior positivity
suffices even when the next quantum integer vanishes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Product
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm ScalarQuotient Inversion.Reorder
set_option maxHeartbeats 900000

variable {M : ℕ} {b : Bool} {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {a x y : T → ℝ} {C : ℝ}

theorem all_interval {ρ : Z → Product.State}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (a t) (y t)) (hne : ∀ t, x t ≠ 0)
    (hρ : Free ρ C) (hs : ∀ z n, (ρ z n * (ρ z n)ᴴ).trace.re = 1) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (r o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (anisotropy (a t)) (point (M+1) b (a t) (x t) (y t)) (order o d) i j
      freeNorm (ρ z) (insertAt r l k A) + freeNorm (ρ z) (insertAt r l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  obtain ⟨B,γ,hB,hγ,hP⟩ := compact_free_decay ha hx hy h hne hρ
  refine ⟨C*B,γ,mul_pos hρ.pos hB,hγ,?_⟩
  intro t z l d k r o i j
  dsimp only
  have hi := subinterval hρ.pos (hρ.cut z) (hs z) r l k (d:=d)
  have hadj (A : Physical d) : (insertAt r l k A)ᴴ = insertAt r l k Aᴴ := by
    simp only [insertAt, join_adjoint, conjTranspose_one]
  rw [hadj, mul_assoc]
  refine (add_le_add (hi _) (hi _)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hP t z d o i j) hρ.pos.le

theorem all_interval_gibbs {H : Z → Product.State}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (a t) (y t)) (hne : ∀ t, x t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, ∀ w ∈ Set.Ico (0:ℝ) (2:ℝ)⁻¹,
      ‖interaction (splitExponent o (H s n) (H s k)) (H s (n+k)) w‖ ≤ C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (r o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (anisotropy (a t)) (point (M+1) b (a t) (x t) (y t)) (order o d) i j
      freeNorm (root (H z)) (insertAt r l k A) + freeNorm (root (H z)) (insertAt r l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  have hrel := fun s o n k => cut_evolution o _ _ _ (hcut s o n k)
  have hρ := free hc hh (Real.exp_pos (C/2)) (fun s o n k => relative_cut o _ _ _
    (hrel s o n k).1 (hrel s o n k).2) (fun s o k hk =>
      refresh_limit (hh s) (variance_limit (ht s o k hk)))
  refine all_interval ha hx hy h hne hρ ?_
  intro z n
  rw [root_eq _ (hh _ _), state_trace (hh _ _)]

#print axioms all_interval
#print axioms all_interval_gibbs
end XXZ.AnnalsGibbs.Gibbs
end
