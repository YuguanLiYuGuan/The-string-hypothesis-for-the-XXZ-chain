import AnnalsGibbs.EndpointResult
import AnnalsGibbs.EndpointContinuous

/-! Local uniformity for both orders and adjoints follows as in ProductLocal.
Use mathlib4 v4.36.0 (Apache 2.0), Matrix.l2_opNorm_conjTranspose from
Analysis/CStarAlgebra/Matrix and ContinuousAt.finset_sup'_apply from
Topology/Order/Lattice.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Filter Finset Real
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {T : Type*} [TopologicalSpace T] {s : T} {ρ : T → State} {η v : T → ℂ}
  {M : ℕ} {R : Replaced} {H C B γ : ℝ} {e : ℕ → ℕ → ℝ}

theorem bounded_from_entry {η v : ℂ}
    (h : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)), ‖entry (M+1) η v p i j‖ ≤ H) :
    Bounded M η v H := by
  intro r adj n i j
  cases adj
  · exact h n (order r n) i j
  simp only [W,ite_true,Matrix.l2_opNorm_conjTranspose]
  exact h n (order r n) i j

theorem maximum_continuous (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : Step61.Site.Fusion.Spin.scalar (M+1) (η s) (v s) ≠ 0) (n : ℕ)
    (hρ : ContinuousAt (fun z => ρ z n * (ρ z n)ᴴ) s) :
    ContinuousAt (fun z => maximum (ρ z) M (η z) (v z) n) s := by
  apply ContinuousAt.sqrt
  refine ContinuousAt.finset_sup'_apply (f:=fun w : Labels M => fun z =>
    weighted (ρ z n) (W M (η z) (v z) w.1 w.2.1 n w.2.2.1 w.2.2.2))
    (labels_nonempty M) ?_
  rintro ⟨r,adj,i,j⟩ _
  exact weighted_continuousAt (ρ:=fun z => ρ z n)
    (A:=fun z => W M (η z) (v z) r adj n i j) hρ (W_continuousAt ha hw hg r adj n i j)

/-- Use the operator norm and mean square bounds only at the centre.
The same two positive constants then work on a neighbourhood for both
physical orders and every pair of coordinates. -/
theorem local_free_decay (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hg : Step61.Site.Fusion.Spin.scalar (M+1) (η s) (v s) ≠ 0)
    (hρ : ∀ n, ContinuousAt (fun z => ρ z n * (ρ z n)ᴴ) s)
    (hc : 0 < C) (hcut : ∀ z, Cut (ρ z) C) (hm : Middle R) (hf : Refresh (ρ s) R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0)) (hne : ∀ d n, 0 ≤ e d n)
    (ho : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)),
      ‖entry (M+1) (η s) (v s) p i j‖ ≤ H)
    (hγ : 0 < γ) (hs : ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)),
      meanSq (entry (M+1) (η s) (v s) p i j) ≤ B * exp (-γ*n)) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (r : Bool) (i j : Coord (M+1)),
      let A := entry (M+1) (η z) (v z) (order r n) i j
      freeNorm (ρ z) A + freeNorm (ρ z) Aᴴ ≤ B * exp (-γ*n) := by
  have ht := maximum_zero hm hf he hne (bounded_from_entry ho) hγ hs
  obtain ⟨B',γ',hB',hγ',h⟩ := local_decay_of_cut (s:=s)
    (f:=fun z => maximum (ρ z) M (η z) (v z)) (K:=fun _ => √(size M * C))
    (fun _ _ => sqrt_nonneg _) (fun z => maximum_cut hc (hcut z) M _ _) ht
    (fun n => maximum_continuous ha hw hg n (hρ n)) continuousAt_const
  exact ⟨2*B',γ',by positivity,hγ',h.mono (fun z hz n => pair_bound (hz n))⟩

#print axioms bounded_from_entry
#print axioms maximum_continuous
#print axioms local_free_decay
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
