import AnnalsGibbs.NormQuotContinuous

/-! Free-end decay at a regular hyperbolic point. The assumptions
on operator norms involve only the auxiliary matrix units, at the
centre. For each length the density matrix need only be continuous
at that same point.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 900000

open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin.MetricForm.Line
variable {T : Type*} [TopologicalSpace T] {s : T} {ρ : T → State} {η v : T → ℂ}
  {M : ℕ} {R : Replaced} {H C : ℝ} {e : ℕ → ℕ → ℝ}
  {b : Bool} {a x t : ℝ}

theorem local_free_decay_of_U (h : Valid (M+1) b a t) (hx : x ≠ 0)
    (hη : η s = anisotropy a) (hv : v s = point (M+1) b a x t)
    (ha : ContinuousAt η s) (hw : ContinuousAt v s)
    (hρ : ∀ n, ContinuousAt (fun z => ρ z n * (ρ z n)ᴴ) s)
    (hc : 0 < C) (hcut : ∀ z, Cut (ρ z) C) (hm : Middle R) (hf : Refresh (ρ s) R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0)) (hne : ∀ d n, 0 ≤ e d n)
    (hu : ∀ (r : Bool) (n : ℕ) (i j c d : Fin (M+2)),
      ‖U M (η s) (v s) (order r n) i j c d‖ ≤ H) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (r : Bool) (i j : Index M),
      let A := entry M (η z) (v z) (order r n) i j
      freeNorm (ρ z) A + freeNorm (ρ z) Aᴴ ≤ B * Real.exp (-γ*n) := by
  have hp : Regular (M+1) (η s) := by
    intro k hk hk'
    rw [hη,p_value]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (h.regular k hk hk')) Complex.I_ne_zero
  have hi : (η s).re = 0 := by simp [hη,anisotropy]
  have hv' : (v s).re ≠ 0 := by rw [hv,point_re]; exact div_ne_zero hx two_ne_zero
  have hs : S (η s) (v s) (M+1) ≠ 0 := sinh_off (by simp [hi,hv'])
  have hg : Spin.scalar (M+1) (η s) (v s) ≠ 0 :=
    mul_ne_zero (sinh_off (by simp [hi,hv'])) (sinh_off hv')
  obtain ⟨B,hB⟩ := bounded_of_U hp hs hu
  refine local_free_decay h hx hη hv hc hcut hm hf he hne
    (H:=B) (fun r n i j => hB r false n i j) ?_
  intro n r adj i j
  have ha' := weighted_continuousAt (ρ:=fun z => ρ z n) (A:=fun z => W M (η z) (v z) r adj n i j) (hρ n)
    (W_continuousAt ha hw hg r adj n i j)
  exact ha'

#print axioms local_free_decay_of_U
end XXZ.AnnalsGibbs.Product
end
