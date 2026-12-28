import AnnalsGibbs.ProductResult

/-! Local uniformity follows from finitely many free-end expectations.
The cut comparison holds throughout the parameter space. The other
state comparisons and the operator norm bound are used at the centre.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset Real
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin.Pass Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 950000

variable {T : Type*} [TopologicalSpace T] {s : T} {S : T → State} {η v : T → ℂ}
  {M : ℕ} {R : Replaced} {H C : ℝ} {e : ℕ → ℕ → ℝ}
  {b : Bool} {a x t : ℝ}

theorem bounded_from_entry {η v : ℂ}
    (h : ∀ (r : Bool) (n : ℕ) (i j : Index M), ‖entry M η v (order r n) i j‖ ≤ H) :
    Bounded M η v H := by
  intro r adj n i j
  cases adj
  · exact h r n i j
  simp only [W,ite_true,Matrix.l2_opNorm_conjTranspose]
  exact h r n i j

theorem maximum_continuous (n : ℕ)
    (hw : ∀ (r adj : Bool) (i j : Index M), ContinuousAt (fun z =>
      weighted (S z n) (W M (η z) (v z) r adj n i j)) s) :
    ContinuousAt (fun z => maximum (S z) M (η z) (v z) n) s := by
  apply ContinuousAt.sqrt
  exact ContinuousAt.finset_sup'_apply (f:=fun w : Labels M => fun z =>
    weighted (S z n) (W M (η z) (v z) w.1 w.2.1 n w.2.2.1 w.2.2.2))
    univ_nonempty (fun _ _ => hw _ _ _ _)

theorem local_free_decay (h : Valid (M+1) b a t) (hx : x ≠ 0)
    (hη : η s = anisotropy a) (hv : v s = point (M+1) b a x t)
    (hc : 0 < C) (hcut : ∀ z, Cut (S z) C) (hm : Middle R) (hf : Refresh (S s) R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0)) (hne : ∀ d n, 0 ≤ e d n)
    (ho : ∀ (r : Bool) (n : ℕ) (i j : Index M), ‖entry M (η s) (v s) (order r n) i j‖ ≤ H)
    (hw : ∀ (n : ℕ) (r adj : Bool) (i j : Index M), ContinuousAt (fun z =>
      weighted (S z n) (W M (η z) (v z) r adj n i j)) s) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ (n : ℕ) (r : Bool) (i j : Index M),
      let A := entry M (η z) (v z) (order r n) i j
      freeNorm (S z) A + freeNorm (S z) Aᴴ ≤ B * exp (-γ*n) := by
  obtain ⟨B,γ,_,hγ,hs⟩ := actual_meanSq h hx
  rw [← hη, ← hv] at hs
  have ht := maximum_zero hm hf he hne (bounded_from_entry ho) hγ hs
  obtain ⟨B',γ',hB',hγ',ha⟩ := local_decay_of_cut (s:=s)
    (f:=fun z => maximum (S z) M (η z) (v z)) (K:=fun _ => √(size M * C))
    (fun _ _ => sqrt_nonneg _) (fun z => maximum_cut hc (hcut z) M _ _) ht
    (fun n => maximum_continuous n (hw n)) continuousAt_const
  exact ⟨2*B',γ',by positivity,hγ',ha.mono (fun z hz n => pair_bound (hz n))⟩

#print axioms bounded_from_entry
#print axioms maximum_continuous
#print axioms local_free_decay
end XXZ.AnnalsGibbs.Product
end
