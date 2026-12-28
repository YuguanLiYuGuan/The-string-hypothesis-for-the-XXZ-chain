import StringsIX.OppIXBaseQuotient
import StringsIX.CoreNorm
import AnnalsGibbs.EndpointCompact

/-! The actual free-end XXZ Gibbs states satisfy the hypotheses of
ScalarQuotient.compact_free_decay by Gibbs.Bond.free_actual. We use a
singleton for the spectral variables. Only the tilt varies in a compact
interval in the final estimate. All auxiliary coordinates, both orders
of the sites and both adjoints use the same constants. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Product XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 390000

open Product.ScalarQuotient Gibbs Gibbs.Bond
variable {c : Model}

theorem strip.quotient_bound (h : c.strip) :
    ∃ B : ℝ, 0 < B ∧ ∀ n (σ : Equiv.Perm (Fin n)) (i j : Coord (c.s-1)),
      ‖ScalarQuotient.entry (c.s-1) (anisotropy c.t) (c.w/2) σ i j‖ ≤ B := by
  rw [show c.s-1 = c.s-2+1 by have := c.two_le; omega]
  obtain ⟨H,hH⟩ := PassNorm.Admissible.local_U
    (show Continuous (fun _ : Unit => c.t) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.re) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.im-Real.pi) from continuous_const)
    (fun _ => h.angle) (fun _ => c.hw) ()
  obtain ⟨q,hq⟩ := c.shift_arg
  refine ⟨|2*H|+1,by positivity,fun n σ i j => ?_⟩
  rw [hq,(Opp.entry_shift_norm _ _ _ σ i j 0).1]
  exact (ScalarQuotient.uniform_entry hH.self_of_nhds n σ i j).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem strip.quotient_compact (h : c.strip)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {b z Δ : Z → ℝ}
    (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ w n (r : Bool) (i j : Coord (c.s-1)),
      let A := ScalarQuotient.entry (c.s-1) (anisotropy c.t) (c.w/2) (order r n) i j
      let R := rootAt (b w) (z w) (Δ w)
      freeNorm R A + freeNorm R Aᴴ ≤ B * Real.exp (-γ*n) := by
  rw [show c.s-1 = c.s-2+1 by have := c.two_le; omega]
  obtain ⟨C,hρ⟩ := Gibbs.Bond.free_actual hb hz hΔ
  obtain ⟨B,g,hB,hg,he⟩ := ScalarQuotient.compact_free_decay (M:=c.s-2)
    (show Continuous (fun _ : Unit => c.t) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.re) from continuous_const)
    (show Continuous (fun _ : Unit => c.w.im-Real.pi) from continuous_const)
    (fun _ => h.angle) (fun _ => c.hw) hρ
  obtain ⟨q,hq⟩ := c.shift_arg
  refine ⟨B,g,hB,hg,fun w n r i j => ?_⟩
  dsimp only
  have ht := (Opp.entry_shift_norm (anisotropy c.t) c.stripArg q (order r n)
    i j (rootAt (b w) (z w) (Δ w))).2
  rw [hq,ht.1,ht.2]
  exact he () w n r i j

theorem strip.quotient_decay (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : Coord (c.s-1)),
        let A := ScalarQuotient.entry (c.s-1) (anisotropy c.t) (c.w/2) (order r n) i j
        freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ B * Real.exp (-γ*n) := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B,g,hB,hg,he⟩ := h.quotient_compact
    (show Continuous (fun _ : Z => b) from continuous_const)
    (show Continuous (fun w : Z => (w:ℝ)) from continuous_subtype_val)
    (show Continuous (fun _ : Z => Δ) from continuous_const)
  refine ⟨B,g,hB,hg,?_⟩
  have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hz] with w hw
  exact he ⟨w,hw⟩

theorem strip.quotient_decay_I (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : Coord (c.s-1)),
        let A := ScalarQuotient.entry (c.s-1) (I*c.t) (c.w/2) (order r n) i j
        freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ B * Real.exp (-γ*n) := by
  rw [show I*c.t = anisotropy c.t by rw [anisotropy,mul_comm]]
  exact h.quotient_decay b z Δ

theorem strip.quotient_control (h : c.strip) (b z Δ : ℝ) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ w : ℝ in 𝓝 z,
      ∀ n (r : Bool) (i j : Coord (c.s-1)),
        let A := ScalarQuotient.entry (c.s-1) (anisotropy c.t) (c.w/2) (order r n) i j
        Model.Control (rootAt b w Δ) A B (B * Real.exp (-γ*n)) := by
  obtain ⟨C,hC,hc⟩ := h.quotient_bound
  obtain ⟨B,g,hB,hg,he⟩ := h.quotient_decay b z Δ
  refine ⟨B+C,g,by positivity,hg,?_⟩
  filter_upwards [he] with w hw n r i j
  have ht := (hw n r i j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hC.le) (Real.exp_pos _).le)
  exact ⟨(hc n (order r n) i j).trans (le_add_of_nonneg_left hB.le),
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans ht,
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ht⟩

#print axioms XXZ.StringsIX.Resonance.Model.strip.quotient_bound
#print axioms XXZ.StringsIX.Resonance.Model.strip.quotient_compact
#print axioms XXZ.StringsIX.Resonance.Model.strip.quotient_decay
#print axioms XXZ.StringsIX.Resonance.Model.strip.quotient_decay_I
#print axioms XXZ.StringsIX.Resonance.Model.strip.quotient_control
end XXZ.StringsIX.Resonance.Model
end
