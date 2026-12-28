import AFOEdgeIntegrate

/-! All derivatives extend continuously to the closed strip. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


variable {Φ : ℝ → ℂ} {b : ℝ}

theorem fext_closed (hb : 0 < b) (n : ℕ)
    (hΦ : Decay b (weighted Φ n)) (hΨ : Decay b (weighted Φ (n+1))) {w : ℂ} (hw : |w.im| ≤ b) :
    HasFDerivWithinAt (fext (weighted Φ n)) (op (fext (weighted Φ (n+1)) w))
      {z : ℂ | |z.im| ≤ b} w := by
  let s := im ⁻¹' Ioo (-b) b
  have ho : IsOpen s := isOpen_Ioo.preimage continuous_im
  have hc : Convex ℝ s := (convex_halfSpace_im_gt (-b)).inter (convex_halfSpace_im_lt b)
  have he : closure s = {z : ℂ | |z.im| ≤ b} := by
    unfold s
    rw [closure_preimage_im, closure_Ioo (by linarith : -b ≠ b)]
    ext z
    exact abs_le.symm
  have hd : ∀ z ∈ s, HasFDerivAt (fext (weighted Φ n)) (op (fext (weighted Φ (n+1)) z)) z :=
    fun z hz => fext_interior n hΦ hΨ (abs_lt.2 hz)
  have hcont := fext_cont hΦ
  have hdcont : ContinuousOn (fun z => op (fext (weighted Φ (n+1)) z)) (closure s) := by
    rw [he]
    exact (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn (fext_cont hΨ)
  rw [← he] at hcont ⊢
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hc ho
    (fun z hz => (hcont z hz).mono subset_closure) ?_
  have hw' : w ∈ closure s := by rw [he]; exact hw
  refine ((hdcont w hw').mono subset_closure).tendsto.congr' ?_
  exact eventually_mem_nhdsWithin.mono fun z hz => (hd z hz).fderiv.symm

theorem fext_smooth (hb : 0 < b) (h : ∀ n, Decay b (weighted Φ n)) :
    ContDiffOn ℝ ∞ (fext Φ) {z : ℂ | |z.im| ≤ b} := by
  have aux : ∀ m n : ℕ, ContDiffOn ℝ m (fext (weighted Φ n)) {z : ℂ | |z.im| ≤ b} := by
    intro m
    induction m with
    | zero =>
      intro n
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fext_cont (h n)
    | succ m ih =>
      intro n
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
      intro z hz
      rw [insert_eq_of_mem hz]
      refine ⟨_,self_mem_nhdsWithin,by simp,fun w => op (fext (weighted Φ (n+1)) w),
        fun _ hw => fext_closed hb n (h n) (h (n+1)) hw,?_⟩
      exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn (ih (n+1))
  apply contDiffOn_infty.mpr
  intro m
  simpa only [show weighted Φ 0 = Φ from funext fun κ => by simp [weighted]] using aux m 0

theorem mulC_smooth (hb : 0 < b) (h : ∀ n, Decay b (weighted Φ n)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mulC Φ p.2 p.1) {p | |p.2| ≤ b} := by
  have h0 : Decay b Φ := by simpa only [show weighted Φ 0 = Φ from funext fun κ => by simp [weighted]] using h 0
  have hs := fext_smooth hb h
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) := ofRealCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ) * I) :=
    (ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fext Φ (p.1 + p.2 * I)) {p | |p.2| ≤ b} := by
    exact hs.comp (f := fun p : ℝ × ℝ => p.1 + p.2 * I) (hx.add hy).contDiffOn (fun p h => by simpa using h)
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fext Φ (p.1 - p.2 * I)) {p | |p.2| ≤ b} := by
    exact hs.comp (f := fun p : ℝ × ℝ => p.1 - p.2 * I) (hx.sub hy).contDiffOn (fun p h => by simpa using h)
  refine ((hp.add hm).div_const (2:ℂ)).congr ?_
  intro p hp'
  exact (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2 ((mul_comm _ _).trans (fext_pair h0 hp' p.1).symm)

#print axioms fext_closed
#print axioms fext_smooth
#print axioms mulC_smooth
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
