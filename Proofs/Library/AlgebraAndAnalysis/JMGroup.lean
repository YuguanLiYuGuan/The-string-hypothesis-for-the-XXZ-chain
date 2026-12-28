import XXZ.Paper93BJMDirect
import XXZ.Paper93BHRProjection

/-!
Proposition 3.7. The group equation has 2n coordinates, and the
residual equation has 2M ≤ 2n.  The same factor 2n thus suffices to
convert all four operator estimates to the Euclidean coefficient norm
and to bound the Euclidean norm of h.  No positivity of M or k is needed.
-/

noncomputable section
namespace XXZ.Paper93B.HR

open Step61.Limit Step61.Auxiliary Step65.Orbits.Annulus Step65.Orbits.Rational
  Step65.Orbits.Nodes

/-- Collect the five estimates using a common bound in the coefficient sup norm. -/
theorem frame_group (f : Frame) (x : Point f.n) (hx : f.shape.Φ x = 0)
    (he : f.shape.pr x = f.chosen) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ j, ‖f.residue.coeff j‖ ≤ t)
    (hd : ‖f.dResidual‖ ≤ t) (hi : ∀ v, ‖v‖ ≤ t * ‖f.dResidual v‖)
    (hu : ‖f.shape.dΦ x‖ ≤ t) (hv : ∀ v, ‖v‖ ≤ t * ‖f.shape.dΦ x v‖) :
    groupEstimates f.shape x (5 * (2 * (f.n:ℝ) * t)) := by
  have hr : f.shape.dE x = f.dResidual := congrArg (fderiv ℂ f.residual) he
  have hc : Fintype.card (Fin f.M₀) ≤ 2*f.n := by rw [Fintype.card_fin,Frame.M₀]; omega
  have hE : Fintype.card (Var f.M₀ 0) ≤ 2*f.n := by
    simp [Var,Idx,Frame.M₀]
    omega
  have hΦ : Fintype.card (Step61.Limit.Id f.n) ≤ 2*f.n :=
    (Fintype.card_fin (2*f.n)).le
  refine ⟨2 * (f.n:ℝ) * t, by positivity, ?_, ?_, group_bijective f hx he, ?_, ?_, ?_, ?_⟩
  · rw [he, f.chosen_eq]
    change length₂ f.residueVector + 4 * _ ≤ _
    have h := length₂_upper (v := f.residueVector) ht hc (fun i => hh i.val)
    linarith only [h]
  · rw [hr]
    exact f.residual_bijective
  · rw [hr]
    exact fun v => length₂_estimate ht hE ((f.dResidual.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg v)))
  · rw [hr]
    exact fun v => length₂_estimate ht hE (hi v)
  · exact fun v => length₂_estimate ht hΦ (((f.shape.dΦ x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg v)))
  · exact fun v => length₂_estimate ht hΦ (hv v)

/-- A uniform bound on the coordinates of a solution and a uniform bound on
the inverse differential give all five conclusions of the first estimate. -/
theorem group_control (price inv : Frame → ℝ)
    (ha : Controlled Frame.growth price) (hb : Controlled Frame.growth inv) :
    ∃ cost : Frame → ℝ, Controlled Frame.growth cost ∧
      ∀ (f : Frame), f.bounded → ∀ x : Point f.n,
        f.shape.Φ x = 0 → f.shape.pr x = f.chosen → ‖x‖ ≤ price f →
        (∀ v, ‖v‖ ≤ inv f * ‖f.shape.dΦ x v‖) → groupEstimates f.shape x (cost f) := by
  obtain ⟨direct, hd, hdir⟩ := direct_control ha
  let t (f : Frame) := f.selectPrice + f.residualPrice + f.inverseCost + direct f + inv f
  have hs := Frame.growth_scale
  have ht : Controlled Frame.growth t :=
    (((Frame.select_control.add Frame.residual_control hs).add
      Frame.inverse_control hs).add hd hs).add hb hs
  refine ⟨_, (hs.const 5 (by norm_num)).mul ((Frame.level Frame.count).mul ht), ?_⟩
  intro f hf x hx he hprice hinv
  have h₁ := Frame.select_control.nonneg f
  have h₂ := Frame.residual_control.nonneg f
  have h₃ := Frame.inverse_control.nonneg f
  have h₄ := hd.nonneg f
  have h₅ := hb.nonneg f
  apply frame_group f x hx he (ht.nonneg f)
  · exact fun j => (f.residue_bound hf j).trans (by unfold t; linarith only [h₂,h₃,h₄,h₅])
  · exact (f.direct_bound hf).trans (by unfold t; linarith only [h₁,h₃,h₄,h₅])
  · exact fun v => (f.inverse_bound hf v).trans (mul_le_mul_of_nonneg_right
      (by unfold t; linarith only [h₁,h₂,h₄,h₅]) (norm_nonneg _))
  · exact (hdir f x hprice).trans (by unfold t; linarith only [h₁,h₂,h₃,h₅])
  · exact fun v => (hinv v).trans (mul_le_mul_of_nonneg_right
      (by unfold t; linarith only [h₁,h₂,h₃,h₄]) (norm_nonneg _))

end XXZ.Paper93B.HR
