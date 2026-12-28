import Paper117B.PhaseZero

/-! Appendix A.2(ii). On the entire real slice the phase has strictly
increasing real part, so each zero selects at most one real position. -/
noncomputable section
namespace XXZ.Paper117B.PhaseZero.Hyp
open Set Step70.Angles Step70.Angles.Phase
set_option autoImplicit false

variable {p : ℂ → ℂ} {L R D H b M E n σ : ℝ} {w : ℂ}

theorem real_strictMonoOn (h : Hyp p L R D H b M E) :
    StrictMonoOn (fun x : ℝ => (p x).re) (Ioo L R) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos h.pos (sub_pos.mpr hxy)).trans_le (h.horizontal hx hy hxy.le))

theorem converse_unique (h : Hyp p L R D H b M E) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hw : w ∈ rectangle L R D H) (he : 1 + exponential σ n p w = 0)
    (hm : M * E / b ^ 2 < min (w.re - L) (R - w.re)) :
    ∃! x : ℝ, x ∈ Ioo L R ∧ Booking.Numbered (fun t : ℝ => (p t).re) n x ∧
      p w = ((p x).re : ℂ) := by
  obtain ⟨_,x,hx,hnum,heq,_,_⟩ := h.converse hs hn hw he hm
  refine ⟨x,⟨hx,hnum,heq⟩,?_⟩
  rintro y ⟨hy,_,hy'⟩
  exact h.real_strictMonoOn.injOn hy hx (Complex.ofReal_injective (hy'.symm.trans heq))

#print axioms real_strictMonoOn
#print axioms converse_unique
end XXZ.Paper117B.PhaseZero.Hyp
end
