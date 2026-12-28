import StringsIX.OpSegFinite
import AnnalsGibbs.PVIIICycle
import AnnalsGibbs.FuseVIIResult

/-! At a period s=M+2 the two corrections in the path hypothesis
are controlled by the single short transfer eigenvalue X. Its
coefficient is independent of the chain length at fixed v. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion Complex Filter
set_option maxHeartbeats 1150000
variable {v : ℂ} {M N L k : ℕ} {f τ : ℂ → ℂ} {a φ : ℝ}

theorem two_corrections {x y z : ℂ} (hy : y ≠ 0) :
    ‖x/y‖ + ‖x/z‖ = (1+‖y/z‖)*‖x/y‖ := by
  rw [add_mul,one_mul,← norm_mul]
  have h : y / z * (x / y) = x / z := by
    rw [div_mul_div_comm,mul_comm y x,mul_div_mul_right _ _ hy]
  rw [h]

theorem open_corrections (e : Ends) (hv : v.re ≠ 0)
    (hp : ((M+2:ℕ):ℝ)*e.α = k*Real.pi)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ (M+1)+1, e.sample f v j ≠ 0) :
    let c := C (e.sample f v) (e.edge L v) 0 (M+2)
    ‖c / e.edge L v 0‖ + ‖c / e.edge L v (M+2)‖ =
      (1+‖e.coeff v 0 / e.coeff v (M+2)‖) * ‖e.X L M τ v‖ := by
  dsimp only
  rw [two_corrections (e.edge_ne hv L 0),e.edge_period hp hv,Ends.X,
    e.spec_eq hv hf hq 1 (M+1) (by omega),show 1+(M+1)=M+2 by omega]
  rfl

theorem periodic_corrections (hv : v.re ≠ 0) (hp : ((M+2:ℕ):ℝ)*a = k*Real.pi)
    (hf : (Q.periodic L N sinh cosh τ (Twisted.grid a).η (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ (M+1)+1, (Twisted.grid a).sample f v j ≠ 0) :
    let c := C ((Twisted.grid a).sample f v) (Twisted.edge a φ L v) 0 (M+2)
    ‖c / Twisted.edge a φ L v 0‖ + ‖c / Twisted.edge a φ L v (M+2)‖ =
      2 * ‖Twisted.X a φ L M τ v‖ := by
  dsimp only
  rw [two_corrections (Twisted.edge_ne a φ hv L 0),Twisted.edge_ratio hp hv,
    Twisted.X,Twisted.spec_eq hv hf hq 1 (M+1) (by omega),show 1+(M+1)=M+2 by omega]
  simp [Twisted.norm_twist,C,one_add_one_eq_two]

theorem absorb_coefficient {Y : Type*} {l : Filter Y} {u s : Y → ℝ} {γ c : ℝ}
    (hs : Tendsto s l atTop) (hg : 0 < γ) (hc : 0 ≤ c)
    (hu : ∀ᶠ y in l, u y ≤ Real.exp (-(2*γ)*s y)) :
    ∀ᶠ y in l, c * u y ≤ 28*Real.exp (-γ*s y) := by
  have ht := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hg) hs)
  have h := ht.const_mul c
  rw [mul_zero] at h
  filter_upwards [hu,h.eventually (gt_mem_nhds (show (0:ℝ)<28 by norm_num))] with y hy h'
  change c * Real.exp (-γ*s y) < 28 at h'
  apply (mul_le_mul_of_nonneg_left hy hc).trans
  rw [show -(2*γ)*s y = -γ*s y + -γ*s y by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h'.le (Real.exp_pos _).le

#print axioms XXZ.StringsIX.Segment.open_corrections
#print axioms XXZ.StringsIX.Segment.periodic_corrections
#print axioms XXZ.StringsIX.Segment.absorb_coefficient
end XXZ.StringsIX.Segment
end
