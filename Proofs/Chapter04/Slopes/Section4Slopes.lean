import AnnalsGibbs.ClaudeTBAGapB
import AnnalsGibbs.ClaudeTBALimRes
import StringsIX.ParamIXField

/-! Field derivatives in the irrational extension of (4.27).
The hypothesis in the comparison concerns only the terminal expression
at a single pair of parameters. No pressure value is assumed. -/

namespace XXZ.ANU.Section4

open MeasureTheory Filter XXZ.AnnalsGibbs.Gibbs.Bond XXZ.AnnalsGibbs.TBA.Plane
open scoped Topology Real

variable {α : ℝ}

/-- At an irrational limit, apply the convex slope estimate to the
actual value limits at translated fields. No LipAngle assumption is needed.
The fields may cross zero along the approximating sequence. -/
theorem easyPlane_irrational_field_limit
    (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b z : ι → ℝ} {b₀ z₀ : ℝ}
    (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun n => Pz (a n) (b n) (z n)) l (𝓝 (Pz α b₀ z₀)) := by
  refine tendsto_slope (F := fun n y => Pr (a n) (b n) y) (F₀ := fun y => Pr α b₀ y)
    (x := z) (fun δ => (irrational_limit h0 h hi ha0 ha2 ha hb (hz.add_const δ)).2.2.1)
    (Eventually.of_forall fun n y => ?_) (hasDerivAt_Pr_z_all h0 h b₀ z₀)
  simpa only [sub_self, zero_mul, add_zero] using Pr_tangent (ha0 n) (ha2 n) (b n) (z n) (b n) y

/-- To transfer the field derivative to any table, it is enough to
verify the terminal derivative in (4.27) on the finite tables at this b,z.
For z ≤ 0 the derivative here is the equilibrium mass minus one half. -/
theorem easyPlane_field_of_terminal (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
    (hf : ∀ a : ℝ, ∀ J : ℕ, Complete a J →
      HasDerivAt (pressure b (Real.cos (π * a)))
        (((row a J).u + (row a J).v) / 2 * ∫ x, (tot a b z J).fn x *
          (thp a z J (lE a b z J x) + thm a z J (lE a b z J x) - 1)) z) :
    HasDerivAt (pressure b (Real.cos (π * α))) (Pz α b z) z := by
  have hr (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) (hq : ¬ Irrational a) :
      HasDerivAt (pressure b (Real.cos (π * a))) (Pz a b z) z := by
    obtain ⟨J, e⟩ := ENat.ne_top_iff_exists.1 (mt (len_eq_top_iff ha ha').1 hq)
    have hl := isLen_len ha ha'
    rw [← e] at hl
    rw [(hasDerivAt_Pr_z_all ha ha' b z).unique (prop_4_6_P hl.complete b z).2]
    exact hf a J hl.complete
  by_cases hi : Irrational α
  · obtain ⟨a, ha, ht⟩ := rational_seq h0 h hi
    have hc : Continuous (fun x : ℝ => deriv (pressure b (Real.cos (π*x))) z) :=
      field_derivative_joint continuous_const continuous_const
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hd := easyPlane_irrational_field_limit h0 h hi (fun n => (ha n).1)
      (fun n => (ha n).2.1) ht (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := z))
    have he : deriv (pressure b (Real.cos (π * α))) z = Pz α b z :=
      tendsto_nhds_unique (((hc.tendsto α).comp ht).congr fun n =>
        (hr _ (ha n).1 (ha n).2.1 (ha n).2.2).deriv) hd
    rw [← he]
    exact (pressure_diff _ _ _).hasDerivAt
  exact hr α h0 h hi

#print axioms easyPlane_irrational_field_limit
#print axioms easyPlane_field_of_terminal
#print axioms pressure_joint
#print axioms field_derivative_joint
#print axioms physical_derivative
#print axioms physical_reference
#print axioms pressure_diff
#print axioms Pr_tangent
#print axioms tendsto_slope

end XXZ.ANU.Section4
