import StringsIX.PathInitial
/-! Only the inversion estimate for the product is needed at the target. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] {ν : Measure (AddCircle (2*Real.pi))}

namespace Family
variable [TopologicalSpace T] {f : Family T ι}

theorem InversionAt.product {z : Point} (hp : f.InversionAt z) (hz : z.1 ≠ 0)
    {D : ℕ} (hh : test f.e.α D z) (u : T) :
    Rate (Prob.large (f.w u)) f.scale
      (fun y => A (f.Q u y z) (f.U y z) 0 D * B (f.Q u y z) (f.U y z) 0 D)
      (H f.e.α z 0 + H f.e.α z D) := by
  have hs : Strict (shifted (H f.e.α z) 0) 0 D := by
    rw [show shifted (H f.e.α z) 0 = (fun k : ℕ => H f.e.α z k) by
      funext k; simp [shifted]]
    exact hh
  obtain ⟨γ,hγ,hc⟩ := hp 0 0 D hs
  have hd : Tendsto (fun y => Real.exp (-γ*f.scale y)) (Prob.large (f.w u)) (𝓝 0) :=
    (f.data z hz 0 γ hγ).tolerance u
  have ht : Tendsto (fun y => p (f.Q u y z) (f.U y z) 0 D) (Prob.large (f.w u)) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
    simpa only [Q,U,start_zero] using hc u
  have Ht (i : ℕ) : Rate (Prob.large (f.w u)) f.scale
      (fun y => f.U y z i) (H f.e.α z i) := by
    have h := f.edge u z hz 0 i
    simp only [start_zero,shifted,Nat.cast_zero,sub_zero] at h
    exact h
  have hs' : Tendsto f.scale (Prob.large (f.w u)) atTop := (f.data z hz 0 γ hγ).scale u
  have hl := (ht.norm.log (by simp)).div_atTop hs'
  have ha := Ht 0
  have hb := Ht D
  unfold Rate at *
  have hw := hl.add (ha.add hb)
  rw [zero_add] at hw
  refine hw.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with y hy
  obtain ⟨⟨hA,hB⟩,hi,hj⟩ := factors_ne hy
  simp only [p,norm_div,norm_mul]
  rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB))
    (mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)),
    Real.log_mul (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)]
  ring

#print axioms InversionAt.product
end Family
end XXZ.StringsIX.Segment.Plane
end
