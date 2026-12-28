import StringsIX.AssignIXTest

/-! All but o(L) labels and convergence of each centre measure. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology BoundedContinuousFunction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

namespace Plans
variable (p : Plans u a l m D factor ν)

variable [∀ j, NullSingletonClass (m j)]

theorem fill_limit
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun L => rounding p.layout (q L) L) atTop (𝓝 0)) :
    Tendsto (fun L => (requested p.layout p.mesh (q L) L:ℝ) / L) atTop (𝓝 ν) := by
  have ht := ((((tendsto_const_nhds (x:=(1:ℝ))).sub p.hmesh).mul p.covered).comp hq).sub hr
  simp only [sub_zero,one_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h := (p.layout (q L)).count_lower (p.mesh (q L)) L
    simp only [Function.comp_apply, requested,rounding]
    field_simp
    linarith only [h]
  exact Eventually.of_forall fun L => hasSum_le
    (fun g => mul_le_mul_of_nonneg_left (p.centres_bound (q L) L g).2 (Nat.cast_nonneg _))
    (p.used_total (q L) L)
    (amount_sum p.pos p.region ((p.rad _).trans (p.small _)) hν)

def centre_test (n L : ℕ) (j : J) (f : ℝ →ᵇ ℝ) :=
  (∑' g, p.used n L g * p.test n j f g) / (l j:ℝ)

theorem centre_limit
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun L => rounding p.layout (q L) L) atTop (𝓝 0))
    (j : J) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun L => p.centre_test (q L) L j f) atTop
      (𝓝 (factor * ∫ x in (Subtype.val ⁻¹' D : Set Base), f x.val ∂m j)) := by
  have hqf := (((quant_avg (m j) D (fun n => (p.rad n).trans (p.small n))
    p.hmesh f).const_mul factor).const_mul (l j:ℝ)).comp hq
  have hx := ((tendsto_const_nhds (x:=ν)).sub (p.fill_limit hν hq hr)).mul_const ‖f‖
  rw [sub_self,zero_mul] at hx
  have hsub := squeeze_zero (fun L => norm_nonneg _) (fun L => p.selection_error hν (q L) L j f) hx
  have htest := (hqf.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hsub)).div_const (l j:ℝ)
  have hn : (l j:ℝ) ≠ 0 := (Nat.cast_pos.mpr (p.lengths j)).ne'
  rw [sub_zero,mul_div_cancel_left₀ _ hn] at htest
  simpa only [centre_test,Function.comp_apply,sub_sub_cancel] using htest


#print axioms fill_limit
#print axioms centre_limit
end Plans
end XXZ.StringsIX.Assign
end
