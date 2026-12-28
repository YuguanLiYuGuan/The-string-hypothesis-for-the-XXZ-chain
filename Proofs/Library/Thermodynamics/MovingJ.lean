import XXZ.PhaseFourCalibration
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Real-axis implications. The determinant disks are needed for
moving *input* angles (all sequences), but not for Lp convergence. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace XXZ.Step70.Relative
open Arithmetic Angles Step65.Ray
variable {b : ℕ → ℝ}

def MovingJ : Prop := ∀ a ∈ Ioo (0:ℝ) 1, Irrational a →
  ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, u i ∈ Ioo (0:ℝ) 1 ∧ Irrational (u i) ∧
    Shift.Avoids (j i) (exp (-(c*j i))) (2*point (u i))) →
  Tendsto (fun i => Jnorm (j i) (u i)) atTop (𝓝 (G a + 2*log (sin (π*a))))

theorem MovingJ.typical (h : MovingJ) : TypicalJ := by
  intro a ha hi hv
  apply h a ha hi id tendsto_id _ tendsto_const_nhds
  exact ⟨1,one_pos,hv.mono fun i h => ⟨ha,hi,by simpa using h⟩⟩

def Lower (b : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε < b n

theorem shifted (hc : Constants b) (h : MovingJ) (hl : Lower b) :
    Shift.ShiftedLimit := by
  intro a ha hi j hj u hu hv
  have ht := h a ha hi j hj u hu hv
  obtain ⟨c,hc',hv'⟩ := hv
  have he := (((show Continuous point by unfold point;fun_prop).tendsto a).comp hu).const_mul 2
  have hp := Poles.irrational_zero ha hi hj he hc' (hv'.mono fun _ hm => hm.2.2)
  have hs := Poles.endpoint_value hj hu ha
  have hc₀ := (constant_limit hc h.typical hl).comp hj
  have hh := ((ht.add hp).sub hs).sub hc₀
  simp only [add_zero,add_sub_cancel_right,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hj.eventually hc,hv'] with i h1 h2
  exact sub_eq_of_eq_add (h1 (u i) h2.1 h2.2.1)

theorem moving (hc : Constants b) (h : MovingJ) (hl : Lower b)
    {C : ℝ} (hC : ∀ᶠ n in atTop, Near.IntervalEstimate n C) :
    MovingIrrational := Shift.moving hC (shifted hc h hl)

theorem limit_good (hc : Constants b) (h : TypicalJ) (hl : Lower b)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hg : Good (point a)) :
    Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a)) := by
  have hv := point_limit h (point_mem ha) hg
  have hi := (hg (point_mem ha)).1
  rw [angleOf_point (Ioo_subset_Icc_self ha)] at hi hv
  have ht := hv.sub (constant_limit hc h hl)
  rw [sub_zero] at ht
  exact ht.congr' (hc.mono fun n hn => sub_eq_of_eq_add (hn a ha hi))

theorem angles_good : ∀ᵐ a ∂angles, Good (point a) := by
  let S := Ioo (-1:ℝ) 1 ∩ {x | ¬ Good x}
  have hz : volume S = 0 := measure_mono_null inter_subset_right (ae_iff.mp good_ae)
  have hd : DifferentiableOn ℝ angleOf S := by
    intro x hx
    have ha := differentiableAt_arccos.mpr
      (show x ≠ -1 ∧ x ≠ 1 from ⟨hx.1.1.ne',hx.1.2.ne⟩)
    exact (ha.div_const π).differentiableWithinAt
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hz
  rw [angles,ae_restrict_iff' measurableSet_Ioo,ae_iff]
  apply measure_mono_null _ hi
  intro a ha
  change ¬ (a ∈ Ioo (0:ℝ) 1 → Good (point a)) at ha
  push Not at ha
  exact ⟨point a,⟨point_mem ha.1, ha.2⟩,angleOf_point (Ioo_subset_Icc_self ha.1)⟩

theorem lp (hc : Constants b) (h : TypicalJ) (hl : Lower b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp G p angles ∧ Tendsto (fun n => eLpNorm (Gfinite n - G) p angles) atTop (𝓝 0) := by
  refine Lp_of_ae ?_ hp ht
  exact (ae_restrict_mem measurableSet_Ioo).and angles_good |>.mono fun a ha =>
    limit_good hc h hl ha.1 ha.2

end XXZ.Step70.Relative
