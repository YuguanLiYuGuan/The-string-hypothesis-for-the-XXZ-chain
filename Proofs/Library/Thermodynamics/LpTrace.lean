import XXZ.PhaseFourLpKernel

/-! Uniform Lp control for the determinant. All estimates count roots with
their full multiplicity, in the Δ plane. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace XXZ.Step70
open Arithmetic

theorem root_sum_bound {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : Multiset ℂ) (hz : ∀ z ∈ s, ‖z/2‖ ≤ coarseRadius) :
    eLpNorm (fun a => (s.map (fun z => kernel (point a) (z/2))).sum) p angles ≤
      s.card * Kp p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hu := eLp_kernel (hz _ (Multiset.mem_cons_self ..)) hp
    have hv := ih (fun w hw => hz _ (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm ((s.card:ℝ≥0∞)*Kp p)]
    exact (eLpNorm_add_le (μ:=angles) (f:=fun a => kernel (point a) (z/2))
      (g:=fun a => (s.map (fun w => kernel (point a) (w/2))).sum) hp).trans (add_le_add hu hv)

theorem V_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    eLpNorm (fun a => V n (point a)) p angles ≤ Kp p := by
  let m := (xxzPoly n).natDegree
  have hmp : 0 < m := xxzPoly_pos hn
  have hm : 0 < (m : ℝ) := by exact_mod_cast hmp
  have hne : xxzPoly n ≠ 0 := fun he => by simp [m,he] at hmp
  let s := (polyC (xxzPoly n)).roots
  let F := fun a => (s.map (fun z => kernel (point a) (z/2))).sum
  have hb : eLpNorm F p angles ≤ (m : ℝ≥0∞) * Kp p := by
    simpa only [s,card_roots_polyC,m] using root_sum_bound hp s (radiusBound n hn)
  have he : (fun a => V n (point a)) = (m:ℝ)⁻¹ • F := by
    funext a
    rw [V,potential_eq hne (xxzPoly_noReal n),rootAvg,div_eq_inv_mul]
    rfl
  rw [he,eLpNorm_const_smul,←ofReal_norm,Real.norm_of_nonneg (inv_pos.mpr hm).le,
    ENNReal.ofReal_inv_of_pos hm,ENNReal.ofReal_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast hmp.ne') (by simp),one_mul]

theorem Gfinite_bound {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∀ᶠ n in atTop, eLpNorm (Gfinite n) p angles ≤ 8 * (Kp p + 1) := by
  filter_upwards [eventually_ge_atTop 2,at_origin.eventually (Metric.ball_mem_nhds 0 one_pos)]
    with n hn h
  have hv : ‖V n 0‖ ≤ 1 := by simpa [Metric.mem_ball] using h.le
  have hd : ‖density n‖ₑ ≤ (8:ℝ≥0∞) := by
    rw [←ofReal_norm,Real.norm_of_nonneg (le_trans (by norm_num) (density_mem hn).1)]
    exact (ENNReal.ofReal_le_ofReal (density_mem hn).2).trans (by norm_num)
  have h0 : eLpNorm (fun _ : ℝ => V n 0) p angles ≤ 1 := by
    simpa [angles,Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound (p:=p)
      (show AEStronglyMeasurable (fun _ : ℝ => V n 0) angles from aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hv)
  have he : Gfinite n = density n • ((fun a => V n (point a)) - (fun _ => V n 0)) :=
    funext fun a => traceValue_eq hn (point a)
  rw [he,eLpNorm_const_smul]
  exact mul_le_mul' hd ((eLpNorm_sub_le hp).trans (add_le_add (V_bound hp hn) h0))

end XXZ.Step70

