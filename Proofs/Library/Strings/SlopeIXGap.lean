import StringsIX.SlopeIXBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A midpoint deficit at scale K/n only probes the right derivative.
No two-sided differentiability, or exclusion of multiple supporting
slopes, enters this part. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 210000

variable {p : ℝ → ℝ} {z a b x y : ℝ}

theorem approach_right (z : ℝ) {K : ℕ → ℝ} {k : ℝ}
    (hK : Tendsto K atTop (𝓝 k)) (hk : 0 < k) :
    Tendsto (fun n : ℕ => z + K n / (n:ℝ)) atTop (𝓝[>] z) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := hK.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x:=z)).add h
  filter_upwards [eventually_gt_atTop (0:ℕ),hK.eventually (lt_mem_nhds hk)] with n hn hn'
  exact lt_add_of_pos_right z (div_pos hn' (Nat.cast_pos.mpr hn))

theorem scale_slope (p : ℝ → ℝ) (z : ℝ) {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    k * slope p z (z+k/t) = t * (p (z+k/t) - p z) := by
  rw [slope_def_field,add_sub_cancel_left]
  field_simp

theorem midpoint_identity (p : ℝ → ℝ) (z : ℝ) {k t : ℝ}
    (hk : 0 < k) (ht : 0 < t) :
    k * (slope p z (z+k/t) - slope p z (z+(k/2)/t)) =
      t * (p z + p (z+k/t) - 2*p ((z + (z+k/t))/2)) := by
  have ht' : (z + (z+k/t))/2 = z + (k/2)/t := by ring
  rw [ht',mul_sub,scale_slope p z hk ht]
  have h := scale_slope p z (half_pos hk) ht
  linarith only [h]

theorem midpoint_of_right (z a : ℝ)
    (hr : Tendsto (slope p z) (𝓝[>] z) (𝓝 a)) {K : ℕ → ℝ} {k : ℝ}
    (hK : Tendsto K atTop (𝓝 k)) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (p z + p (z+K n/n) - 2*p ((z + (z+K n/n))/2))) atTop (𝓝 0) := by
  have h₁ := hr.comp (approach_right z hK hk)
  have h₂ := hr.comp (approach_right z (hK.div_const 2) (half_pos hk))
  have h := hK.mul (h₁.sub h₂)
  rw [sub_self,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hK.eventually (lt_mem_nhds hk)] with n hn hn'
  exact midpoint_identity p z hn' (Nat.cast_pos.mpr hn)

theorem midpoint (hp : ConvexOn ℝ univ p) (z K : ℝ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (p z + p (z+K/n) - 2*p ((z + (z+K/n))/2))) atTop (𝓝 0) :=
  midpoint_of_right z _ (right_limit hp z) (K:=fun _ => K) tendsto_const_nhds hK

theorem midpoint_nonneg (hp : ConvexOn ℝ univ p) (x y : ℝ) :
    0 ≤ p x + p y - 2*p ((x+y)/2) := by
  have hc := hp.2 (mem_univ x) (mem_univ y)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show 1/2*x + 1/2*y = (x+y)/2 by ring] at hc
  linarith only [hc]

theorem midpoint_eventually (hp : ConvexOn ℝ univ p) (z K : ℝ) (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ (n:ℝ) * (p z + p (z+K/n) - 2*p ((z + (z+K/n))/2)) ∧
      (n:ℝ) * (p z + p (z+K/n) - 2*p ((z + (z+K/n))/2)) < ε := by
  filter_upwards [(midpoint hp z K hK).eventually (gt_mem_nhds hε)] with n hn
  exact ⟨mul_nonneg (Nat.cast_nonneg n) (midpoint_nonneg hp z _),hn⟩

#print axioms XXZ.StringsIX.SlopeIX.approach_right
#print axioms XXZ.StringsIX.SlopeIX.scale_slope
#print axioms XXZ.StringsIX.SlopeIX.midpoint_identity
#print axioms XXZ.StringsIX.SlopeIX.midpoint_of_right
#print axioms XXZ.StringsIX.SlopeIX.midpoint
#print axioms XXZ.StringsIX.SlopeIX.midpoint_nonneg
#print axioms XXZ.StringsIX.SlopeIX.midpoint_eventually
end XXZ.StringsIX.SlopeIX
end
