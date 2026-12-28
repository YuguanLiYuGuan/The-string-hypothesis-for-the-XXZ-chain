import StringsIX.ThermoSeparate
import StringsIX.ThermoLaw
import StringsIX.ThermoPress

/-! A block event separated after cut costs forces a quantitative strict
convexity estimate at the midpoint. No infinite-volume correlations enter. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Filter Product Step61.Site.Fusion.Spin.Pass Real XXZ.StringsIX.Thermo
open scoped Topology
variable {b Δ z u C r : ℝ} {n : ℕ} {A : Finset (Word n)}
set_option maxHeartbeats 1200000

theorem gibbs_affinity (b Δ z u : ℝ) (n : ℕ) :
    ∑ x : Word n, √(spinLaw b Δ z n x * spinLaw b Δ u n x) =
      exp (freeLog b ((z+u)/2) Δ n - (freeLog b z Δ n + freeLog b u Δ n)/2) := by
  let v := (z+u)/2
  let h := freeLog b v Δ n - (freeLog b z Δ n + freeLog b u Δ n)/2
  have he : ∑ x, spinLaw b Δ v n x = 1 := diag_sum (free_self _ _ _ _)
  calc
    _ = ∑ x : Word n, spinLaw b Δ v n x * exp h := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hp := prob_pos b Δ v n x
      rw [prob_change b Δ v z,prob_change b Δ v u]
      rw [show spinLaw b Δ v n x * exp ((z-v)*moment x - freeLog b z Δ n + freeLog b v Δ n) *
            (spinLaw b Δ v n x * exp ((u-v)*moment x - freeLog b u Δ n + freeLog b v Δ n)) =
          (spinLaw b Δ v n x * exp h)^2 by
            rw [mul_mul_mul_comm,← exp_add,mul_pow,← exp_nat_mul,sq (spinLaw b Δ v n x)]
            unfold h v
            push_cast
            ring_nf]
      exact Real.sqrt_sq (by positivity)
    _ = _ := by rw [← Finset.sum_mul,he,one_mul]

theorem separated_gap (hp : Control (spinLaw b Δ z) C) (hq : Control (spinLaw b Δ u) C)
    (hn : 0 < n) (hu : C^3*r ≤ event (spinLaw b Δ z n) A)
    (hv : C^3*event (spinLaw b Δ u n) A ≤ r/4) (hr : r ≤ 1) :
    r/4 ≤ n * (pressure b Δ z + pressure b Δ u - 2*pressure b Δ ((z+u)/2)) := by
  have hl (w : ℝ) : Tendsto (fun m : ℕ => freeLog b w Δ (m*n) / m) atTop
      (𝓝 ((n:ℝ) * pressure b Δ w)) := by
    have ht : Tendsto (fun m : ℕ => m*n) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hn) tendsto_id
    have he := ((free_pressure b Δ w).comp ht).const_mul (n:ℝ)
    refine he.congr' (.of_forall fun m => ?_)
    simp only [Function.comp_apply,Nat.cast_mul]
    have h : (n:ℝ) ≠ 0 := by positivity
    rw [← mul_div_assoc,mul_comm (m:ℝ),mul_div_mul_left _ _ h]
  rw [mul_sub,mul_add,mul_left_comm (n:ℝ) 2]
  refine ge_of_tendsto (((hl z).add (hl u)).sub ((hl ((z+u)/2)).const_mul 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h := total_bound hp hq hu hv hr m
  rw [gibbs_affinity] at h
  have h' := h.trans (pow_le_pow_left₀ (by linarith) (show 1-r/8 ≤ exp (-(r/8)) by
    linarith [Real.add_one_le_exp (-(r/8))]) m)
  rw [← Real.exp_nat_mul,Real.exp_le_exp] at h'
  change r/4 ≤ freeLog b z Δ (m*n)/m + freeLog b u Δ (m*n)/m - 2*(freeLog b ((z+u)/2) Δ (m*n)/m)
  have h₀ : (0:ℝ) < m := by positivity
  field_simp
  linarith

#print axioms gibbs_affinity
#print axioms separated_gap
end XXZ.AnnalsGibbs.Gibbs.Bond
end
