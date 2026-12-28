import StringsIX.TrIXLinks
import StringsIX.TrIXSlope

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

def amplitude (d C Δ : ℝ) := 2 * C * ‖localBond Δ 1‖ * Real.exp (128*d) / d

theorem amplitude_nonneg (hd : 0 < d) (hC : 2 ≤ C) (Δ : ℝ) :
    0 ≤ amplitude d C Δ := by
  have hc : 0 ≤ C := by linarith
  unfold amplitude
  positivity

theorem estimate (hd : 0 < d) (hC : 2 ≤ C) (Δ : ℝ) (n : ℕ) :
    2*(n+1:ℝ) * (C*‖localBond Δ 1‖ * Real.exp (-(128*d) * (↑(n/4):ℝ))) ≤
    amplitude d C Δ * Real.exp (-12*d*(↑n+1)) := by
  have hc : 0 ≤ C := by linarith
  have he : (n:ℝ)+1 ≤ 4*↑(n/4)+4 := by exact_mod_cast (show n+1 ≤ 4*(n/4)+4 by omega)
  have ht : (n:ℝ)+1 ≤ Real.exp (d*(n+1:ℝ)) / d := by
    rw [le_div_iff₀ hd,mul_comm]
    linarith [Real.add_one_le_exp (d*(n+1:ℝ))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ C * ‖localBond Δ 1‖ * Real.exp (-(128*d) * (↑(n/4):ℝ)))).trans ?_
  calc
    _ = 2*C*‖localBond Δ 1‖ / d * Real.exp (d*(n+1:ℝ) + -(128*d)*↑(n/4)) := by
      rw [Real.exp_add]
      ring
    _ ≤ 2*C*‖localBond Δ 1‖ / d * Real.exp (128*d + -12*d*(n+1:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) (n/4))]
    _ = _ := by unfold amplitude; rw [Real.exp_add]; ring

theorem Interval.raw (h : Interval b z Δ ε d C) (hx : |x| ≤ 1) (n : ℕ) :
    |diffLog z Δ (n+1) (b+ε*x) - diffLog z Δ (n+1) b| ≤
      amplitude d C Δ * Real.exp (-12*d*(↑n+1)) := by
  have ht := h.small
  have hb : b ∈ Set.Icc (b-ε) (b+ε) := ⟨by linarith,by linarith⟩
  have hs : |ε*x| ≤ ε := by rw [abs_mul,abs_of_pos ht]; exact mul_le_of_le_one_right ht.le hx
  have hu : b+ε*x ∈ Set.Icc (b-ε) (b+ε) :=
    ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩
  have hg := (convex_Icc (b-ε) (b+ε)).norm_image_sub_le_of_norm_deriv_le
    (f:=diffLog z Δ (n+1))
    (fun u hU => (mixed_deriv (h.bulk u hU) n).choose_spec.1.differentiableAt)
    (fun u hU => by
      obtain ⟨a,ha,hv⟩ := mixed_deriv (h.bulk u hU) n
      rw [ha.deriv]
      exact hv.trans (estimate h.pos h.coeff Δ n)) hb hu
  rw [Real.norm_eq_abs,add_sub_cancel_left,Real.norm_eq_abs] at hg
  exact hg.trans (mul_le_of_le_one_right (mul_nonneg (amplitude_nonneg h.pos h.coeff Δ)
    (Real.exp_pos _).le) (hs.trans h.unit))

#print axioms amplitude_nonneg
#print axioms estimate
#print axioms Interval.raw
end XXZ.StringsIX.TraceLimit
end
