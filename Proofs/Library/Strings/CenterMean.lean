import StringsIX.Large

/-! Conditional absolute mean at a diverging volume.
All scalars in the equation are allowed to depend on the length. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter Finset
open scoped Topology
set_option maxHeartbeats 650000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Weights ι}
    {A B : ∀ L, ι L → ℂ} {x : ℕ → ℂ}

def Negligible (w : Weights ι) (A : ∀ L, ι L → ℂ) : Prop :=
  Tendsto (fun L => (∑ i, w.p L i*‖A L i‖)/(L:ℝ)) atTop (𝓝 0)

namespace Negligible

theorem of_majorant {q : ∀ L, ι L → ℝ}
    (h : Tendsto (fun L => (∑ i, w.p L i*q L i)/(L:ℝ)) atTop (𝓝 0))
    (he : ∀ᶠ L in atTop, ∀ i, ‖A L i‖ ≤ q L i) : Negligible w A := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun L => div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (w.pos _ _) (norm_nonneg _)) (Nat.cast_nonneg _)
  filter_upwards [he] with L hL
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (w.pos _ _)) (Nat.cast_nonneg _)

theorem congr (h : Negligible w A) (e : ∀ᶠ L in atTop, ∀ i, A L i = B L i) :
    Negligible w B := by
  refine of_majorant (q:=fun L i => ‖A L i‖) h ?_
  filter_upwards [e] with L he i
  rw [he i]

theorem add (h : Negligible w A) (k : Negligible w B) :
    Negligible w (fun L i => A L i + B L i) := by
  have e := Tendsto.add h k
  simp only [add_zero,←add_div,←sum_add_distrib,←mul_add] at e
  exact of_majorant (q:=fun L i => ‖A L i‖+‖B L i‖) e
    (Eventually.of_forall fun L i => norm_add_le _ _)

theorem sub (h : Negligible w A) (k : Negligible w B) :
    Negligible w (fun L i => A L i - B L i) := by
  have e := Tendsto.add h k
  simp only [add_zero,←add_div,←sum_add_distrib,←mul_add] at e
  exact of_majorant (q:=fun L i => ‖A L i‖+‖B L i‖) e
    (Eventually.of_forall fun L i => norm_sub_le _ _)

theorem mul (h : Negligible w A) {C : ℝ} (hc : ∀ᶠ L in atTop, ‖x L‖ ≤ C) :
    Negligible w (fun L i => x L * A L i) := by
  refine of_majorant (q:=fun L i => C*‖A L i‖) ?_ ?_
  · have e := Tendsto.const_mul C h
    rw [mul_zero] at e
    refine e.congr (fun L => ?_)
    simp only [← mul_div_assoc,mul_sum,mul_left_comm C]
  filter_upwards [hc] with L hL i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

theorem size (w : Weights ι) (h : Tendsto (fun n => ‖x n‖/(n:ℝ)) atTop (𝓝 0)) :
    Negligible w (fun L _ => x L) := by
  apply h.congr'
  filter_upwards [w.total] with n hn
  rw [← sum_mul,hn,one_mul]

theorem shift (w : Weights ι) {z : ℂ} (h : Tendsto x atTop (𝓝 z)) :
    Negligible w (fun L _ => (L:ℂ)*(x L - z)) := by
  apply size
  have e := (h.sub_const z).norm
  rw [sub_self,norm_zero] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_mul,Complex.norm_natCast,mul_div_cancel_left₀ _ (by positivity)]

#print axioms of_majorant
#print axioms add
#print axioms sub
#print axioms mul
#print axioms shift
end Negligible
end XXZ.StringsIX.Prob
end
