import StringsIX.CenterMean
import StringsIX.BoundaryProbability

/-! Conditional first moments. The multiplier in a product may depend on
the spectral line as well as on the volume. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter Finset
open scoped Topology
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Weights ι}
    {A B : ∀ L, ι L → ℂ} {x : ℕ → ℂ}
set_option maxHeartbeats 900000

def Vanishing (w : Weights ι) (X : ∀ L, ι L → ℂ) : Prop :=
  Tendsto (fun L => ∑ i, w.p L i * ‖X L i‖) atTop (𝓝 0)

namespace Vanishing

theorem of_major {q : ∀ L, ι L → ℝ}
    (h : Tendsto (fun L => ∑ i, w.p L i*q L i) atTop (𝓝 0))
    (he : ∀ᶠ L in atTop, ∀ i, ‖A L i‖ ≤ q L i) : Vanishing w A := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall (fun L => sum_nonneg (fun i _ =>
      mul_nonneg (w.pos _ _) (norm_nonneg _)))
  filter_upwards [he] with L hL
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (w.pos _ _)

theorem congr (h : Vanishing w A) (e : ∀ᶠ L in atTop, ∀ i, A L i = B L i) :
    Vanishing w B := by
  refine of_major (q:=fun L i => ‖A L i‖) h ?_
  filter_upwards [e] with L he i
  rw [he i]

theorem add (h : Vanishing w A) (k : Vanishing w B) :
    Vanishing w (fun L i => A L i + B L i) := by
  have e := Tendsto.add h k
  simp only [add_zero,←sum_add_distrib,←mul_add] at e
  exact of_major (q:=fun L i => ‖A L i‖+‖B L i‖) e
    (Eventually.of_forall fun L i => norm_add_le _ _)

theorem mul (h : Vanishing w A) {C : ℝ} (hc : ∀ᶠ L in atTop, ∀ i, ‖B L i‖ ≤ C) :
    Vanishing w (fun L i => B L i * A L i) := by
  refine of_major (q:=fun L i => C*‖A L i‖) ?_ ?_
  · have e := Tendsto.const_mul C h
    rw [mul_zero] at e
    refine e.congr (fun L => ?_)
    simp only [mul_sum,mul_left_comm C]
  filter_upwards [hc] with L hL i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)

theorem left (h : Vanishing w A) (c : ℂ) :
    Vanishing w (fun L i => c*A L i) :=
  h.mul (B:=fun _ _ => c) (C:=‖c‖) (Eventually.of_forall fun _ _ => le_rfl)

theorem sub (h : Vanishing w A) (k : Vanishing w B) :
    Vanishing w (fun L i => A L i - B L i) :=
  (h.add (k.left (-1))).congr (Eventually.of_forall fun _ _ => by ring)

theorem scalar (w : Weights ι) (h : Tendsto x atTop (𝓝 0)) :
    Vanishing w (fun L _ => x L) := by
  have h' := h.norm
  rw [norm_zero] at h'
  refine h'.congr' ?_
  filter_upwards [w.total] with n hn
  rw [← sum_mul,hn,one_mul]

theorem divide (w : Weights ι) (c : ℂ) :
    Vanishing w (fun L _ => c / (L:ℂ)) := by
  apply scalar
  have h : Tendsto (fun L : ℕ => ‖(L:ℂ)‖) atTop atTop := by
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop h)

theorem prob (h : Vanishing w A) : Tendsto (fun x : Sigma ι => A x.1 x.2) (large w) (𝓝 0) :=
  of_first_moment w _ h

#print axioms mul
#print axioms divide
#print axioms prob
end Vanishing
end XXZ.StringsIX.Prob
end
