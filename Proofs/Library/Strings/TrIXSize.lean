import StringsIX.TrIXConvergence
import StringsIX.TrIXLinks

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
open SeriesEnd

def base (d B : ℝ) := major d B * Real.exp (12*d)

theorem major_mul (hd : 0 < d) (hB : 0 ≤ B) (hk : 0 < k) :
    major d (B * Real.exp (12*d*k)) ≤ base d B ^ k := by
  have ht : 0 < 1-Real.exp (-4*d) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hu : 1 ≤ major d B :=
    le_add_of_nonneg_right (div_nonneg (div_nonneg hB (Real.exp_pos _).le) ht.le)
  rw [base,mul_pow,←Real.exp_nat_mul,mul_comm (k:ℝ)]
  refine le_trans (b:=major d B * Real.exp (12*d*k)) ?_
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hu hk.ne') (Real.exp_pos _).le)
  have he : 1 ≤ Real.exp (12*d*k) := Real.one_le_exp_iff.mpr (by positivity)
  unfold major
  rw [add_mul,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact add_le_add he le_rfl

def shift (b ε : ℝ) (w : ℂ) := (w-b)/ε

theorem shift_ball (he : 0 < ε) (b r : ℝ) :
    Set.MapsTo (shift b ε) (ball (b:ℂ) (ε*r)) (ball 0 r) := by
  intro t ht
  rw [mem_ball_zero_iff,shift,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,
    div_lt_iff₀ he,mul_comm,←dist_eq_norm]
  exact ht

theorem initial (hp : Word ι k P) (b z Δ ε : ℝ) (t : ℂ) :
    ‖ratios (part b z Δ ε) (numerator b z Δ ε P) 0 t‖ ≤ 1 := by
  have hh : Energy.bonds Δ 0 = 0 := norm_le_zero_iff.mp (by simpa using bonds_norm Δ 0)
  rw [ratios,part_zero,div_one,numerator,hh,smul_zero,NormedSpace.exp_zero,one_mul]
  exact (norm_state_trace (free_self ..) _).trans (hp.norm_le 0)

#print axioms major_mul
#print axioms shift_ball
#print axioms initial
end XXZ.StringsIX.TraceLimit
end
