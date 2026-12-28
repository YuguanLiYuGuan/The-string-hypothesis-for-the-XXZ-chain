import StringsIX.WardIXSum
import StringsIX.WardIXRotate

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Centered Centered.Cluster
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


theorem finite (K D X : Physical n) (hk : IsSelfAdjoint K) (hd : IsSelfAdjoint D)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*‖mean K (ad D X)‖ ≤ t^2*‖ad D (ad D K)‖ + 2*‖X‖^2 := by
  have bound (V : Physical n) : (mean K V).re ≤ ‖V‖ :=
    (Complex.re_le_norm _).trans (norm_state_trace hk V)
  have he : 2*t*‖mean K (ad D X)‖ ≤ t^2*(mean K (ad D (ad D K))).re +
      ((mean K (star X * X)).re + (mean K (X * star X)).re) := by
    obtain ⟨U,x,c,hc,hk',h⟩ := transport K hk
    have hsub (A B : Physical n) : U (ad A B) = ad (U A) (U B) := by
      simp only [ad,map_sub,map_mul]
    simp only [h,hsub,hk',map_mul,map_star]
    exact diagonal_bound hc ht x (U D) (U X) (by rw [IsSelfAdjoint,←map_star,hd])
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left (bound _) (sq_nonneg _)) ?_)
  have p := (bound (star X * X)).trans (norm_mul_le ..)
  have q := (bound (X * star X)).trans (norm_mul_le ..)
  rw [Matrix.star_eq_conjTranspose,Matrix.l2_opNorm_conjTranspose] at p q
  rw [Matrix.star_eq_conjTranspose]
  nlinarith

#print axioms finite
end XXZ.StringsIX.EndSpin
end
