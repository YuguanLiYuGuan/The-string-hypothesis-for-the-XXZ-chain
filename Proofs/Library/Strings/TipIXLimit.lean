import StringsIX.TipIXWords

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Cluster.Transfer E} {U : Cluster.Flow E G} {V : ℂ → Cluster.Flow E G}
open Bethe

def twoEnds (F : Cluster.Transfer E) (A B : E →L[ℂ] E) : ℂ :=
  F.left ((A * F.P * B) F.right) / amplitude F

theorem twoEnds_limit [CompleteSpace E] [Nontrivial E]
    (g : Perron F) (A : Entries (freeExponent b z Δ) F U)
    (hp : Word false k P) (hq : Word true k Q)
    (hx : Cluster.Preserves (P k)) (hy : Cluster.Preserves (Q k)) :
    Tendsto (fun l => mean (freeExponent b z Δ l) (P l * Q l)) atTop
      (𝓝 (twoEnds F (U.operator (P k)) (U.operator (Q k)))) := by
  have hv : Cluster.Family (fun _ : Unit => F) :=
    ⟨continuous_const,continuous_const,continuous_const,continuous_const,fun _ => g.gap⟩
  obtain ⟨M,γ,_,_,he⟩ := hv.approximation
  have hm : Tendsto (fun n : ℕ => n-2*k) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m+2*k)] with n hn
    omega
  let f := fun X : E →L[ℂ] E =>
    F.left ((U.operator (P k)*X*U.operator (Q k)) F.right)
  have hc : Continuous f :=
    F.left.continuous.comp ((continuous_const.mul continuous_id |>.mul continuous_const).clm_apply
      continuous_const)
  refine (((hc.continuousAt (x:=F.P)).tendsto.comp ((power_limit (he ())).comp hm)).div
    (factor_limit (he ())) g.amplitude_ne).congr' ?_
  filter_upwards [eventually_ge_atTop (2*k),eventually_gt_atTop 0] with l hl hl'
  have ev : Evaluates U (pack (P l * Q l)) (U.operator (P k) * F.T^(l-2*k) * U.operator (Q k)) := by
    rw [hp.product hq hl,← A.transfer]
    exact Evaluates.pair (Evaluates.pair ⟨hx,rfl⟩ (Evaluates.identity U _)) ⟨hy,rfl⟩
  have hn : A.prefactor l ≠ 0 := by
    have ht := Complex.ofReal_ne_zero.mpr (partition_pos (free_self b z Δ l)).ne'
    rw [A.partition (free_self b z Δ) hl'] at ht
    exact left_ne_zero_of_mul ht
  symm
  rw [Cluster.trace_ratio,A.partition (free_self b z Δ) hl',A.scalar hl' ev,
    mul_div_mul_left _ _ hn]
  try rfl

#print axioms twoEnds_limit
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
