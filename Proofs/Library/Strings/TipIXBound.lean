import StringsIX.TipIXChart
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
variable {L : ℂ → E →L[ℂ] ℂ} {R : ℂ → E}
variable {A : ℂ → E →L[ℂ] E} {t : ℂ}

def coeff (L : ℂ → E →L[ℂ] ℂ) (R : ℂ → E) (A : ℂ → E →L[ℂ] E) (t : ℂ) :=
  ‖L t‖ * ‖A t‖ * ‖R t‖ * ‖(L t (A t (R t)))⁻¹‖

theorem Chart.continuous (h : Chart V L R A t) : ContinuousAt (coeff L R A) t :=
  (((h.left.continuousAt.norm.mul h.proj.continuousAt.norm).mul
    h.right.continuousAt.norm).mul
    ((analytic_apply h.left (analytic_apply h.proj h.right)).continuousAt.inv₀ h.den).norm)

def both (V : ℂ → Cluster.Flow E G) (L : ℂ → E →L[ℂ] ℂ) (R : ℂ → E)
    (A : ℂ → E →L[ℂ] E) (X Y : Product.Physical k) (t : ℂ) :=
  L t ((((V t).operator X)*A t*((V t).operator Y)) (R t)) / L t (A t (R t))

theorem Chart.analytic (h : Chart V L R A t) (X Y : Product.Physical k) :
    AnalyticAt ℂ (both V L R A X Y) t :=
  AnalyticAt.fun_div
    (analytic_apply h.left (analytic_apply
      (((h.sites.operator X).mul h.proj).mul (h.sites.operator Y)) h.right))
    (analytic_apply h.left (analytic_apply h.proj h.right)) h.den

theorem estimate {D : ℝ} (hk : 0 < k)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hd : (V t).cost ≤ D) (hc : coeff L R A t ≤ C)
    (hp : Word false k P) (hq : Word true k Q)
    (hx : Cluster.Preserves (P k)) (hy : Cluster.Preserves (Q k)) :
    ‖both V L R A (P k) (Q k) t‖ ≤ (C*(4*D)^4)^k := by
  let B := (V t).operator (P k)
  let J := (V t).operator (Q k)
  have hb : ‖B‖ ≤ (4*D)^(k+1) := (Cluster.Flow.operator_bound hd hx).trans
    (mul_le_of_le_one_right (by positivity) (hp.norm_le _))
  have hj : ‖J‖ ≤ (4*D)^(k+1) := (Cluster.Flow.operator_bound hd hy).trans
    (mul_le_of_le_one_right (by positivity) (hq.norm_le _))
  have hM := (norm_mul_le (B*A t) J).trans
    (mul_le_mul ((norm_mul_le B _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
       hj (norm_nonneg _) (by positivity))
  have ha := ((B*A t*J).le_opNorm (R t)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have he := ((L t).le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have ht : 1 ≤ 4*D := by linarith
  rw [both,div_eq_mul_inv,norm_mul]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [mul_pow C,←pow_mul]
  have hr := mul_le_mul (hc.trans (show C ≤ C^k from by simpa using pow_le_pow_right₀ hC (show 1 ≤ k from hk)))
    (pow_le_pow_right₀ ht (show k+1+(k+1) ≤ 4*k by omega)) (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) hr
  rw [pow_add _ (k+1) (k+1)]
  unfold coeff
  ring

#print axioms Chart.continuous
#print axioms Chart.analytic
#print axioms estimate
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
