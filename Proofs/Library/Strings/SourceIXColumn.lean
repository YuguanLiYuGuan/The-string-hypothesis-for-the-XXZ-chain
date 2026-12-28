import StringsIX.SourceIXTrace
import StringsIX.SourceIXTensor

/-! Weighted transfer with one variable highest weight and an ordered list of ordinary sites. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix Q.Generic.ABA
open Step61.Site.Fusion.Spin hiding localAction 
open scoped Kronecker
variable {L : ℕ} (l : List (Fin L)) (θ : Fin L → ℂ)

def full_matrix (e r u : ℂ) (w : Bool → ℂ) :=
  weighted w (Exchange.join (step c e (u+r)) (T l (c.eta 0) θ u))

theorem full_commute (hl : l.Nodup) (e r u v : ℂ) (w : Bool → ℂ)
    (ha : sinh (u-v+c.eta 0) ≠ 0) (h₀ : sinh (u-v)^2-sinh (c.eta 0)^2 ≠ 0) :
    Commute (full_matrix c l θ e r u w) (full_matrix c l θ e r v w) := by
  have h := extra c e (u+r) (v+r)
  rw [add_sub_add_right_eq_sub] at h
  exact Exchange.commute (together h (chain_RTT hl (c.eta 0) θ u v)) ha h₀ w

theorem full_mul (e r u : ℂ) (w : Bool → ℂ) (x : Fin c.s × Word L → ℂ)
    (i : Fin c.s) (y : Word L) :
    (full_matrix c l θ e r u w *ᵥ x) (i,y) =
    ∑ j, ∑ a, ∑ d, w a * step c e (u+r) a d i j *
      (T l (c.eta 0) θ u d a *ᵥ (fun k => x (j,k))) y := by
  simp only [full_matrix,weighted,join,mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

#print axioms full_commute
#print axioms full_mul
end XXZ.StringsIX.Highest.Exchange
end
