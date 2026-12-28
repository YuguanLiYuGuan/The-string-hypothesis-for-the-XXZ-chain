import StringsIX.BandIXSites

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
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem pairCost_pos (Δ : ℝ) : 0 ≤ pairCost Δ := by unfold pairCost; positivity

theorem basis_bound (i j : Edge d) : Bound 1 (basisOp i j) 1 := by
  have hs : Bound 1 (fun R => onSecond (Spins R) (Matrix.single i.2.1 j.2.1 (1:ℂ))) 1 :=
    (Bound.pure Word.one Word.one (small_single i.2.1 j.2.1)).congr
      (Eventually.of_forall fun R => by simp [atom,extend_one])
  have h := ((at_site d true (Nat.lt_succ_self 0) i.1 j.1).mul
    (at_site d false (Nat.lt_succ_self 0) i.2.2 j.2.2)).mul hs
  rw [one_mul,one_mul] at h
  refine h.congr ?_
  filter_upwards with R
  simp [up,unitAt,site,basisOp,extend_mul]

def variation (Y : Square (Edge d) ℂ) : ℝ := ∑ i, ∑ j, ‖Y i j‖

theorem edge_bound (Y : Square (Edge d) ℂ) : Bound 1 (edgeOp Y) (variation Y) := by
  refine bound_sum _ _ _ (fun i _ => bound_sum _ _ _ (fun j _ => ?_))
  simpa only [mul_one] using (basis_bound i j).smul (Y i j)

theorem closing_bound (Δ : ℝ) (d : ℕ) : Bound 1 (close d Δ) (pairCost Δ) := by
  refine (at_pair d Δ true false (Nat.lt_succ_self 0) (Nat.lt_succ_self 0)).congr ?_
  filter_upwards with R
  simp only [close,up,site,ite_true,Bool.false_eq_true,ite_false,Nat.sub_zero]

theorem ordinary_bound (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (d : ℕ) :
    Bound 1 (ordinary W d - base d Δ) (pairCost Δ) :=
  (closing_bound Δ d).congr ((eventually_ge_atTop 2).mono fun _ hR => (ordinary_base hW hw hΔ d hR).symm)

theorem extra_bound (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hy : Good W d a) :
    Bound 1 (extra W d a - base d Δ) (variation (perturbation (d:=d) W a) + pairCost Δ) :=
  ((edge_bound (perturbation W a)).add (closing_bound Δ d)).congr
    ((eventually_ge_atTop 2).mono fun _ hR => (extra_base hW hw hΔ hy hR).symm)

#print axioms pairCost_pos
#print axioms basis_bound
#print axioms edge_bound
#print axioms closing_bound
#print axioms ordinary_bound
#print axioms extra_bound
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
