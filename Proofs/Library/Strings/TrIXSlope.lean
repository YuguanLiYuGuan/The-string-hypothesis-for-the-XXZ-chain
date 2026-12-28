import StringsIX.EnergyIXTrace
import StringsIX.EnergyIXLocal
import StringsIX.TipIXWords
import StringsIX.TrIXSummer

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

def diagBond (b z Δ : ℝ) := window (freeExponent b z Δ) false (localBond Δ 1)

theorem total_bond (b z Δ : ℝ) (n : ℕ) :
    mean (freeExponent b z Δ n) (Energy.bonds Δ n) = total (diagBond b z Δ) n := by
  let f (i : Fin (n-1)) := pair 1 Δ 0 n i.val (i.val+1)
  have he : Energy.bonds Δ n = ∑ i, f i := bonds_eq.trans (Fin.sum_univ_eq_sum_range _ _).symm
  rw [he,mean_sum,total,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  unfold diagBond window
  rw [show insertAt false i.val (n-2-i.val) (localBond Δ 1) =
    pair 1 Δ 0 (i.val+2+(n-2-i.val)) i.val (i.val+1) from (pair_translates 1 Δ).2 _ _ |>.symm]
  exact congrArg (fun l => mean (freeExponent b z Δ l) (pair 1 Δ 0 l i.val (i.val+1)))
    (show n = i.val+2+(n-2-i.val) by omega)

def diffLog (z Δ : ℝ) (n : ℕ) (x : ℝ) :=
  freeLog x z Δ (n+2) - freeLog x z Δ (n+1) - (freeLog x z Δ (n+1) - freeLog x z Δ n)

theorem raw (b z Δ : ℝ) (n : ℕ) :
    HasDerivAt (fun t => freeLog t z Δ n) (total (diagBond b z Δ) n).re b := by
  rw [←total_bond]
  have ht := (trace_derivative b z Δ n).log (partition_pos (free_self b z Δ n)).ne'
  unfold freeLog mean state Gibbs.normalized
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    mul_comm,← div_eq_mul_inv]
  exact ht

theorem mixed_deriv (h : Deletion (freeExponent b z Δ) C γ) (n : ℕ) :
    ∃ a, HasDerivAt (diffLog z Δ (n+1)) a b ∧
      ‖a‖ ≤ 2*(n+1:ℝ) * (C*‖localBond Δ 1‖ * Real.exp (-γ * (↑(n/4):ℝ))) := by
  let f := diagBond b z Δ
  let y := total f (n+3) - total f (n+2) - (total f (n+2) - total f (n+1))
  refine ⟨y.re,?_,(abs_re_le_norm y).trans (total_le ?_ ?_)⟩
  · unfold y
    simp only [sub_re]
    exact ((raw b z Δ (n+3)).sub (raw b z Δ (n+2))).sub
      ((raw b z Δ (n+2)).sub (raw b z Δ (n+1)))
  · intro i j hi
    rw [norm_sub_rev]
    exact (h false _ (localBond Δ 1) (by decide) i j (n/4)).1 (by omega) _ (by omega)
  · intro i j hj
    rw [norm_sub_rev]
    exact (h false _ (localBond Δ 1) (by decide) i j (n/4)).2 (by omega) _ (by omega)

#print axioms total_bond
#print axioms raw
#print axioms mixed_deriv
end XXZ.StringsIX.TraceLimit
end
