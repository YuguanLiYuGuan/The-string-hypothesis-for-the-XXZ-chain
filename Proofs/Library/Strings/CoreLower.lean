import StringsIX.LowerIXRow
import StringsIX.CoreIteration

/-! The shorter auxiliary trace involves only the last quotient.
Each derivative is absorbed by one end block, in either orientation. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


def lo₀ (c : Model) (r : Bool) (i j : c.Core) : Product.State :=
  fun l => c.lowerPass (order r l) i j 0

def lo₁ (c : Model) (r : Bool) (i j : c.Core) : Product.State :=
  fun l => derivM (c.lowerPass (order r l) i j)

theorem lo_split (c : Model) (r : Bool) (i j : c.Core) (n m : ℕ) (z : ℂ) :
    c.lowerPass (order r (n+m)) i j z =
      ∑ l, join r (c.lowerPass (order r n) l j z) (c.lowerPass (order r m) i l z) := by
  ext x y
  rw [c.lower_entry,letters_split]
  simp only [run,List.map_append,List.prod_append,Matrix.mul_apply,Matrix.sum_apply,join,
    Matrix.of_apply,c.lower_entry]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem lo_cut₀ (c : Model) (r : Bool) (i j : c.Core) (n m : ℕ) :
    c.lo₀ r i j (n+m) = ∑ l, join r (c.lo₀ r l j n) (c.lo₀ r i l m) :=
  c.lo_split r i j n m 0

theorem lo_cut₁ (c : Model) (r : Bool) (i j : c.Core) (n m : ℕ) :
    c.lo₁ r i j (n+m) = ∑ l, (join r (c.lo₁ r l j n) (c.lo₀ r i l m) +
        join r (c.lo₀ r l j n) (c.lo₁ r i l m)) := by
  ext x y
  change deriv (fun z => c.lowerPass _ i j z x y) 0 = _
  simp only [c.lo_split r i j n m, Matrix.sum_apply, join, Matrix.of_apply,Matrix.add_apply]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ =>
    (c.diff_lower (order r n) l j (Product.first r n m x) (Product.first r n m y)).hasDerivAt.mul
    (c.diff_lower (order r m) i l (Product.last r n m x)
      (Product.last r n m y)).hasDerivAt)).deriv


theorem lower_cost (hs : c.strip) (b z Δ : ℝ) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ ∀ᶠ w in 𝓝 z,
      ∀ n r i j, fee (rootAt b w Δ) r (c.lo₀ r i j n) ≤ B * Real.exp (-g*n) := by
  obtain ⟨B,g,hB,hg,H⟩ := interior_bounds hs b z Δ
  obtain ⟨D,hD,hd⟩ := c.coefficient_bound
  refine ⟨D*B,g,by positivity,hg,?_⟩
  filter_upwards [H] with w hw n r i j
  have h := (hw n r i j).2
  rw [lo₀,c.lower_zero hs.1,fee,mul_assoc]
  split
  · rw [conjTranspose_smul,Terminal.freeNorm_smul,norm_star]
    exact mul_le_mul (hd j i) ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h)
      (Real.sqrt_nonneg _) hD.le
  rw [Terminal.freeNorm_smul]
  exact mul_le_mul (hd j i) ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h)
    (Real.sqrt_nonneg _) hD.le

#print axioms lo_cut₁
#print axioms lower_cost
end XXZ.StringsIX.Resonance.Model
end
