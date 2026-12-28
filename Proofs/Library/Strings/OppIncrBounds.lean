import StringsIX.OppIncrement
import StringsIX.OppCaps

/-! A bound independent of the length in operator norm, combined with a
decaying bound for each increment and its adjoint in the free Gibbs state. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}


def size (M : ℕ) : ℝ := Fintype.card (Aux M)
lemma size_pos (M : ℕ) : 0 < size M := by unfold size; positivity

theorem Caps.firstCol (h : Caps hp u b w Δ B K δ) (i : Aux M) :
    ‖columnD M η u 0 1 i‖ ≤ B := by simpa using h.col 1 0 i

theorem Caps.resp (h : Caps hp u b w Δ B K δ) (k : ℕ) :
    ‖response hp u k‖ ≤ size M * (B * B) := by
  rw [response,norm_transport]
  refine (norm_sum_le _ _).trans ?_
  have eq : size M * (B*B) = ∑ _ : Aux M, B * B := by simp [size]
  rw [eq]
  refine sum_le_sum fun i _ => (norm_join _ _ _).trans ?_
  exact mul_le_mul (h.firstCol i) (h.row k i) (norm_nonneg _) h.pos.le

theorem Caps.diff_op (h : Caps hp u b w Δ B K δ) (k : ℕ) :
    ‖diffF (response hp u) k‖ ≤ 2 * (size M * (B*B)) := by
  cases k with
  | zero => rw [diffF_zero]; exact (h.resp 0).trans (by linarith [size_pos M, norm_nonneg (response hp u 0), h.resp 0])
  | succ n =>
    rw [diffF_succ,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (h.resp _) ?_)
    exact (norm_join _ _ _).trans (by simpa using h.resp n)

def incrementCost (M : ℕ) (B K δ : ℝ) : ℝ :=
  2 * (size M * (B*B)) + 2 * (size M * (Real.sqrt K*B*
    (size M * (Real.sqrt K*B*B)))) * Real.exp δ

theorem Caps.increment (h : Caps hp u b w Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) (k : ℕ) :
    let A := diffF (response hp u) k
    ‖A‖ ≤ incrementCost M B K δ ∧
    freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
      incrementCost M B K δ * Real.exp (-δ*k) := by
  have hB := h.pos
  have hK := h.kg
  have hS := size_pos M
  have hcost : 2 * (size M * (B*B)) ≤ incrementCost M B K δ :=
    le_add_of_nonneg_right (by positivity)
  refine ⟨(h.diff_op k).trans hcost,?_⟩
  cases k with
  | zero =>
    rw [diffF_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact (Both.of_norm (b:=b) (z:=w) (Δ:=Δ) (h.resp 0)).cost.trans hcost
  | succ n =>
    rw [step_response_full hp hg]
    refine (Both.cast (Both.sum fun i => Both.attach (Both.of_norm (h.firstCol i))
      (Both.sum fun a => Both.attach (h.res n a i) (Both.of_norm (h.row 1 a))
        hK.le h.cut) hK.le h.cut) _).cost.trans ?_
    change 2 * (size M * (Real.sqrt K*B*
      (size M * (Real.sqrt K*(B*Real.exp (-δ*n))*B)))) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show 0 ≤ 2 * (size M * (B*B)) by positivity))
      (Real.exp_pos _).le)
    rw [Nat.cast_succ,mul_assoc _ (Real.exp δ),← Real.exp_add,
      show δ + -δ * ((n:ℝ)+1) = -δ*n by ring]
    exact le_of_eq (by ring)

#print axioms Caps.increment
end XXZ.StringsIX.Resonance.Opp
end
