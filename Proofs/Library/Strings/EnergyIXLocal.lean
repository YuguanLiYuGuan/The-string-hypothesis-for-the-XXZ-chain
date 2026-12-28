import StringsIX.OppIXTempBulk
import StringsIX.VarIXCut
import AnnalsGibbs.SpinHomogeneous
import AnnalsGibbs.CovBound
import StringsIX.OppIXVarDecay

/-! Local energy density. We use the finite free-chain estimate
on the single bond, without any assumption of exact translation
invariance of finite-volume states. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.Energy
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {b z Δ C γ : ℝ} {L : ℕ}

open XXZ.StringsIX.Resonance.Model

def localBond (Δ : ℝ) : (k : ℕ) → Physical (k+1)
  | 0 => 0
  | k+1 => pair 1 Δ 0 (k+2) 0 1

theorem local_charge (Δ : ℝ) (k : ℕ) : Preserves (localBond Δ k) := by
  cases k with
  | zero => simp [localBond, Preserves]
  | succ k =>
    exact preserves_of_commute (totalSz_numberDown
      (totalSz_pair 1 Δ 0 (n := k+2) (i := 0) (j := 1) (by omega) (by omega)))

theorem translated (i : Fin (L-1)) :
    translates false (localBond Δ) L 1 i = pair 1 Δ 0 L i.val (i.val+1) := by
  have h (j k : ℕ) : insertAt false j k (localBond Δ 1) =
      pair 1 Δ 0 (j+2+k) j (j+1) := (pair_translates 1 Δ).2 j k |>.symm
  simp only [translates,Bool.false_eq_true,ite_false,h]
  have ht (M N j : ℕ) (e : M = N) :
      (e ▸ pair 1 Δ 0 M j (j+1)) = pair 1 Δ 0 N j (j+1) := by
    subst N
    rfl
  exact ht _ _ _ (insert_length false i)

def density (b z Δ : ℝ) := bulkMean (freeExponent b z Δ)
  (translates false (localBond Δ)) 1

theorem bond_error (hc : 1 ≤ C)
    (h : bulkBounds (freeExponent b z Δ) C γ)
    (i : Fin (L-1)) (m : ℕ) (hi : m ≤ i.val) (hj : i.val+m < L-1) :
    ‖mean (freeExponent b z Δ L) (pair 1 Δ 0 L i.val (i.val+1)) - density b z Δ‖ ≤
      C^3 * pairBound 1 Δ * Real.exp (-γ*m) := by
  have he := h.1 _ (local_charge Δ) L 1 m i hi hj
  rw [translated] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pair_norm ..) (pow_nonneg (zero_le_one.trans hc) _))
       (Real.exp_pos _).le)

theorem density_le (hc : 1 ≤ C) (h : bulkBounds (freeExponent b z Δ) C γ) :
    ‖density b z Δ‖ ≤ pairBound 1 Δ + C^3 * pairBound 1 Δ := by
  let X := pair 1 Δ 0 2 0 1
  let m := mean (freeExponent b z Δ 2) X
  have h₁ : ‖m‖ ≤ pairBound 1 Δ := (norm_state_trace (free_self b z Δ 2) X).trans
    (pair_norm ..)
  have h₂ : ‖m - density b z Δ‖ ≤ C^3 * pairBound 1 Δ := by
    simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using
      bond_error hc h (L:=2) ⟨0,by decide⟩ 0 (by decide) (by decide)
  calc
    _ = ‖m - (m - density b z Δ)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add h₁ h₂)

#print axioms bond_error
#print axioms density_le
end XXZ.AnnalsGibbs.Gibbs.Bond.Energy
end
