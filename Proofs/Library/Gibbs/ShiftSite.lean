import AnnalsGibbs.ShiftTail

/-! Distances are measured from the physical first site, not from
the first of the tensor factors in a chosen ordering. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

def start (r : Bool) (i : Site d n) := offset r i.val (n-(i.val+d))

theorem shifted_block (hh : IsSelfAdjoint (H (l+d+k))) (r : Bool)
    (Y : Physical (l+d+k)) (he :
      state (H (l+d+k)) * Y = state (H (l+d+k)) -
        replaced (root H) r l d k * (replaced (root H) r l d k)ᴴ) :
    Y = oneSide r l d k (H (l+d+k)) := by
  have hu : IsUnit (state (H (l+d+k))) := by
    have hs : (root H (l+d+k))ᴴ = root H (l+d+k) := (CFC.sqrt_nonneg _).posSemidef.isHermitian
    rw [← root_eq _ hh,hs]
    exact (root_unit hh).mul (root_unit hh)
  apply hu.mul_left_cancel
  rw [he,oneSide_state,replaced_eq,root_eq _ hh]

variable (b z Δ : ℝ)

theorem shifted_approx (r : Bool) (hd : d ≤ n) (i : Site d n) (R : ℕ) :
    let X := shifted (freeExponent b z Δ) r d n i
    let C := controlSize b z Δ d
    ‖X‖ ≤ shiftCost C d ∧
      ∃ Y : Physical n, ‖X-Y‖ ≤ shiftError C d R ∧
        ∀ p : ℕ, p+R+1 < start r i ∨ start r i+d+R < p → Away Y p := by
  have hh := free_self b z Δ n
  have hs := shifted_state hh r i
  dsimp only [start]
  generalize shifted (freeExponent b z Δ) r d n i = X at hs ⊢
  have hi : i.val+d+(n-(i.val+d)) = n := by omega
  unfold interval at hs
  rw [dite_eq_left hi] at hs
  generalize i.val = l at *
  generalize n-(l+d) = k at *
  clear hd i
  subst n
  rw [shifted_block hh r X hs]
  obtain ⟨ha,hb⟩ := oneSide_xxz b z Δ r l d k R
  exact ⟨ha,_,hb,fun _ h => truncated_away _ _ _ _ _ _ _ _ h⟩

theorem replace_fixed (r : Bool) (X : Physical (l+d+k))
    (hc : ∀ i j, Commute X (unitBlock r l d k i j)) :
    replaceBlock r l d k X = X := by
  have he : replaceBlock r l d k X = X * replaceBlock r l d k 1 := by
    simp only [replaceBlock, mul_one, mul_smul_comm, Finset.mul_sum]
    refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [← Matrix.mul_assoc, (hc i j).eq]
  rw [he, replace_identity, mul_one]

theorem shifted_orthogonal (r : Bool) (hd : d ≤ n) (i : Site d n) (Y : Physical n)
    (h : ∀ (l k : ℕ) (he : l+d+k = n), l = i.val →
      ∀ a e, Commute Y (he ▸ (unitBlock r l d k a e))) (hh : IsSelfAdjoint (H n)) :
    (state (H n) * shifted H r d n i * Y).trace = 0 := by
  rw [shifted_state hh, Matrix.sub_mul, trace_sub]
  have hi : i.val+d+(n-(i.val+d)) = n := by omega
  unfold interval
  rw [dite_eq_left hi]
  generalize i.val = l at h hi ⊢
  generalize n-(l+d) = k at hi ⊢
  specialize h l k hi rfl
  clear i hd
  subst n
  rw [replaced_eq,root_eq _ hh,replace_dual,replace_fixed r Y h,sub_self]

#print axioms shifted_block
#print axioms shifted_approx
#print axioms replace_fixed
#print axioms shifted_orthogonal

end XXZ.AnnalsGibbs.Gibbs.Bond
end
