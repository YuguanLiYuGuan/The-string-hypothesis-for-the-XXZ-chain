import AnnalsGibbs.BondEnds

/-! Translation-invariant interactions of range one on the spin chain.
Each term on an interval of length d is a translate of the same
self-adjoint matrix, tensored with identities on the remaining sites.
Here the terms sum to the Gibbs exponent, with inverse temperature
absorbed and the sign reversed relative to the Hamiltonian. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

def Translates (d : ℕ) (F : ∀ n : ℕ, ℕ → Physical n) : Prop :=
  IsSelfAdjoint (F d 0) ∧
  ∀ l k : ℕ, F (l+d+k) l = leftPart false (l+d) k (rightPart false l d (F d 0))

def HomogeneousNearestNeighbour (H : Product.State) : Prop :=
  ∃ U V : ∀ n : ℕ, ℕ → Physical n,
    Translates 1 U ∧ Translates 2 V ∧
    ∀ n : ℕ, H n = (∑ p ∈ range n, U n p) + ∑ p ∈ range (n-1), V n p

theorem site_translate (l k : ℕ) {d i : ℕ} (hi : i < d) (a c : Bool) :
    leftPart false (l+d) k (rightPart false l d (E d i a c)) =
      E (l+d+k) (l+i) a c := by
  rw [right_E false l hi,
    left_E false k (show rightStart false l+i < l+d by simp [rightStart,hi])]
  simp [rightStart,leftStart]

theorem field_translates (z : ℝ) : Translates 1 (field z) := by
  refine ⟨field_star _ _ _, ?_⟩
  intro l k
  simp only [field,Sz,right_real,left_real,map_sub,site_translate l k (show 0 < 1 by decide),
    Nat.add_zero]

theorem pair_translates (b Δ : ℝ) :
    Translates 2 (fun n p => pair b Δ 0 n p (p+1)) := by
  refine ⟨pair_star _ _ _ (by decide), ?_⟩
  intro l k
  simp only [pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul,
    Sz,right_real,left_real,map_add,map_sub,map_mul,map_one,
    site_translate l k (show 0 < 2 by decide),site_translate l k (show 1 < 2 by decide),
    Nat.add_zero]

theorem free_homogeneous (b z Δ : ℝ) :
    HomogeneousNearestNeighbour (freeExponent b z Δ) :=
  ⟨field z, fun n p => pair b Δ 0 n p (p+1),field_translates z,
    pair_translates b Δ,free_sum b z Δ⟩

#print axioms site_translate
#print axioms field_translates
#print axioms pair_translates
#print axioms free_homogeneous
end XXZ.AnnalsGibbs.Gibbs.Bond
end
