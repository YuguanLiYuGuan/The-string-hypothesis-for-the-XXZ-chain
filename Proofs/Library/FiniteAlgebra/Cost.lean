import XXZ.PhaseThreeReduce
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort

/-! Step 40, §4. Weight with a binary tie breaker. There is no need
for a general existence theorem about standard monomials. The second
summand separates the square-free words and respects multiplication. -/
noncomputable section
open Finset
namespace XXZ.Step37.Reduce.Greedy
variable {i j k L : ℕ}

def base (L : ℕ) := 1 + 2*2^L + ∑ i ∈ range L, 2^i

def score (L i : ℕ) := weight L i * base L + 2^i

def cost (L : ℕ) (l : List ℕ) := (l.map (score L)).sum

@[simp] theorem cost_cons (l : List ℕ) : cost L (i::l) = score L i + cost L l := by
  simp only [cost,List.map_cons,List.sum_cons]

theorem score_pos (L i : ℕ) : 0 < score L i := by
  unfold score
  positivity

theorem score_strict (hi : i < j) (hj : j ≤ L) : score L i < score L j := by
  have h : weight L i ≤ weight L j := by
    unfold weight
    have aux : (0:ℤ) ≤ ((j:ℤ)-i)*(2*L-i-j) := mul_nonneg (by omega) (by omega)
    zify [show i ≤ 2*L by omega,show j ≤ 2*L by omega]
    linarith
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h)
    (Nat.pow_lt_pow_right (by decide) hi)

theorem score_lt (hj : j < L) (hi : i ≤ L) (hk : k ≤ L) (hs : i+k ≤ 2*j)
    (hne : (i,k) ≠ (j,j)) : score L i + score L k < score L j + score L j := by
  have h := Nat.mul_le_mul_right (base L) (weight_lt hj hi hk hs hne)
  rw [Nat.succ_mul,add_mul,add_mul] at h
  have hi' : 2^i ≤ 2^L := Nat.pow_le_pow_right (by decide) hi
  have hk' : 2^k ≤ 2^L := Nat.pow_le_pow_right (by decide) hk
  have hb : 2*2^L < base L := by unfold base; omega
  have hp : 0 < 2^j := by positivity
  unfold score
  omega

def indices (s : Finset ℕ) := s.sort (· ≤ ·)

@[simp] theorem mem_indices (s : Finset ℕ) (i : ℕ) : i ∈ indices s ↔ i ∈ s := by
  simp [indices]

theorem cost_sum (s : Finset ℕ) : cost L (indices s) = ∑ i ∈ s, score L i := by
  rw [cost,indices,← List.sum_toFinset _ (s.sort_nodup _),sort_toFinset]

theorem cost_mod {s : Finset ℕ} (hs : s ⊆ range L) :
    cost L (indices s) % base L = ∑ i ∈ s, 2^i := by
  rw [cost_sum]
  simp only [score,sum_add_distrib,← sum_mul]
  rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  apply Nat.mod_eq_of_lt
  have ht := sum_le_sum_of_subset (f := fun i : ℕ => 2^i) hs
  unfold base
  omega

theorem cost_eq {s t : Finset ℕ} (hs : s ⊆ range L) (ht : t ⊆ range L)
    (h : cost L (indices s) = cost L (indices t)) : s = t := by
  have he := congrArg (· % base L) h
  rw [cost_mod hs,cost_mod ht] at he
  simpa using congrArg (fun x : ℕ => x.bitIndices.toFinset) he

end XXZ.Step37.Reduce.Greedy

