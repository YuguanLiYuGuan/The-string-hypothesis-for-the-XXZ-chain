import StringsIX.SourceIXPairs

/-! The two traces split into the symmetric trace and the trace on the quotient. Compare PVIIISplit.split. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Step61.Site.Fusion.Spin hiding localAction
variable {ι : Type} [DecidableEq ι] (e v : ℂ) (u : ι → ℂ) (l : List ι)
  (x : ι → Bool)

def row (m : ℕ) (z : ℂ) (w : Fin c.s → SpinAmplitudes ι) (i : Fin c.s) :=
  ∑ k ∈ range (m+1), z^k * part c e v u l x m k w i

def pair (m : ℕ) (z : ℂ) (w : Fin c.s → SpinAmplitudes ι) (i : Fin c.s) (b : Bool) :=
  ∑ k ∈ range (m+1), z^(k+b.toNat) * term c e v u l x m k b w i

theorem split (hl : l.Nodup) (m : ℕ) (z : ℂ) (w : Fin c.s → SpinAmplitudes ι)
    (i : Fin c.s) :
    pair c e v u l x (m+1) z w i false + pair c e v u l x (m+1) z w i true =
    bulk (c.eta 0) u l (m+1) * row c e v u l x (m+2) z w i +
    z * detWeight c e (v+m*c.eta 0) * bulk (c.eta 0) u l (m+2) * row c e v u l x m z w i := by
  let A k := z^k * term c e v u l x (m+1) k false w i
  let B k := z^(k+1) * term c e v u l x (m+1) k true w i
  let H k := bulk (c.eta 0) u l (m+1) * (z^k * part c e v u l x (m+2) k w i)
  let D k := z * detWeight c e (v+m*c.eta 0) * bulk (c.eta 0) u l (m+2) *
    (z^k * part c e v u l x m k w i)
  have h0 : A 0 = H 0 := by simp [A,H,start_pair]
  have ht : B (m+1) = H (m+2) := by
    simp only [B,H,last_pair,Pi.smul_apply,smul_eq_mul]
    ring
  have hv (k : ℕ) (hk : k ≤ m) : A (k+1) + B k = H (k+1) + D k := by
    have h := congrFun (middle_pair c e v u l x hl m k hk w) i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at h
    unfold A B H D
    rw [pow_succ]
    linear_combination z^k*z*h
  have hs := sum_congr (s₁:=range (m+1)) rfl (fun k hk => hv k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib] at hs
  unfold row pair
  rw [mul_sum,mul_sum]
  change (∑ k ∈ range (m+2), A k) + ∑ k ∈ range (m+2), B k =
    (∑ k ∈ range (m+3), H k) + ∑ k ∈ range (m+1), D k
  rw [sum_range_succ' A,sum_range_succ B,sum_range_succ H,sum_range_succ' H,h0,ht]
  linear_combination hs

#print axioms split
end XXZ.StringsIX.Highest.Join
end
