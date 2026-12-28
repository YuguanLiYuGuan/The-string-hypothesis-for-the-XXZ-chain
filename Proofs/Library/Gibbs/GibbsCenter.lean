import AnnalsGibbs.GibbsCovariance

/-! The inserted observables in Clustering have zero Gibbs mean.
This justifies using the trace of their product for the covariance. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

theorem replace_identity (r : Bool) (l d k : ℕ) :
    replaceBlock r l d k 1 = 1 := by
  have hh := replace_join r (1 : Physical l) (1 : Physical d) (1 : Physical k)
  rw [join_one, join_one, trace_one] at hh
  have hc : Fintype.card (Bits d) = 2^d := by simp [Bits]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), one_smul] at hh
  exact hh

theorem replace_trace (r : Bool) (l d k : ℕ) (X : Physical (l+d+k)) :
    (replaceBlock r l d k X).trace = X.trace := by
  have h := replace_dual r l d k X 1
  rwa [replace_identity, Matrix.mul_one, Matrix.mul_one] at h

theorem interval_trace (S : Product.State) (r : Bool) (d n : ℕ) (i : Site d n) :
    (interval S r d n i * (interval S r d n i)ᴴ).trace = (S n * (S n)ᴴ).trace := by
  have transport (a b : ℕ) (h : a = b) (X : Physical a) :
      ((h ▸ X : Physical b) * (h ▸ X : Physical b)ᴴ).trace = (S b * (S b)ᴴ).trace ↔
        (X * Xᴴ).trace = (S a * (S a)ᴴ).trace := by subst b; rfl
  unfold interval
  split_ifs with h
  · rw [transport _ _ h, replaced_eq, replace_trace]
  rfl

theorem centred_mean {H : Product.State} (hh : IsSelfAdjoint (H n)) (r : Bool) (d : ℕ)
    (i : Site d n) :
    (state (H n) * centred H r d n i).trace = 0 := by
  let S := root H n
  have hi := (Matrix.isUnit_iff_isUnit_det S).mp (root_unit hh)
  have hs : Sᴴ = S :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  let R := interval (root H) r d n i
  let Y := S * Sᴴ - R * Rᴴ
  rw [← root_eq _ hh]
  change (S * Sᴴ * (S⁻¹ * Y * S⁻¹)).trace = 0
  rw [trace_mul_cycle', ← Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc S⁻¹,
    Matrix.nonsing_inv_mul _ hi,
    Matrix.one_mul, ← Matrix.mul_assoc, hs,
    Matrix.mul_nonsing_inv _ hi, Matrix.one_mul]
  unfold Y R
  rw [trace_sub, interval_trace, sub_self]

#print axioms replace_identity
#print axioms replace_trace
#print axioms interval_trace
#print axioms centred_mean
end XXZ.AnnalsGibbs.Gibbs
end
