import LocalCluster
import FixedRange

/-! thermal/03_gibbs.tex:158–162. Specialize the finite-range variance
bound to the actual chain and optimize the trace norm inequality. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Filter Gibbs Gibbs.Bond Gibbs.Centered Product
open Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
variable {n d : ℕ}

/-- No assumption of decay remains here. R is fixed before taking L large. -/
theorem gibbs_fixed_range (b z Δ : ℝ) (r : Bool) (hd : 0 < d) (R : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      let H := freeExponent b z Δ
      let A := spatialAverage (short b z Δ r d R n)
      weighted (root H n) (A - mean (H n) A • 1) ≤ M / n :=
  fixed_range_variance (gibbs_interval_decay b z Δ) r hd R

/-- The last inequality before (3.4), for any self-adjoint D.
The density need not commute with D. -/
theorem traceNorm_sandwich {H : Product.State} (hh : IsSelfAdjoint (H n))
    {D : Physical n} (hd : IsSelfAdjoint D) :
    traceNorm (root H n * D * root H n) ^ 2 ≤ (state (H n) * (Dᴴ * D)).trace.re := by
  let S := root H n
  have hs : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hx : IsSelfAdjoint (S * D * S) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hs.star_eq, hd.star_eq, Matrix.mul_assoc]
  rw [← root_eq H hh, ← weighted_trace]
  rcases (traceNorm_nonneg (S * D * S)).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 2 ≠ 0)]
    exact weighted_nonneg _ _
  have hs1 : square S = 1 := by rw [square_trace, root_eq H hh, state_trace hh]
  have ht := traceNorm_product hx (Matrix.mul_assoc S D S) h
  rw [hs1, mul_one] at ht
  change traceNorm (S * D * S)^2 ≤ square (D*S)
  nlinarith only [ht]

/-- The centred spatial average, with the same sign convention as
Gibbs.variance. This also covers zero variance. -/
theorem gibbs_refresh_sq (b z Δ : ℝ) (r : Bool) (d n : ℕ) :
    let H := freeExponent b z Δ
    traceNorm (difference (root H) r d n) ^ 2 ≤ variance H r d n := by
  intro H
  rcases (traceNorm_nonneg (difference (root H) r d n)).eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 2 ≠ 0)]
    exact weighted_nonneg _ _
  have ht := variance_bound (H := H) (free_self b z Δ n) r d h
  nlinarith only [ht]

#print axioms gibbs_fixed_range
#print axioms traceNorm_sandwich
#print axioms gibbs_refresh_sq
end XXZ.AnnalsGibbs.Original
end
