import AFOBondAt
import AFOBondFree
import AFOBondActual

/-! Section 3.9. A local operator from the response array can be placed
in the middle of an arbitrarily large free interval. For the derivative
of order k, both margins need only have length at least k. Equality with
the normalized periodic trace holds for each admissible finite length. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

open Gibbs XXZ.StringsIX.TraceLimit
open XXZ.StringsIX.Resonance.Opp (transport)
open XXZ.AnnalsGibbs.TBA.Bridge.Division (observable inserted_actual)
variable {W : Q.Weights} {Δ : ℝ} {j m : ℕ}

theorem embed_transport {a b : ℕ} (e : a = b) (h : b ≤ N) (X : Product.Physical a) :
    embed h (transport e X) = embed (show a ≤ N by omega) X := by
  subst b
  rfl

theorem middle_observable (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : (j : ℕ) → Product.Physical (j+1)) (hd : k ≤ d)
    (hm : j+2*k+2 < 1+j+m) :
    iteratedDeriv k (fun t : ℝ => Centered.mean (freeExponent t z Δ (d+(j+1)+d))
      (middle X j (d+(j+1)+d))) 0 =
    iteratedDeriv k (observable z Δ
      (Product.join false (transport (Nat.add_comm j 1) (X j)) (1 : Product.Physical m))) 0 := by
  simp only [middle_mean]
  rw [inserted_actual hW hw hΔ (by omega)]
  have h := (periodic_left hW hw hΔ z (transport (Nat.add_comm j 1) (X j)) hm).trans
    (enlarged_margins hW hw hΔ z _ hd (show d+(1+j)+k ≤ d+(j+1)+d by omega))
  rw [embed_add,embed_transport,translated_insertAt] at h
  exact (core_free_derivative z Δ (insertAt false d d (X j)) (by omega) k).trans h.symm

#print axioms middle_observable
end XXZ.StringsIX.FiniteDifference.Bonds
end
