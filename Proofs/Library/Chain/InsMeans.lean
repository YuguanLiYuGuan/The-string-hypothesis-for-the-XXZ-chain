import InsMean
import InsRepPair
import InsPlacePair

/-! The middle records of a product of two insertions remain balanced
when the first matrix preserves the number of down spins. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Gibbs
variable {n r e : ℕ}

theorem transfer_pair (b z Δ : ℝ) (p m q : ℕ) (X : Physical (r+1))
    (Z : Physical (e+1)) (hX : conserving X) (hn : n = p+(r+2)+m+(e+2)+q) :
    mean b z Δ (placed (n+1) p X * placed (n+1) (p+(r+2)+m) Z) =
      physicalTwo Δ (b,z) p m q X Z := by
  let u := p+(r+2)+m
  let μ := pairLaw (n+1) p (r+1) u (e+1)
  have h₀ : μ 0 = bal := by simp [μ,pairLaw]
  have hsep : p+(r+1) ≤ u := by unfold u; omega
  have hlen : u+(e+1) < n+1 := by unfold u; omega
  have h := represent_two Δ (b,z) p m q X Z hn (fun i : Fin n => μ i.succ) (fun _ => rfl)
  have hs := start_trace μ h₀ b z Δ h (placed (n+1) p X * placed (n+1) u Z)
  have he : evaluate μ (spinWeight b z Δ (placed (n+1) p X * placed (n+1) u Z)) =
      row b 0 z (rows Δ (b,z) p (blockRow Δ (b,z) X (afterBlock Δ (b,z) m q Z)))
        (base false) := by
    refine hs ?_ (spinWeight_integrable_pair b z Δ _ p (r+1) u (e+1))
    intro y B Y hY
    change (placed (n+1) p X * placed (n+1) u Z) y (lastBits n Y) = _
    rw [placed_mul X Z hsep hlen,ite_eq_left (fun i hi => last_eq y B i (hY i (by omega) hi))]
    exact congrArg₂ (· * ·) (entry_eq X p (by omega) y B) (entry_eq Z u hlen y B)
  rw [mean,trace_pair X Z hX hsep hlen,he,physicalTwo,two,
      left_rows Δ _ p (blockRow_ae Δ _ X (afterBlock_ae Δ _ m q Z)),
      normalize, ← hn,matrixPairZ_partition]
  rfl

end XXZ.AnnalsGibbs.Original.Insertion
end
