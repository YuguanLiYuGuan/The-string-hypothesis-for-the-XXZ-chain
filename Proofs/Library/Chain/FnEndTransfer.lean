import FnEndRep
import FnAtomPadPath

/-! Free end transfer formula. The n+1 actual sites have n interactions,
even if either of the two insertions reaches a chain end. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {n d e : ℕ}

def raw (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical d) (Z : Physical e) : ℂ :=
  frontMap Δ w p (inserted Δ w (data (decide (p=0)) false d) X
    ((pairStep Δ w ^ m) (inserted Δ w (data false (decide (q=0)) e) Z (tailVec Δ w q))))

theorem evaluated (b z Δ : ℝ) (p m q : ℕ) (X : Physical (d+1)) (Z : Physical (e+1))
    (hn : n = p+(d+1)+m+(e+1)+q) :
    evaluate (law (n+1) p (d+1) (p+(d+2)+m) (e+1))
      (spinWeight b z Δ (place (n+1) p X * place (n+1) (p+(d+2)+m) Z)) =
        raw Δ (b,z) p m q X Z := by
  let u := p+(d+2)+m
  let μ := law (n+2) p (d+1) u (e+1)
  let F := spinWeight b z Δ (place (n+1) p X * place (n+1) u Z)
  have hμ : μ (Fin.last (n+1)) = bal := by
    simp only [μ,law,pairLaw,Fin.val_last,Fin.val_succ,u]
    exact ite_eq_left (by omega)
  have ht := both Δ (b,z) p m q X Z (n:=n+2) (by omega) μ (fun _ => rfl)
  have hh : Answer μ (pad F) (raw Δ (b,z) p m q X Z) := by
    rw [raw,frontMap_eq _ _ _ (applyRow_ae _ _ _ _ (rows_ae _ _ _
      (applyRow_ae _ _ _ _ (tail_ae _ _ _))))]
    rw [← one_mul (front _ _ _ _ _)]
    apply ht
    intro y B
    exact ⟨_,stream_walk y B,spin_pad b z Δ p u X Z (by unfold u; omega)
      (by unfold u; omega) y B⟩
  exact answer_pad hμ hh (spinWeight_integrable_pair b z Δ _ p (d+1) u (e+1))

theorem free_end_pair (b z Δ : ℝ) (p m q : ℕ) (X : Physical d) (Z : Physical e)
    (hd : 0 < d) (he : 0 < e) (hc : conserving X)
    (hn : n = p+d+m+e+q) :
    mean b z Δ (place (n+1) p X * place (n+1) (p+(d+1)+m) Z) =
      raw Δ (b,z) p m q X Z / den Δ (b,z) n := by
  cases d with
  | zero => omega
  | succ d =>
    cases e with
    | zero => omega
    | succ e =>
      rw [mean,trace_pair X Z hc (by omega) (by omega), evaluated b z Δ p m q X Z hn,
        normalize,matrixPairZ_partition]
      rfl

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
