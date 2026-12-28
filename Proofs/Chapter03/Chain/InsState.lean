import InsCluster
import InsPlaceState
import StringsIX.ClusterIXPublished

/-! Identify the expectation and infinite-volume state with the definitions
used in the original proof of the Gibbs estimates. Uniqueness of the
limit only needs the central sequence. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 500000

open Gibbs Gibbs.Centered Gibbs.Centered.Cluster Filter
open scoped Topology

theorem mean_state {n : ℕ} (b z Δ : ℝ) (A : Physical n) :
    Insertion.mean b z Δ A = Gibbs.Centered.mean (freeExponent b z Δ n) A := by
  rw [Insertion.mean,Gibbs.Centered.mean,Gibbs.state,Gibbs.normalized,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,Gibbs.partition,div_eq_mul_inv,mul_comm]

theorem central_spin (b z Δ : ℝ) (X : (k : ℕ) → Physical (k+1)) (k p : ℕ) :
    central (freeExponent b z Δ) (translates false X) k (p+1) = spinOne b z Δ p p (X k) := by
  let L := p+1+(k+1)+(p+1)
  have hL : L = p+(k+2)+p+1 := by unfold L; omega
  have he : central (freeExponent b z Δ) (translates false X) k (p+1) =
      Insertion.mean b z Δ (placed L p (X k)) := by
    have hp : p+1+k < L := by unfold L; omega
    exact (congrArg (Gibbs.Centered.mean (freeExponent b z Δ L))
      (placed_translate L k p hp X).symm).trans (mean_state b z Δ _).symm
  exact he.trans (congrArg (fun n => Insertion.mean b z Δ (placed n p (X k))) hL)

/-- A common holomorphic extension for all the original central limits
with a uniform bound, obtained from the physical block operator. -/
theorem rank_one_bulk (b z Δ : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H) (K ε : ℝ),
      1 ≤ K ∧ 0 < ε ∧
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      ∀ (X : (k : ℕ) → Physical (k+1)) (k : ℕ),
        let a := fun w => physicalBulk Δ t P w (X k)
        (∀ w ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε,
          AnalyticAt ℂ a w ∧ ‖a w‖ ≤ K^(k+2) * ‖X k‖) ∧
        (∀ b' z' : ℝ, ((b':ℂ),(z':ℂ)) ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε →
          bulkMean (freeExponent b' z' Δ) (translates false X) k = a (b',z')) := by
  obtain ⟨t,P,u,ψ,K,γ,ε,hK,_,hε,hb,hc,hr⟩ := gibbs_insertion_expansion b z Δ
  refine ⟨t,P,K,ε,hK,hε,hb,?_⟩
  intro X k a
  constructor
  · intro w hw
    have h := (hc w hw).single (k+1) (X k)
    exact ⟨h.2.1,h.2.2.1⟩
  · intro b' z' hw
    have ht := ((hr b' z' hw).1 (k+1) (Nat.succ_pos _) (X k)).2.2.1
    have hdiag : Tendsto (fun p : ℕ => (p,p)) atTop atTop := by
      refine tendsto_atTop.2 fun v => ?_
      filter_upwards [eventually_ge_atTop (max v.1 v.2)] with p hp
      exact ⟨le_trans (le_max_left ..) hp,le_trans (le_max_right ..) hp⟩
    have hl : Tendsto (central (freeExponent b' z' Δ) (translates false X) k)
        atTop (𝓝 (a (b',z'))) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact (ht.comp hdiag).congr (fun p => (central_spin b' z' Δ X k p).symm)
    exact hl.limUnder_eq

#print axioms rank_one_bulk

end XXZ.AnnalsGibbs.Original.Insertion
end
