import InsMeans

/-! Section 3.1, local observables. From actual spin matrices to the
rank-one expansion in a common two-parameter neighbourhood. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Filter
open scoped Topology

def spinOne (b z Δ : ℝ) (p q : ℕ) {d : ℕ} (X : Physical d) :=
  mean b z Δ (placed (p+(d+1)+q+1) p X)

def spinTwo (b z Δ : ℝ) (p m q : ℕ) {d e : ℕ} (X : Physical d) (Y : Physical e) :=
  let L := p+(d+1)+m+(e+1)+q+1
  mean b z Δ (placed L p X * placed L (p+(d+1)+m) Y)

theorem spin_one (b z Δ : ℝ) (p q : ℕ) {d : ℕ} (hd : 0 < d) (X : Physical d) :
    spinOne b z Δ p q X = physicalOne Δ (b,z) p q X := by
  cases d with
  | zero => omega
  | succ r => exact transfer_one b z Δ p q X rfl

theorem spin_two (b z Δ : ℝ) (p m q : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (X : Physical d) (Y : Physical e) (hc : conserving X) :
    spinTwo b z Δ p m q X Y = physicalTwo Δ (b,z) p m q X Y := by
  cases d with
  | zero => omega
  | succ r =>
    cases e with
    | zero => omega
    | succ j => exact transfer_pair b z Δ p m q X Y hc rfl

/-- The site count is p+d+q+2. The distance to the nearer boundary
is min(p,q)+1. In the second estimate there are m+1 sites between
the insertions. Exterior and gap lengths can be varied independently. -/
theorem gibbs_insertion_expansion (b z Δ : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H)
      (u : Params → H) (ψ : Params → H →L[ℂ] ℂ) (K γ ε : ℝ),
      1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      (∀ w ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε, PhysicalBounds Δ t P u ψ w K γ) ∧
      ∀ b' z' : ℝ, ((b':ℂ),(z':ℂ)) ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε →
        (∀ d, 0 < d → ∀ X : Physical d,
          let a := fun w => physicalBulk Δ t P w X
          AnalyticAt ℂ a (b',z') ∧ ‖a (b',z')‖ ≤ K^(d+1) * ‖X‖ ∧
          Tendsto (fun r : ℕ × ℕ => spinOne b' z' Δ r.1 r.2 X) atTop (𝓝 (a (b',z'))) ∧
          ∀ p q, ‖spinOne b' z' Δ p q X - a (b',z')‖ ≤
            K^(d+1) * ‖X‖ * Real.exp (-γ*((min p q+1:ℕ):ℝ))) ∧
        (∀ p d m e q, 0 < d → 0 < e → ∀ (X : Physical d) (Y : Physical e), conserving X →
          ‖spinTwo b' z' Δ p m q X Y -
            spinOne b' z' Δ p (m+(e+1)+q) X * spinOne b' z' Δ (p+(d+1)+m) q Y‖ ≤
          K^(d+e+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*((m+1:ℕ):ℝ))) := by
  obtain ⟨t,P,u,ψ,K,γ,ε,hK,hγ,hε,hb,_,_,_,hs⟩ := physical_insertions b Δ z
  refine ⟨t,P,u,ψ,K,γ,ε,hK,hγ,hε,hb,hs,?_⟩
  intro b' z' h
  have hh := hs _ h
  constructor
  · intro d hd X a
    obtain ⟨_,ha,hn,hlim,hbd⟩ := hh.single d X
    refine ⟨ha,hn,?_,fun p q => ?_⟩
    · simp_rw [spin_one b' z' Δ _ _ hd]
      exact hlim
    · rw [spin_one b' z' Δ _ _ hd]
      exact (hbd p q).2
  · intro p d m e q hd he X Y hc
    rw [spin_two b' z' Δ _ _ _ hd he X Y hc,spin_one b' z' Δ _ _ hd X,
      spin_one b' z' Δ _ _ he Y]
    exact (hh.pair p d m e q X Y).2

#print axioms gibbs_insertion_expansion

end XXZ.AnnalsGibbs.Original.Insertion
end
