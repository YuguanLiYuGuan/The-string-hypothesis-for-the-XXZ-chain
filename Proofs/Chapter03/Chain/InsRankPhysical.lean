import InsRankJoint
import InsBlock

/-! The spin matrix multiplies the terminal configuration of the physical
path on the interval. One exterior site on each side is included in
the transfer representation. Here p, q and m count the additional sites. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion
open Filter Gibbs.Centered.Cluster Product
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {d e : ℕ}

def physicalOp (Δ : ℝ) (w : Params) (X : Physical d) :=
  inserted Δ w (physical d) X

def physicalOne (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical d) :=
  one Δ w p (d+1) q (physicalOp Δ w X)

def physicalTwo (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical d) (Y : Physical e) :=
  two Δ w p (d+1) m (e+1) q (physicalOp Δ w X) (physicalOp Δ w Y)

def physicalBulk (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H) (w : Params)
    (X : Physical d) := bulk Δ t P w (d+1) (physicalOp Δ w X)

/-- The two insertions can share a single exterior site (m = 0). -/
structure PhysicalBounds (Δ : ℝ) (t : Params → ℂ) (P : Params → H →L[ℂ] H)
    (u : Params → H) (ψ : Params → H →L[ℂ] ℂ) (w : Params) (K γ : ℝ) : Prop where
  nonzero : t w ≠ 0 ∧ ∀ n, den Δ w n ≠ 0
  vectors : ψ w (u w) = 1 ∧ pairStep Δ w (u w) = t w • u w ∧
    (∀ x, ψ w (pairStep Δ w x) = t w * ψ w x) ∧ (∀ x, P w x = ψ w x • u w)
  single : ∀ (d : ℕ) (X : Physical d),
    let a := fun v => physicalBulk Δ t P v X
    a w = (t w)⁻¹ ^ (d+1) * ψ w (physicalOp Δ w X (u w)) ∧
    AnalyticAt ℂ a w ∧ ‖a w‖ ≤ K^(d+1) * ‖X‖ ∧
    Tendsto (fun x : ℕ × ℕ => physicalOne Δ w x.1 x.2 X) atTop (𝓝 (a w)) ∧
    ∀ p q : ℕ, AnalyticAt ℂ (fun v => physicalOne Δ v p q X) w ∧
      ‖physicalOne Δ w p q X - a w‖ ≤
        K^(d+1) * ‖X‖ * Real.exp (-γ*((min p q + 1 : ℕ):ℝ))
  pair : ∀ (p d m e q : ℕ) (X : Physical d) (Y : Physical e),
    AnalyticAt ℂ (fun v => physicalTwo Δ v p m q X Y) w ∧
    ‖physicalTwo Δ w p m q X Y -
      physicalOne Δ w p (m+(e+1)+q) X * physicalOne Δ w (p+(d+1)+m) q Y‖ ≤
        K^(d+e+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*((m+1 : ℕ):ℝ))

/-- The constants and complex neighbourhood are independent of both
matrices and all lengths. The free-end left and right eigenvectors
are normalized by the same projection used in both estimates. -/
theorem physical_insertions (b Δ z : ℝ) :
    ∃ (t : Params → ℂ) (P : Params → H →L[ℂ] H)
      (u : Params → H) (ψ : Params → H →L[ℂ] ℂ) (K γ ε : ℝ),
      1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z) (leftEnd b z) rightEnd t P ∧
      AnalyticAt ℂ u (b,z) ∧ AnalyticAt ℂ ψ (b,z) ∧
      (∀ᶠ r : ℝ × ℝ in 𝓝 (b,z), t (r.1,r.2) = (lambda r.1 Δ r.2 : ℂ) ∧
        ∃ a : ℝ, 0 < a ∧ amplitude (transfer Δ t P (r.1,r.2)) = (a : ℂ)) ∧
      ∀ w ∈ Metric.ball ((b:ℂ),(z:ℂ)) ε, PhysicalBounds Δ t P u ψ w K γ := by
  obtain ⟨t,P,K,γ,h,hK,hg,hr,hl⟩ := transfer_insertions b Δ z
  obtain ⟨u,ψ,hu,hψ,hv⟩ := h.vectors
  suffices hs : ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), PhysicalBounds Δ t P u ψ w K γ by
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨t,P,u,ψ,K,γ,ε,hK,hg,hε,h,hu,hψ,hr,fun _ hw => he hw⟩
  filter_upwards [hl,hv,h.near,branch_gap h] with w hw hv' hn he
  refine ⟨⟨hn.1,hw.nonzero⟩,hv',?_,?_⟩
  · intro d X a
    exact ⟨bulk_value he.1 (d+1) _ hv'.2.2.2,
      hw.analytic (d+1) (fun v => physicalOp Δ v X) (analytic_operator (physical d) X Δ w),
      hw.limit d (physical d) X,hw.bulk_limit hg (physical d) X,fun p q =>
        ⟨hw.analytic_one p q (physical d) X,hw.boundary p d q (physical d) X⟩⟩
  · intro p d m e q X Y
    exact ⟨hw.analytic_two p m q (physical d) (physical e) X Y,
      hw.correlation p d m e q (physical d) (physical e) X Y⟩

#print axioms physical_insertions
end XXZ.AnnalsGibbs.Original.Insertion
end
