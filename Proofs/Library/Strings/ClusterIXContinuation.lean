import StringsIX.ClusterIXBound
import StringsIX.ClusterIXMean

/-! Analytic continuation on one common neighbourhood for all lengths.
At real points with the free-end expansion the analytic function
is the actual infinite-volume Gibbs expectation. The pointwise
Perron data away from the centre need not vary continuously. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F : Transfer E} {W : ℂ → Flow E G} {z : ℂ}

def continuation (h : Perron F) (W : ℂ → Flow E G) (X : Physical d) (t : ℂ) :=
  h.localValue (W t).transfer ((W t).operator X)

structure Regular (h : Perron F) (W : ℂ → Flow E G) (C : ℝ) (t : ℂ) : Prop where
  inverse : IsUnit (1-(W t).transfer+F.P)
  analytic : ∀ d (X : Physical d), AnalyticAt ℂ (continuation h W X) t
  bound : ∀ d (X : Physical d), Preserves X →
    ‖continuation h W X t‖ ≤ C^(d+1)*‖X‖

variable [CompleteSpace E]

theorem regular_near [CompleteSpace G] (h : Perron F) (hs : AnalyticSites W z) (ht : (W z).transfer = F.T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 z, Regular h W C t := by
  let T (t : ℂ) := (W t).transfer
  have hi : IsUnit (1-T z+F.P) := by unfold T;rw [ht];exact projection_unit h.gap
  have hn : h.scalar (T z) ≠ 0 := by
    unfold T
    rw [ht]
    exact (projection_formula h.gap h.projection (projection_unit h.gap)).1
  have hc : ContinuousAt (fun t => 1-T t+F.P) z :=
    (continuousAt_const.sub hs.transfer.continuousAt).add continuousAt_const
  have hu : ∀ᶠ t in 𝓝 z, IsUnit (1-T t+F.P) := hc.eventually (Units.isOpen.eventually_mem hi)
  have hv : ∀ᶠ t in 𝓝 z, h.scalar (T t) ≠ 0 :=
    (h.scalar_regular hs.transfer hi).continuousAt.eventually_ne hn
  let M := h.cost (T z) + 1
  let D := (W z).cost + 1
  have hm : 1 ≤ M := le_add_of_nonneg_left (h.cost_nonneg _)
  have hd : 1 ≤ D := le_add_of_nonneg_left (W z).cost_nonneg
  have hm' : ∀ᶠ t in 𝓝 z, h.cost (T t) < M :=
    (h.cost_continuous hs.transfer hi hn).eventually (gt_mem_nhds (by unfold M;linarith))
  have hd' : ∀ᶠ t in 𝓝 z, (W t).cost < D :=
    hs.cost.eventually (gt_mem_nhds (by unfold D;linarith))
  refine ⟨M * (4*D),one_le_mul_of_one_le_of_one_le hm
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd),?_⟩
  filter_upwards [hs.near,hu,hv,hm',hd'] with t hat hi' hn' hm'' hd''
  exact ⟨hi',fun _ X => h.regular hat.transfer (hat.operator X) hi' hn',
    fun _ _ hX => h.operator_bound hd''.le hm''.le hm hX⟩

theorem Regular.agrees {h : Perron F} {J : Transfer E} {t : ℂ} {L : Start (W t)}
    (hc : Regular h W C t) (A : FreeEntries H J L) (g : Perron J)
    (hH : ∀ n, IsSelfAdjoint (H n)) (r : Bool)
    {X : (k : ℕ) → Physical (k+1)} (hX : ∀ k, Preserves (X k)) (k : ℕ) :
    continuation h W (X k) t = bulkMean H (translates r X) k := by
  have hi := hc.inverse
  rw [A.transfer] at hi
  rw [A.bulk g hH r hX,continuation,A.transfer]
  exact h.agrees g hi _

/-- The radius and the base of the exponential are independent of
the length, of the observable and of which end is used to count sites.
The last assertion only concerns points with self-adjoint exponents. -/
theorem analytic_bulk [CompleteSpace G] (h : Perron F) (hs : AnalyticSites W z)
    (ht : (W z).transfer = F.T) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧
      (∀ d (X : Physical d), AnalyticOnNhd ℂ (continuation h W X) (Metric.ball z ρ)) ∧
      (∀ t ∈ Metric.ball z ρ, ∀ d (X : Physical d), Preserves X →
        ‖continuation h W X t‖ ≤ C^(d+1) * ‖X‖) ∧
      (∀ t ∈ Metric.ball z ρ, ∀ (H : Product.State) (J : Transfer E) (L : Start (W t)),
        FreeEntries H J L → Perron J → (∀ n, IsSelfAdjoint (H n)) →
        ∀ r (X : (k : ℕ) → Physical (k+1)), (∀ k, Preserves (X k)) →
          ∀ k, continuation h W (X k) t = bulkMean H (translates r X) k) := by
  obtain ⟨C,hc,he⟩ := regular_near h hs ht
  obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨C,ρ,hc,hρ,fun d X _ hu => (hr hu).analytic d X,
    fun _ hu => (hr hu).bound,fun _ hu _ _ _ A g hH r _ hX k =>
      (hr hu).agrees A g hH r hX k⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.regular_near
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Regular.agrees
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.analytic_bulk
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
