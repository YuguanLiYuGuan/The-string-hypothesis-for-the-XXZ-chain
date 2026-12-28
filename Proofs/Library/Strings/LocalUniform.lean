import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-! Upgrade convergence at every point by the Schwarz lemma.
The bound on a neighbourhood applies to all members of the sequence.
Only convergence at the centre of a disc is used to pick a common index. -/
noncomputable section
namespace XXZ.StringsIX
open Filter Metric Set
open scoped Topology
set_option maxHeartbeats 410000

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}

theorem locally_of_pointwise (ho : IsOpen U)
    (ha : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ v ∈ U, ∃ B : ℝ, ∀ᶠ z in 𝓝 v, ∀ n, ‖F n z‖ ≤ B)
    (hl : ∀ z ∈ U, Tendsto (fun n => F n z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U ∧ DifferentiableOn ℂ f U := by
  suffices hh : TendstoLocallyUniformlyOn F f l U from
    ⟨hh,hh.differentiableOn (Eventually.of_forall ha) ho⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  obtain ⟨B,hB⟩ := hb x hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hB)
  have hu : ball x r ⊆ U := fun y hy => (h hy).1
  have hi (n : ι) (y : ℂ) (hy : y ∈ ball x r) :
      dist (F n y) (F n x) ≤ (B+B)/r * dist y x := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((ha n).mono hu) ?_ hy
    intro z hz
    rw [Metric.mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add ((h hz).2 n) ((h (mem_ball_self hr)).2 n))
  have hs : ∀ᶠ y in 𝓝 x, (B+B)/r * dist y x < ε/3 :=
    (continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).eventually
      (gt_mem_nhds (by simp; positivity))
  refine ⟨ball x r ∩ {y | (B+B)/r * dist y x < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) hs),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl x hx) (ε/3) (by positivity)] with n hn
  rintro y ⟨hy,hz⟩
  change (B+B)/r * dist y x < ε/3 at hz
  have h₁ := le_of_tendsto ((hl y (hu hy)).dist (hl x hx)) (Eventually.of_forall fun m => hi m y hy)
  have h₂ := hi n y hy
  have h₃ := dist_triangle (f y) (f x) (F n y)
  have h₄ := dist_triangle (f x) (F n x) (F n y)
  rw [dist_comm (f x) (F n x),dist_comm (F n x) (F n y)] at h₄
  linarith only [h₁,h₂,h₃,h₄,hz,hn]

#print axioms locally_of_pointwise
end XXZ.StringsIX
end
