import StringsIX.ProbIXDiagonal
import StringsIX.LapResult

/-! Local convergence in measure gives a common subsequence for every
translated potential and its weak directional derivatives. The sets of
translations and directions can be countably infinite. -/
noncomputable section
namespace XXZ.StringsIX.ProbIX
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 250000


open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open Metric
variable {J : Type} {A : J → ℕ → ℂ → ℝ} {V : J → ℂ → ℝ}

def deviation (A : J → ℕ → ℂ → ℝ) (V : J → ℂ → ℝ) (q : J × ℕ × ℕ) (n : ℕ) :=
  {x | 1 / ((q.2.2:ℝ) + 1) ≤ dist (A q.1 n x) (V q.1 x)} ∩ closedBall (0:ℂ) q.2.1

theorem small_deviation (h : ∀ j, OnDisks (A j) (V j)) :
    Small atTop volume (deviation A V) := by
  rintro ⟨j,r,k⟩
  have hh := (tendstoInMeasure_iff_dist.mp (h j r)) (1 / ((k:ℝ) + 1)) (by positivity)
  simpa only [deviation,window,Measure.restrict_apply' measurableSet_closedBall] using hh

variable [Countable J]

theorem points (h : ∀ j, OnDisks (A j) (V j)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ x ∂volume, ∀ j, Tendsto (fun n => A j (s n) x) atTop (𝓝 (V j x)) := by
  have ht : ∃ᶠ _ : ℕ in atTop, True := Frequently.of_forall fun _ => trivial
  obtain ⟨s,hs,_,hp⟩ := diagonal tendsto_id ht (small_deviation h)
  refine ⟨s,hs,?_⟩
  filter_upwards [hp] with x hx j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨r,hr⟩ := exists_nat_gt (dist x 0)
  filter_upwards [hx (j,r,k)] with n hn
  exact lt_trans (lt_of_not_ge fun h' => hn ⟨h',mem_closedBall.mpr hr.le⟩) hk

variable {K : ℂ → Point → ℝ} {H : ℂ → ℂ → Point → ℝ}
    {μ : ℕ → Measure Point} {ρ : FiniteMeasure (OnePoint ℂ)}
    {u : J → ℕ → ℂ} {a : J → ℂ}

def Fields (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ)
    (μ : ℕ → Measure Point) (ρ : FiniteMeasure (OnePoint ℂ))
    (v : J → ℂ) (u : J → ℕ → ℂ) (a : J → ℂ) : Prop :=
  ∀ᵐ x ∂volume, ∀ j,
    Tendsto (fun n => ∫ z, K (x + u j n) z ∂μ n) atTop
      (𝓝 (limitPotential ρ K (x + a j))) ∧
    Tendsto (fun n => ∫ z, H (v j) (x + u j n) z ∂μ n) atTop
      (𝓝 (limitPotential ρ (H (v j)) (x + a j)))

theorem sobolev_points (hw : SobolevLimit K H μ ρ)
    (v : J → ℂ) (hu : ∀ j, Tendsto (u j) atTop (𝓝 (a j))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Fields K H (μ ∘ s) ρ v (fun j => u j ∘ s) a := by
  let A := fun j n x => ∫ z, K (x + u j n) z ∂μ n
  let B := fun j n x => ∫ z, H (v j) (x + u j n) z ∂μ n
  let V := fun j x => limitPotential ρ K (x + a j)
  let G := fun j x => limitPotential ρ (H (v j)) (x + a j)
  have ht (j : J) (r : ℕ) := (hw (v j) 1 le_rfl (by norm_num) r (u j) (a j) (hu j)).2.2
  have ha (j : J) : OnDisks (A j) (V j) :=
    fun r => tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (ht j r).1
  have hb (j : J) : OnDisks (B j) (G j) :=
    fun r => tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (ht j r).2
  obtain ⟨s,hs,hp⟩ := points ha
  obtain ⟨t,ht',hq⟩ := points (fun j => (hb j).comp hs.tendsto_atTop)
  refine ⟨s ∘ t,hs.comp ht',?_⟩
  filter_upwards [hp,hq] with x hx hy j
  exact ⟨(hx j).comp ht'.tendsto_atTop,hy j⟩

#print axioms XXZ.StringsIX.ProbIX.small_deviation
#print axioms XXZ.StringsIX.ProbIX.points
#print axioms XXZ.StringsIX.ProbIX.sobolev_points
end XXZ.StringsIX.ProbIX
end
