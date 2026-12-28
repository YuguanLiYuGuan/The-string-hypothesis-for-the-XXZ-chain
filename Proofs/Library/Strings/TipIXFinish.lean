import StringsIX.TipIXLimit
import StringsIX.TipIXBound
import StringsIX.TipIXCharged
import StringsIX.BandIXResult

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Cluster.Transfer E} {U : Cluster.Flow E G} {V : ℂ → Cluster.Flow E G}
open Bethe
variable {L : ℂ → E →L[ℂ] ℂ} {R : ℂ → E}
variable {A : ℂ → E →L[ℂ] E} {t : ℂ}

def RealSite (z Δ : ℝ) (V : ℂ → Cluster.Flow E G) (L : ℂ → E →L[ℂ] ℂ)
    (R : ℂ → E) (t : ℝ) : Prop :=
  ∃ J : Cluster.Transfer E, Nonempty (Perron J) ∧
    Nonempty (Entries (freeExponent t z Δ) J (V t)) ∧ L t = J.left ∧ R t = J.right

theorem local_ends [CompleteSpace E] [Nontrivial E] [CompleteSpace G]
    (hs : AnalyticSites V b) (hL : AnalyticAt ℂ L b) (hR : AnalyticAt ℂ R b)
    (he : ∀ᶠ t in 𝓝 b, RealSite z Δ V L R t) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ Ends b z Δ ρ K := by
  obtain ⟨F,⟨h⟩,⟨e⟩,hl,hr⟩ := he.self_of_nhds
  let A (w : ℂ) := project h (V w).transfer
  have hh := chart_near h hs hL hR e.transfer hl hr
  have h₀ : Chart V L R A b := hh.self_of_nhds.2
  let C := max 1 (coeff L R A b + 1)
  let D := max 1 ((V b).cost + 1)
  have hC : 1 ≤ C := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hc : ∀ᶠ t in 𝓝 (b:ℂ), coeff L R A t < C :=
    h₀.continuous.eventually (gt_mem_nhds ((lt_add_one _).trans_le (le_max_right _ _)))
  have hd : ∀ᶠ t in 𝓝 (b:ℂ), (V t).cost < D :=
    hs.cost.eventually (gt_mem_nhds ((lt_add_one _).trans_le (le_max_right _ _)))
  obtain ⟨δ,hδ,he'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,hr',hv⟩ := Metric.eventually_nhds_iff.mp (hh.and (hc.and hd))
  let K := C*(4*D)^4
  have hk : 0 ≤ K := by unfold K;positivity
  refine ⟨min δ r,K,lt_min hδ hr',hk,?_⟩
  intro k P Q hp hq
  apply disk_end hk hp hq
  intro hpos hx hy
  refine ⟨both V L R A (P k) (Q k),?_,?_,?_⟩
  · intro t ht
    have hh' := hv (lt_min_iff.mp (mem_ball.mp ht)).2
    exact (hh'.1.2.analytic (P k) (Q k)).differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_,hC',hD'⟩ := hv (lt_min_iff.mp (mem_ball.mp ht)).2
    exact estimate hpos hC hD hD'.le hC'.le hp hq hx hy
  · intro t ht
    obtain ⟨hδ',hr''⟩ := lt_min_iff.mp (mem_ball.mp ht)
    obtain ⟨J,⟨g⟩,⟨B⟩,hl',hr₁⟩ := @he' t (by simpa only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] using hδ')
    have hu := (hv hr'').1.1
    have ha : A t = J.P := by unfold A;rw [B.transfer];rw [B.transfer] at hu;exact project_eq h g hu
    rw [both,hl',hr₁,ha]
    exact twoEnds_limit g B hp hq hx hy

#print axioms local_ends
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
