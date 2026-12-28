import StringsIX.SelectAnalytic
import StringsIX.SelectCompact

/-! Apply simultaneous diagonalization to the actual sector transfer
matrices. A common interval works for all spectral evaluations. The
basis and Q charts exist before removing a boundary perturbation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Metric
variable {L M : ℕ} {t : ℝ}

theorem branches (hr : Rellich (Sector L M)) (hn : sinh (I*t) ≠ 0)
    (per : Bool) (b d : ℝ) : ∃ B f, Branches per L M t b d B f := by
  have ht : Continuous (fun r : ℝ => sinh (I*r)) := by fun_prop
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ht.continuousAt.eventually_ne hn)
  let S := ball t ε
  have hm : t ∈ S := mem_ball_self hε
  choose B τ hB using fun r => pointwise per L M r b d
  obtain ⟨C,hC,h⟩ := simultaneous hr isOpen_ball (convex_ball t ε).isPreconnected ⟨t,hm⟩ B
  let T (u : ℂ) (r : ℝ) := transfer per L M r b d u
  have hA (u : ℂ) : Entries S (T u) := by
    intro r h i j
    exact transfer_analytic per (a:=id) (p:=fun _ => b) analyticAt_id analyticAt_const (he h) d u i j
  choose f hf using fun u => h (T u) (fun r i => τ r i u) (hA u) (fun r _ => hB r u)
  refine ⟨C,fun r i u => f u r i,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hm] with r hy i
  exact ⟨fun u => (hf u).1 r hy i,fun u => (hf u).2 r hy i,hC r hy i⟩

theorem select_angle (hr : Rellich (Sector L M)) (hn : sinh (I*t) ≠ 0)
    (per : Bool) (b d : ℝ) : ∃ V f q, AtAngle per L M t b d V f q := by
  obtain ⟨B,τ,h⟩ := branches hr hn per b d
  exact ⟨_,_,h.select hn⟩

theorem select_limit (hr : Rellich (Sector L M)) (hn : sinh (I*t) ≠ 0)
    (per : Bool) {b : ℝ} (d : ℝ) {P : ℝ → Prop} {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 b)) (hP : ∀ n, P (p n)) :
    ∃ V q, BoundaryLimit per L M t b d P V q ∧ Fixed per L M t b d V (valueAt per t b d V) q := by
  obtain ⟨V,q,h⟩ := compact_selection hp hP (fun n => select_angle hr hn per (p n) d)
  exact ⟨V,q,h,h.fixed hn⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.branches
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.select_angle
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.select_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
