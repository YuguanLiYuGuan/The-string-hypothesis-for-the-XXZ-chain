import StringsIX.LastContour
import StringsIX.LastFactor
import StringsIX.ResonanceSums

/-! Nonresonant terminal pair of §6.1. There is no assumption on the
relative number of zeros of a fused transfer function and Q. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open XXZ.Step70.Angles XXZ.Step70.Angles.Contour Set Rouche
open XXZ.AnnalsGibbs.Inversion
variable {K : Set ℂ} {u s : ℕ} {z ω : ℂ} {P : ℂ → ℂ} {H : ℕ → ℝ} {ε : ℝ}
  (D : Segment K 0 s)
set_option maxHeartbeats 1000000

theorem first_order (hs : 1 < s)
    (hp : ∀ z ∈ frontier K, D.Q s z = ω * D.Q 0 z)
    (hb : ∀ z ∈ frontier K, D.T 0 s z ≠ 0)
    (hadj : ∀ z ∈ K, D.Q 0 z = 0 → D.Q 1 z ≠ 0) :
    count (D.Q 0) K ≤ count (D.T 0 s) K := by
  let G := fun z => ω * D.h 0 z + D.T 1 s z
  have hg : AnalyticOnNhd ℂ G K := fun z hz =>
    (analyticAt_const.mul (D.site 0 le_rfl (by omega) z hz)).add
      (D.analytic 1 s (by omega) hs (by omega) z hz)
  refine at_frontier D.compact (D.analytic 0 s le_rfl (by omega) (by omega))
    hg (D.vertex 0 le_rfl (by omega)) (D.vertex 1 (by omega) (by omega))
    hb hadj (D.vertex_ne _ le_rfl (by omega)) ?_
  intro z hz
  have hspl := Resonance.split_first (q:=fun i => D.Q i z) (fun i => D.h i z) hs.le
    (D.vertex_ne 0 le_rfl (by omega) _ hz)
    (D.vertex_ne 1 (by omega) (by omega) _ hz) (hp z hz)
  simp only [Pi.mul_apply,G,D.formula 0 s le_rfl (by omega) (by omega) z hz,
    D.formula 1 s (by omega) hs (by omega) z hz]
  unfold F at hspl
  linear_combination hspl

theorem ordinary (left : Endpoints H 0 u) (right : Endpoints H u s)
    (h : D.Dominates H ε) (he : 0 ≤ ε) (hε : ((s:ℝ)+1)*ε < 1)
    (ha : AnalyticOnNhd ℂ P K)
    (hp : ∀ z ∈ frontier K, D.Q s z = ω * D.Q 0 z)
    (hP : ∀ z ∈ frontier K, P z * D.T u s z = ω * D.T 0 u z)
    (hn : ∀ z ∈ frontier K, 1+P z ≠ 0)
    (hadj : ∀ z ∈ K, D.Q 0 z = 0 → D.Q 1 z ≠ 0) :
    D.q 1 = D.q u ∧ D.q (u+1) = D.q s ∧
    (∀ i, 0 < i → i ≤ u → D.q u ≤ D.q i) ∧
    (∀ i, u < i → i ≤ s → D.q s ≤ D.q i) ∧
    (D.q u:ℤ) ≤ count (fun z => 1+P z) K := by
  apply terminal D left right h he hε ha hp hP hn
  have hu := left.ordered
  have hv := right.ordered
  apply first_order D (by omega) hp _ hadj
  intro z hz hf
  have hh := comparison D left right h he hε hz (hp z hz) (hP z hz) (hn z hz)
  simp only [Segment.ratio,hf,zero_div,zero_sub,norm_neg,lt_self_iff_false] at hh

#print axioms first_order
#print axioms ordinary
end XXZ.StringsIX.LastPair
end
