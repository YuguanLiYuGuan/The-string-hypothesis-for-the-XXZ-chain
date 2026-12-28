import ProofAlign
import Bridge.Rellich

/-! At a fixed real angle, a limiting frame from punctured angles
can be attained by analytic branches, even at persistent degeneracy. -/
noncomputable section
namespace XXZ.Annals55.RegularLimit
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Complex Filter Metric Matrix WithLp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
variable {L M : ℕ} {t b d : ℝ} {per : Bool}
  {B : ℝ → Frame L M} {f : ℝ → Values L M}
  {x : ℕ → ℝ} {F : ℕ → Frame L M} {V : Frame L M} {w : ℕ → Values L M}

theorem branch_limit (h : Branches per L M t b d B f)
    (hx : Tendsto x atTop (𝓝[≠] t))
    (hv : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (V j)))
    (he : ∀ n j u, transfer per L M (x n) b d u *ᵥ (F n j).ofLp =
      w n j u • (F n j).ofLp) :
    ∃ g, Branches per L M t b d (rotate B V t) g := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h
  let S := ball t ε
  have ht : t ∈ S := mem_ball_self hε
  have hx' : Tendsto x atTop (𝓝 t) := hx.mono_right nhdsWithin_le_nhds
  have hs : ∀ᶠ n in atTop, x n ∈ S := hx' (isOpen_ball.mem_nhds ht)
  have hsupp (j i : Sector L M) (hi : ⟪B t i,V j⟫_ℂ ≠ 0) (u : ℂ) :
      ∀ᶠ n in atTop, f (x n) i u = w n j u := by
    have hc : ContinuousAt (fun r => B r i) t := by
      have hc' : ContinuousAt (fun r => (B r i).ofLp) t :=
        continuousAt_pi' fun k => ((hb ht i).2.2 k).continuousAt
      exact (PiLp.continuous_toLp 2 _).continuousAt.comp hc'
    have hne := ((hc.tendsto.comp hx').inner (𝕜:=ℂ) (hv j)).eventually_ne hi
    filter_upwards [hs,hne] with n hn hnn
    exact line_support (B := B (x n)) (f:=fun i => f (x n) i u)
      (fun k => (hb hn k).1 u) (he n j u) i hnn
  choose a ha using fun j => line_witness (B t) (V.orthonormal.ne_zero j)
  have same (j i : Sector L M) (hi : ⟪B t i,V j⟫_ℂ ≠ 0) (u : ℂ) :
      Set.EqOn (fun r => f r i u) (fun r => f r (a j) u) S := by
    have hf (k) : AnalyticOnNhd ℝ (fun r => f r k u) S :=
      fun _ hr => (hb hr k).2.1 u
    apply (hf i).eqOn_of_preconnected_of_frequently_eq (hf (a j))
      (convex_ball t ε).isPreconnected ht
    by_contra hh
    obtain ⟨n,hn,hn',hne⟩ := ((hsupp j i hi u).and
      ((hsupp j (a j) (ha j) u).and (hx (not_frequently.mp hh)))).exists
    exact hne (hn.trans hn'.symm)
  refine ⟨fun r j => f r (a j), ?_⟩
  filter_upwards [isOpen_ball.mem_nhds ht] with r hr j
  exact ⟨fun u => rotate_eigen V r j (a:=fun k => f r k u)
    (fun i => (hb hr i).1 u) (fun i hi => same j i hi u hr),
    (hb hr (a j)).2.1,rotate_analytic V r (fun i => (hb hr i).2.2) j⟩

theorem select_limit_frame (hn : sinh (I*t) ≠ 0)
    (hx : Tendsto x atTop (𝓝[≠] t))
    (hv : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (V j)))
    (he : ∀ n j u, transfer per L M (x n) b d u *ᵥ (F n j).ofLp =
      w n j u • (F n j).ofLp) :
    ∃ τ q, AtAngle per L M t b d V τ q := by
  obtain ⟨B,f,h⟩ := branches (TBA.Bridge.Rel.rellich _) hn per b d
  obtain ⟨g,hg⟩ := branch_limit h hx hv he
  obtain ⟨q,hq⟩ := hg.select hn
  rw [rotate_here] at hq
  exact ⟨_,_,hq⟩

#print axioms branch_limit
#print axioms select_limit_frame
end XXZ.Annals55.RegularLimit
end
