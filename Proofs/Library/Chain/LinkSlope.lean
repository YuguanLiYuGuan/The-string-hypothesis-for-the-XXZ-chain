import Kernel
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Coupling derivatives of the scalar link.
Apply the Schwarz lemma on the unit disk first to the link, then to
its holomorphic divided difference. Both estimates are from Mathlib
v4.36.0, fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0),
Analysis/Complex/Schwarz.lean and RemovableSingularity.lean. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric Set
open scoped Topology

private theorem dslope_difference {f : ℂ → ℂ} {b x y : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball b 1))
    (hm : ∀ a ∈ ball b 1, ‖f a‖ ≤ M) (hx : x ∈ ball b 1) (hy : y ∈ ball b 1) :
    ‖dslope f b x - dslope f b y‖ ≤ 4 * M * (‖x - b‖ + ‖y - b‖) := by
  have hb : b ∈ ball b 1 := mem_ball_self one_pos
  have hmap : MapsTo f (ball b 1) (closedBall (f b) (2*M)) := by
    intro a ha
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hm a ha) (hm b hb))
  let g := dslope f b
  have hg : DifferentiableOn ℂ g (ball b 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hf
  have hgm (a : ℂ) (ha : a ∈ ball b 1) : ‖g a‖ ≤ 2*M := by
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf hmap ha
  have hgmap : MapsTo g (ball b 1) (closedBall (g b) (4*M)) := by
    intro a ha
    rw [mem_closedBall,dist_eq_norm,show 4*M = 2*M + 2*M by ring]
    exact (norm_sub_le _ _).trans (add_le_add (hgm a ha) (hgm b hb))
  have hd (a : ℂ) (ha : a ∈ ball b 1) : dist (g a) (g b) ≤ 4*M * ‖a-b‖ := by
    simpa only [div_one,dist_eq_norm] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hgmap ha
  rw [← dist_eq_norm, mul_add]
  exact (dist_triangle_right (g x) (g y) (g b)).trans (add_le_add (hd x hx) (hd y hy))

theorem link_differentiable_coupling (Δ w : ℂ) (s t : Triple) :
    Differentiable ℂ (fun x => link x Δ w s t) := by
  by_cases h : legal s ∧ legal t
  · simp only [link,ite_eq_left h]
    fun_prop
  · simp only [link,ite_eq_right h]
    exact differentiable_const _

theorem link_bound_coupling {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (Δ w : ℂ) (s t : Triple) :
    ‖link x Δ w s t‖ ≤ cost R Δ w * ‖link R 0 0 s t‖ := by
  have hr : ‖(R:ℂ)‖ = R := by
    rw [Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans hx)]
  have hc : cost x Δ w ≤ cost R Δ w := by
    rw [cost,cost,norm_mul,norm_mul,hr]
    exact Real.exp_le_exp.mpr (by gcongr)
  by_cases hl : legal s ∧ legal t
  · have he : link R 0 0 s t = (R:ℂ)^t.2.1.events.length := by simp [link,hl]
    rw [he]
    refine (link_bound _ _ _ _ _).trans (mul_le_mul hc ?_ (norm_nonneg _) (Real.exp_pos _).le)
    rw [norm_pow,norm_pow,hr]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  · simp [link,hl]

theorem link_slope_bound (b Δ w : ℂ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ᶠ a : ℂ × ℂ in (𝓝[≠] b) ×ˢ (𝓝[≠] b), ∀ s t : Triple,
        ‖slope (fun x => link x Δ w s t) b a.1 - slope (fun x => link x Δ w s t) b a.2‖ ≤
          C * (‖a.1 - b‖ + ‖a.2 - b‖) * ‖link R 0 0 s t‖ := by
  let R := ‖b‖ + 1
  have he : ∀ᶠ x in 𝓝[≠] b, x ≠ b ∧ x ∈ ball b 1 :=
    (show ∀ᶠ x in 𝓝[≠] b, x ≠ b from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos))
  refine ⟨4 * cost R Δ w,R,mul_pos (by norm_num) (Real.exp_pos _),by unfold R; positivity,?_⟩
  refine eventually_prod_iff.mpr ⟨_,he,_,he,?_⟩
  intro x hx y hy s t
  let f (u : ℂ) := link u Δ w s t
  have hm (u : ℂ) (hu : u ∈ ball b 1) : ‖f u‖ ≤ cost R Δ w * ‖link R 0 0 s t‖ :=
    link_bound_coupling (norm_lt_of_mem_ball hu).le Δ w s t
  have hd := dslope_difference (link_differentiable_coupling Δ w s t).differentiableOn
    hm hx.2 hy.2
  rw [dslope_of_ne _ hx.1, dslope_of_ne _ hy.1] at hd
  exact hd.trans_eq (by dsimp only; ring)

end XXZ.AnnalsGibbs.Original
