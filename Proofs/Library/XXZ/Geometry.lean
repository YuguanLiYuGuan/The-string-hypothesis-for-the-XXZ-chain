import Mathlib
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace XXZ

/-- Midpoints of chords of the unit circle, including the degenerate chords. -/
theorem unit_chord_midpoint_iff (d : ℂ) :
    (∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (u + v) / 2 = d) ↔ ‖d‖ ≤ 1 := by
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    rw [norm_div]
    have h := norm_add_le u v
    rw [hu, hv] at h
    norm_num
    linarith
  · intro hd
    let r := ‖d‖
    let t := Real.sqrt (1 - r^2)
    let p := Complex.exp ((d.arg : ℂ) * Complex.I)
    have hp : ‖p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hpd : (r : ℂ) * p = d := Complex.norm_mul_exp_arg_mul_I _
    have hr : 0 ≤ r := norm_nonneg _
    have hr' : r ≤ 1 := hd
    have ht : t^2 = 1 - r^2 := Real.sq_sqrt (by nlinarith)
    have hunit (s : ℝ) (hs : s^2 = t^2) : ‖(⟨r,s⟩ : ℂ)‖ = 1 := by
      have h := Complex.sq_norm (⟨r,s⟩ : ℂ)
      rw [Complex.normSq_apply] at h
      change ‖(⟨r,s⟩ : ℂ)‖ ^ 2 = r*r + s*s at h
      nlinarith [norm_nonneg (⟨r,s⟩ : ℂ)]
    refine ⟨(⟨r,t⟩ : ℂ) * p, (⟨r,-t⟩ : ℂ) * p, ?_, ?_, ?_⟩
    · simp [norm_mul, hp, hunit t rfl]
    · simp [norm_mul, hp, hunit (-t) (by ring)]
    · have hs : (⟨r,t⟩ : ℂ) + ⟨r,-t⟩ = 2*(r : ℂ) := by
        apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        ring
      rw [← add_mul, hs, ← hpd]
      ring

/-- The parameter of the two-body scattering pole. -/
theorem unit_scattering_pole_iff (d : ℂ) :
    (∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ 1 + z*w - 2*d*z = 0) ↔ ‖d‖ ≤ 1 := by
  rw [← unit_chord_midpoint_iff]
  constructor
  · rintro ⟨z,w,hz,hw,h⟩
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    refine ⟨z⁻¹, w, by simp [hz], hw, ?_⟩
    field_simp
    linear_combination h
  · rintro ⟨u,v,hu,hv,rfl⟩
    have hn : u ≠ 0 := by intro e; simp [e] at hu
    refine ⟨u⁻¹, v, by simp [hu], hv, ?_⟩
    field_simp
    ring

/-- Every neighbourhood contains a point of every sufficiently late set. The
    physical specialization uses index n for a chain of length 2n. -/
def lowerLimit (S : ℕ → Set ℂ) : Set ℂ :=
  {d | ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z ∈ S n, dist d z < ε}

theorem lowerLimit_closed (S : ℕ → Set ℂ) : IsClosed (lowerLimit S) := by
  rw [← closure_subset_iff_isClosed]
  intro d hd ε hε
  obtain ⟨x,hx,hxd⟩ := Metric.mem_closure_iff.mp hd (ε/2) (by linarith)
  filter_upwards [hx (ε/2) (by linarith)] with n hn
  obtain ⟨z,hz,hxz⟩ := hn
  exact ⟨z,hz,lt_of_le_of_lt (dist_triangle d x z) (by linarith)⟩

theorem compact_uniform_approximation {K : Set ℂ} {S : ℕ → Set ℂ}
    (hK : IsCompact K) (h : K ⊆ lowerLimit S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∃ z ∈ S n, dist x z < ε := by
  obtain ⟨T,hTK,hTf,hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε/2 by linarith)
  have hall : ∀ᶠ n in atTop, ∀ t ∈ T, ∃ z ∈ S n, dist t z < ε/2 :=
    (eventually_all_finite hTf).mpr fun t ht => h (hTK ht) _ (by linarith)
  filter_upwards [hall] with n hn x hx
  obtain ⟨t,ht,htx⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨z,hz,htz⟩ := hn t ht
  exact ⟨z,hz,lt_of_le_of_lt (dist_triangle x t z) (add_lt_of_lt_sub_left
    (by have := Metric.mem_ball.mp htx; linarith))⟩

end XXZ
