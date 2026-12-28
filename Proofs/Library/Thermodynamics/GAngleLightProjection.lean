import XXZ.PhaseFourGAngleLightComponents
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Complex.Basic

/-! Step 70, step70_assignment.md §3. Work with period p.
After each angular shift one planar disc is enough for each
cylinder disc on the narrow strip. The product metric on the
cylinder costs at most a factor of two in the plane. -/
noncomputable section
open Metric Set
namespace XXZ.Step70.Angles.Assignment.Discs

variable {p : ℝ} {z : ℂ} {u : ℝ × AddCircle p} {a : AddCircle p}

theorem exists_argument (θ : AddCircle p) :
    ∃ y : ℝ, (y:AddCircle p) = θ ∧ |y| = ‖θ‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change ∃ y : ℝ, (y:AddCircle p) = (x:AddCircle p) ∧ |y| = ‖(x:AddCircle p)‖
  refine ⟨x-round (p⁻¹*x)*p,?_,(AddCircle.norm_eq p).symm⟩
  rw [←zsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]

def argument (θ : AddCircle p) : ℝ := (exists_argument θ).choose

theorem argument_coe (θ : AddCircle p) : (argument θ : AddCircle p) = θ :=
  (exists_argument θ).choose_spec.1

theorem argument_norm (θ : AddCircle p) : |argument θ| = ‖θ‖ :=
  (exists_argument θ).choose_spec.2

def project (a : AddCircle p) (z : ℂ) : ℝ × AddCircle p := (z.re,(z.im:AddCircle p)+a)

def center (a : AddCircle p) (u : ℝ × AddCircle p) : ℂ :=
  u.1+argument (u.2-a)*Complex.I

theorem project_center (a : AddCircle p) (u : ℝ × AddCircle p) :
    project a (center a u) = u := by
  simp [project,center,argument_coe]

theorem norm_small (hp : 0 < p) {x : ℝ} (hx : |x| ≤ p/2) : ‖(x:AddCircle p)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr (by rwa [abs_of_pos hp])

theorem project_distance (hp : 0 < p) (hz : |z.im| ≤ p/8)
    (hu : dist (project a z) u ≤ p/8) :
    dist z (center a u) ≤ 2*dist (project a z) u := by
  have h₁ : |z.re-u.1| ≤ dist (project a z) u := by
    rw [project,Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h₂ : ‖(z.im:AddCircle p)-(u.2-a)‖ ≤ dist (project a z) u := by
    rw [project,Prod.dist_eq,sub_sub_eq_add_sub,←dist_eq_norm]
    exact le_max_right _ _
  have h₃ : |argument (u.2-a)| ≤ p/4 := by
    rw [argument_norm]
    have h0 := norm_sub_le (z.im:AddCircle p) ((z.im:AddCircle p)-(u.2-a))
    rw [sub_sub_cancel,norm_small hp (show |z.im| ≤ p/2 by linarith)] at h0
    linarith
  have h₄ : |z.im-argument (u.2-a)| ≤ dist (project a z) u := by
    have hv : |z.im-argument (u.2-a)| ≤ p/2 := by
      linarith [abs_sub z.im (argument (u.2-a))]
    rw [←norm_small hp hv,AddCircle.coe_sub,argument_coe]
    exact h₂
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,center,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  linarith

theorem project_mem_ball (hp : 0 < p) (hz : |z.im| ≤ p/8)
    {r : ℝ} (hr : r ≤ p/8) (h : project a z ∈ closedBall u r) :
    z ∈ closedBall (center a u) (2*r) :=
  mem_closedBall.mpr ((project_distance hp hz ((mem_closedBall.mp h).trans hr)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp h) zero_le_two))

variable {ι : Type*} {I : Finset ι} {c : ι → ℂ} {ρ : ι → ℝ}
  {K : Set ℂ} {η : ℝ}

/-- Avoiding a padded planar disc gives strict avoidance of the
original closed cylinder disc at every frontier point. -/
theorem frontier_project (hp : 0 < p) (hz : |z.im| ≤ p/8)
    (hρ : ∀ i ∈ I, 0 ≤ ρ i) (hK : K ∈ components I c ρ) (hf : z ∈ frontier K)
    {r : ℝ} (hr : r ≤ p/8)
    (hdisc : ∃ i ∈ I, c i = center a u ∧ 2*r < ρ i) :
    project a z ∉ closedBall u r := by
  obtain ⟨i,hi,hc,hd⟩ := hdisc
  have h0 := frontier_outside hρ hK hf hi hd
  rw [hc] at h0
  exact fun h => h0 (project_mem_ball hp hz hr h)

/-- For the small discs there is no need for padding, since their
required minimum distance is a non-strict inequality. -/
theorem frontier_project_le (hp : 0 < p) (hz : |z.im| ≤ p/8)
    (hρ : ∀ i ∈ I, 0 ≤ ρ i) (hK : K ∈ components I c ρ) (hf : z ∈ frontier K)
    (hη : η ≤ p/8) (hdisc : ∃ i ∈ I, c i = center a u ∧ 2*η ≤ ρ i) :
    η ≤ dist u (project a z) := by
  obtain ⟨i,hi,hc,hd⟩ := hdisc
  have h0 := hd.trans (frontier_distance hρ hK hf hi)
  rw [hc] at h0
  rw [dist_comm]
  by_contra! h
  exact (not_lt_of_ge h0) ((project_distance hp hz (h.le.trans hη)).trans_lt
    (mul_lt_mul_of_pos_left h zero_lt_two))

theorem frontier_plane_le (hρ : ∀ i ∈ I, 0 ≤ ρ i) (hK : K ∈ components I c ρ)
    (hf : z ∈ frontier K) {w : ℂ} (hdisc : ∃ i ∈ I, c i = w ∧ η ≤ ρ i) :
    η ≤ dist w z := by
  obtain ⟨i,hi,rfl,hd⟩ := hdisc
  rw [dist_comm]
  exact hd.trans (frontier_distance hρ hK hf hi)

end XXZ.Step70.Angles.Assignment.Discs
end
