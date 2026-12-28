import AFOEdgeNormal
import AFOEdgePotential
import Bridge.StepsAngleTay

/-! 08_easyplane.tex, lines 272–275 and 513–519. Put the extension
of the physical function on the whole closed strip. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


open Bridge _root_.XXZ.AnnalsGibbs.TBA.Inv
variable {α : ℝ} {j : ℕ} (ha : 0 < α) (hh : α ≤ 1/2) (b z : ℝ)
    (hj : 1 ≤ j) (hJ : (j:ℕ∞) ≤ len α)

/-- The function in 04_inversion.tex, with the same edge weights and d
as in Bridge.Steps.planeX_chain. -/
def physical (α b z : ℝ) (j : ℕ) (x y : ℝ) :=
  ID (edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
    (edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
    (dMean (dimR α j - 2) (π*α) (parityD α j) b z) (x + y * I)

include ha hh hj hJ

theorem physical_zero (x : ℝ) : physical α b z j x 0 = 0 := by
  obtain ⟨k, hk⟩ := Ang.phD_int α j
  have G := Inv.geo_plane (π*α) k (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hk] at G
  obtain ⟨-, -, -, -, h⟩ := Inv.edges_row (D := dimR α j) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row (isLen_len ha hh) hj hJ hζ)
  have hx := h (x:ℂ)
  rw [Complex.conj_ofReal] at hx
  simp [physical, ID, vertI, hx]

theorem physical_eq {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) :
    physical α b z j x y = Ang.Jf (XS α b z j) x y := by
  let w := π * (row α j).c
  have hw : 0 < w := mul_pos Real.pi_pos ((isLen_len ha hh).c_pos hj hJ)
  have hΦ : Decay w (XS α b z j) := by
    have he : weighted (XS α b z j) 0 = XS α b z j := funext fun κ => by simp [weighted]
    rw [← he]
    exact all_moments ha hh b z hj hJ 0
  have hi : ∀ v ∈ Ioo (-w) w,
      HasDerivAt (fun y => physical α b z j x y - Ang.Jf (XS α b z j) x y) 0 v := by
    intro v hv
    have h := (Bridge.Steps.planeX_chain ha hh b z hj hJ).2.1 x v hx (abs_lt.2 hv)
    exact (h.sub (Ang.Jf_deriv hΦ x (abs_lt.2 hv))).congr_deriv (sub_self _)
  have hf := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (hi v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hi v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-w) w) (⟨by linarith, hw⟩ : (0:ℝ) ∈ Ioo _ _)
  beta_reduce at hf
  rw [physical_zero ha hh b z hj hJ, Ang.Jf_zero, sub_self] at hf
  exact sub_eq_zero.1 hf

/-- Smooth extension of both I and its normal derivative, with one-sided
derivatives on both edges. Physical equality is only used on the open
region from 04_inversion.tex. -/
theorem planeX_closed :
    let w := π * (row α j).c
    let F := Ang.Jf (XS α b z j)
    let D := fun x y : ℝ => π * (mulC (XS α b z j) y x).re
    (∀ x y, x ≠ 0 → |y| < w → physical α b z j x y = F x y) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) {p | |p.2| ≤ w} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D p.1 p.2) {p | |p.2| ≤ w} ∧
    (∀ x y, |y| < w → HasDerivAt (F x) (D x y) y) ∧
    ∀ x, HasDerivWithinAt (F x) (D x w) (Iic w) w ∧
      HasDerivWithinAt (F x) (D x (-w)) (Ici (-w)) (-w) := by
  intro w F D
  have hw : 0 < w := mul_pos Real.pi_pos ((isLen_len ha hh).c_pos hj hJ)
  have hM := all_moments ha hh b z hj hJ
  have hΦ : Decay w (XS α b z j) := by
    simpa only [show weighted (XS α b z j) 0 = XS α b z j from
      funext fun κ => by simp [weighted]] using hM 0
  exact ⟨fun _ _ hx hy => physical_eq ha hh b z hj hJ hx hy,
    potential_smooth hw hM, normal_smooth ha hh b z hj hJ,
    fun x _ hy => Ang.Jf_deriv hΦ x hy, normal_both ha hh b z hj hJ⟩

#print axioms physical_zero
#print axioms physical_eq
#print axioms planeX_closed
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
