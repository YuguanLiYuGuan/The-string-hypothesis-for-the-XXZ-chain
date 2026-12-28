import AnnalsGibbs.ClaudeTBAInvert
import AnnalsGibbs.ClaudeTBAGreen

/-! 745498f1, thermal/14o_scattering.tex:119–121,135–138.
Keep the intermediate terms, in particular at frequency zero. -/
noncomputable section
open scoped Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {N : ℕ∞}
set_option maxHeartbeats 850000

theorem Adm.adjoining {J j : ℕ} (h : Adm α J) (k : ℝ)
    (h1 : 1 ≤ j) (h2 : j ≤ J) :
    let r := row α j
    let X := (XY α j).1
    let Y := (XY α j).2
    let mid := Ch r.c k * (Sh r.c k * Gs X r.u k + Sh r.A k * Gs Y r.v k) -
      2 * Real.sinh (π*r.c*k) * Real.sinh (π*r.d*k)
    Sh r.c k * Gs (glue r X Y) (r.u+r.v) k + Sh r.d k * Gs Y r.v k = mid ∧
      mid = 2 * Ch (r.c-r.d) k := by
  dsimp only
  have hm := h.pair_Sh k h1 h2
  have hb : Ch (row α j).c k * (Sh (row α j).c k * Gs (XY α j).1 (row α j).u k +
      Sh (row α j).A k * Gs (XY α j).2 (row α j).v k) -
      2 * Real.sinh (π*(row α j).c*k) * Real.sinh (π*(row α j).d*k) =
      2 * Ch ((row α j).c-(row α j).d) k := by
    rw [hm]
    unfold Ch
    rw [show π*((row α j).c-(row α j).d)*k = π*(row α j).c*k - π*(row α j).d*k by ring,
      Real.cosh_sub]
    ring
  refine ⟨Eq.trans ?_ hb.symm,hb⟩
  by_cases hk : k = 0
  · subst k
    rw [Gs_zero,Gs_zero]
    unfold Sh Ch
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_zero,Real.cosh_zero,Nat.cast_add]
    change (row α j).c * _ + ((row α j).A-(row α j).c) * _ = _
    linear_combination 2 * (h.inv j h2).det
  · have hp := phase_int α j
    have hw := (h.pair2 k j h1 h2).next (h.arc j h1 h2) (h.inv j h2)
      (u_pos α j h1) (sg_cases α j) hp.1 hp.2
    rw [← sinh_mul_Sh,← sinh_mul_Sh] at hw
    apply mul_left_cancel₀ (sinh_ne hk)
    linear_combination hw

theorem difference_at_successor (hL : IsLen α N) (k : ℝ) {i : ℕ} (h1 : 1 ≤ i)
    (hi : (i:ℕ∞) < N) :
    ah α i k * (Gh α i k - KF α N k (fun j => Gh α j k) i) -
      Gh α i k * (ah α i k - KF α N k (fun j => ah α j k) i) =
      -(row α i).σ + if 2 ≤ i then
        (row α i).σ * (row α (i-1)).σ * (row α (i-1)).σ else 0 := by
  have e := KF_wron α N k (fun j => ah α j k) (fun j => Gh α j k) i
  rw [wron_prev hL k h1 hi.le, ite_eq_left hi, wron hL k h1 hi] at e
  by_cases h : 2 ≤ i
  · rw [ite_eq_right (show i ≠ 1 by omega)] at e
    rw [ite_eq_left h,mul_assoc,sg_sq]
    linear_combination -e
  · rw [ite_eq_left (show i = 1 by omega)] at e
    rw [ite_eq_right h]
    linear_combination -e

#print axioms Adm.adjoining
#print axioms difference_at_successor
end XXZ.AnnalsGibbs.TBA.Plane
end
