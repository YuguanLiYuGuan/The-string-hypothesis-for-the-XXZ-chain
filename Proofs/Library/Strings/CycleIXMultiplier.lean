import StringsIX.AxisCycle
import AnnalsGibbs.PVIIITrace

/-! The multiplier in the last fusion level. For a real twist both
norms are exactly one. For open boundaries the multiplier itself
is independent of length. With free ends each individual factor is
one since the boundary function is even and nonzero off the axis. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 460000
variable (c : Model)

theorem m_ratio : c.m = c.h 0 c.s / c.h 0 0 := by
  rw [c.edge_relation,mul_div_cancel_right₀ _ (c.h_ne 0)]

theorem m_ne : c.m ≠ 0 := by
  rw [c.m_ratio]
  exact div_ne_zero (c.h_ne c.s) (c.h_ne 0)

theorem m_inv_ratio : c.m⁻¹ = c.h 0 0 / c.h 0 c.s := by
  rw [c.m_ratio,inv_div]

theorem norm_m_periodic (hp : c.per) : ‖c.m‖ = 1 := by
  simp [m,hp,norm_pow,Twisted.norm_twist]

theorem norm_m_inv_periodic (hp : c.per) : ‖c.m⁻¹‖ = 1 := by
  rw [norm_inv,c.norm_m_periodic hp,inv_one]

theorem m_open_length (hp : c.per = false) (L N : ℕ) :
    ({c with L := L, N := N} : Model).m = c.m := by
  simp only [m,ends,hp,Bool.false_eq_true,ite_false]

theorem norm_m_length (L N : ℕ) :
    ‖({c with L := L, N := N} : Model).m‖ = ‖c.m‖ := by
  by_cases hp : c.per
  · exact (({c with L := L, N := N} : Model).norm_m_periodic hp).trans
      (c.norm_m_periodic hp).symm
  simp only [m,ends,ite_eq_right hp]

theorem norm_m_inv_length (L N : ℕ) :
    ‖({c with L := L, N := N} : Model).m⁻¹‖ = ‖c.m⁻¹‖ := by
  rw [norm_inv,norm_inv,c.norm_m_length L N]

theorem norm_one_div_m_length (L N : ℕ) :
    ‖1 / ({c with L := L, N := N} : Model).m‖ = ‖1 / c.m‖ := by
  rw [one_div,one_div,c.norm_m_inv_length L N]

theorem m_bounds :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ L N : ℕ,
      let u : Model := {c with L := L, N := N}
      ‖u.m‖ ≤ H ∧ ‖u.m⁻¹‖ ≤ H := by
  refine ⟨max 1 (max ‖c.m‖ ‖c.m⁻¹‖),le_max_left _ _,?_⟩
  intro L N
  dsimp only
  rw [c.norm_m_length L N,c.norm_m_inv_length L N]
  exact ⟨(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem m_edge_bounds :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ L N : ℕ,
      let u : Model := {c with L := L, N := N}
      ‖u.h 0 u.s / u.h 0 0‖ ≤ H ∧ ‖u.h 0 0 / u.h 0 u.s‖ ≤ H := by
  obtain ⟨H,hH,h⟩ := c.m_bounds
  refine ⟨H,hH,?_⟩
  intro L N u
  rw [← u.m_ratio,← u.m_inv_ratio]
  exact h L N

theorem m_free (hp : c.per = false) (hb : c.b = 0) (hd : c.d = 0) : c.m = 1 := by
  have he (u : ℂ) : (c.ends c.t).B u = (c.ends c.t).B (-u) := by
    simp [ends,Ends.B,Q.ends,Q.boundary,hb,hd]
  have hw : (c.w/2).re ≠ 0 := by rw [← c.x0]; exact c.x0_off
  rw [m,ite_eq_right (show ¬ c.per by simp [hp]),Ends.r]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [he ((c.ends c.t).u (c.w/2) j),div_self ((c.ends c.t).reflected_ne hw j)]

theorem m_free_update (L N : ℕ) :
    ({c with per := false,L := L,N := N,b := 0,d := 0} : Model).m = 1 :=
  m_free _ rfl rfl rfl

#print axioms XXZ.StringsIX.Resonance.Model.m_ratio
#print axioms XXZ.StringsIX.Resonance.Model.m_ne
#print axioms XXZ.StringsIX.Resonance.Model.m_inv_ratio
#print axioms XXZ.StringsIX.Resonance.Model.norm_m_periodic
#print axioms XXZ.StringsIX.Resonance.Model.m_open_length
#print axioms XXZ.StringsIX.Resonance.Model.norm_m_length
#print axioms XXZ.StringsIX.Resonance.Model.norm_m_inv_length
#print axioms XXZ.StringsIX.Resonance.Model.m_bounds
#print axioms XXZ.StringsIX.Resonance.Model.m_edge_bounds
#print axioms XXZ.StringsIX.Resonance.Model.m_free
#print axioms XXZ.StringsIX.Resonance.Model.m_free_update
end XXZ.StringsIX.Resonance.Model
end
