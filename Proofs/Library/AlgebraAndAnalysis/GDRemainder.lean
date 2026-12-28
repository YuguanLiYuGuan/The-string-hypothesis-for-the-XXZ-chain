import XXZ.PhaseFourDetFixedRecover

/-! Frozen 93B Lemma 3.2. The input site polynomial may be any monic
polynomial of the indicated degree. No separation of its roots is used. -/
noncomputable section
open Polynomial Complex Finset
open scoped Real
namespace XXZ.Paper93B.GD
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary Step61.Limit
open Step65.Orbits Step65.Orbits.Rational Step65.Orbits.Nodes
variable (s : Shape) {Γ : ℂ[X]}

theorem recover_iff (hΓ : Γ.IsMonicOfDegree (2*s.n)) (u : Values s.M 0) :
    s.EAt Γ u = 0 ↔
      ∃! x : Point s.n, s.pr x = u ∧
        s.P x * (s.F x).comp s.L + W s.η (s.H x) (s.R x) = Γ := by
  simp_rw [← Shape.full_site]
  refine ⟨fun h => s.unique_lift hΓ h,?_⟩
  rintro ⟨x,⟨hx,h⟩,_⟩
  rw [← hx,s.project_site,←add_sub_assoc,h,sub_self]
  rw [zero_modByMonic]
  funext i
  exact coeff_zero _

lemma angular_norm (hd : 0 < s.d) (hl : s.d < s.m) :
    ‖sinh s.η‖ = Real.sin ((s.d:ℝ)*π/s.m) := by
  let u := (s.d:ℝ)*π/s.m
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.pos
  have hu : 0 < u := by unfold u;positivity
  have hv : u < π := by
    unfold u
    rw [div_lt_iff₀ hm,mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hl) Real.pi_pos
  have he : s.η = (u:ℂ)*Complex.I := by
    unfold Shape.η angle u
    push_cast
    ring
  rw [he,sinh_mul_I,norm_mul,norm_I,mul_one,←ofReal_sin,norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu hv)]

theorem jacobian (hd : 0 < s.d) (hl : s.d < s.m) (x : Point s.n)
    (h : s.P x * (s.F x).comp s.L + W s.η (s.H x) (s.R x) = Γ) :
    ‖(s.dΦ x).toLinearMap.det‖ =
      ((s.m:ℝ)/(2*Real.sin ((s.d:ℝ)*π/s.m))^(s.m-1))^(2*s.k) *
        ‖(s.dAt x Γ).toLinearMap.det‖ := by
  rw [s.determinant_general x Γ ((s.full_site x).trans h), angular_norm s hd hl]

end XXZ.Paper93B.GD
end

