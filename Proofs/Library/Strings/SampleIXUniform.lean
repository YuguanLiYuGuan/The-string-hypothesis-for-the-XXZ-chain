import StringsIX.SampleIXBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The chain length changes at most the sign of the twist factor.
The same off-resonance neighborhood and positive derivative bound
therefore work for all lengths and all sectors. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

theorem m_b_mod_two (L N : ℕ) :
    (fun x : ℝ => ({c with L := L, N := N, b := x} : Model).m) =
    (fun x : ℝ => ({c with L := L%2, b := x} : Model).m) := by
  have h : (-1:ℂ)^(c.p*L) = (-1:ℂ)^(c.p*(L%2)) := by
    calc
      _ = (-1:ℂ)^(c.p*(L%2 + 2*(L/2))) := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_add,pow_add,Nat.mul_left_comm c.p 2,pow_mul (-1:ℂ) 2,neg_one_sq,one_pow,mul_one]
  funext x
  simp only [m,h]
  rfl

theorem m_b_common :
    ∀ᶠ x : ℝ in 𝓝[≠] c.b, ∀ L N : ℕ, ({c with L := L, N := N, b := x} : Model).m ≠ 1 := by
  filter_upwards [({c with L := 0} : Model).m_b_eventually,
    ({c with L := 1} : Model).m_b_eventually] with x h₀ h₁ L N
  rw [congrFun (c.m_b_mod_two L N) x]
  rcases Nat.mod_two_eq_zero_or_one L with he|he
  · rw [he]; exact h₀
  rw [he]; exact h₁

theorem m_b_nonresonant :
    ∀ᶠ x : ℝ in 𝓝[≠] c.b, ∀ L : ℕ, Nonresonant c.per L c.p c.s c.t x c.d := by
  filter_upwards [c.m_b_common] with x hx L
  by_contra h
  exact hx L c.N (({c with L := L, b := x} : Model).resonance_m h)

/-- In the open case a nonresonant boundary remains nonresonant at
every length. In the periodic case the norm at resonance is exactly s. -/
theorem m_b_deriv_lower (hp : c.p.Coprime c.s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L N : ℕ, ({c with L := L, N := N} : Model).m = 1 →
      δ ≤ ‖deriv (fun x : ℝ => ({c with L := L, N := N, b := x} : Model).m) c.b‖ := by
  by_cases h : c.per
  · refine ⟨c.s,by exact_mod_cast c.hs,fun L N hm => ?_⟩
    exact (({c with L := L, N := N} : Model).m_b_twist_norm h hm).ge
  have he (L N : ℕ) :
      (fun x : ℝ => ({c with L := L, N := N, b := x} : Model).m) =
      (fun x : ℝ => ({c with b := x} : Model).m) := by
    funext x
    simp only [m,ite_eq_right h]
    rfl
  by_cases hm : c.m = 1
  · refine ⟨_,norm_pos_iff.mpr (c.m_b_deriv_ne hp hm),fun L N _ => ?_⟩
    rw [he L N]
  refine ⟨1,zero_lt_one,fun L N hs => ?_⟩
  exact (hm ((congrFun (he L N) c.b).symm.trans hs)).elim

theorem m_b_quotient (hm : c.m = 1) :
    Tendsto (fun x : ℝ => (({c with b := x} : Model).m - 1) / ((x:ℂ)-c.b))
      (𝓝[≠] c.b) (𝓝 (deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b)) := by
  refine c.m_b_differentiable.hasDerivAt.tendsto_slope.congr fun x => ?_
  rw [slope_def_module,real_smul,ofReal_inv,ofReal_sub,div_eq_mul_inv]
  change ((x:ℂ)-c.b)⁻¹ * (({c with b := x} : Model).m - c.m) = _
  rw [hm,mul_comm]

/-- A bound on the actual quotient on a common deleted neighborhood,
obtained only after the finite-size derivative has been taken. -/
theorem m_b_quotient_lower (hp : c.p.Coprime c.s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in 𝓝[≠] c.b,
      ∀ L N : ℕ, ({c with L := L, N := N} : Model).m = 1 →
        δ ≤ ‖(({c with L := L, N := N, b := x} : Model).m - 1) / ((x:ℂ)-c.b)‖ := by
  obtain ⟨d,hd,he⟩ := c.m_b_deriv_lower hp
  have hq (k : ℕ) : ∀ᶠ x : ℝ in 𝓝[≠] c.b, ({c with L := k} : Model).m = 1 →
      d/2 ≤ ‖(({c with L := k, b := x} : Model).m - 1) / ((x:ℂ)-c.b)‖ := by
    by_cases h : ({c with L := k} : Model).m = 1
    · have ht := (({c with L := k} : Model).m_b_quotient h).norm
      exact (ht.eventually (le_mem_nhds ((half_lt_self hd).trans_le (he k c.N h)))).mono
        (fun _ hh _ => hh)
    exact .of_forall fun _ hh => (h hh).elim
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hq 0,hq 1] with x h₀ h₁ L N hm
  have hm' := (congrFun (c.m_b_mod_two L N) c.b).symm.trans hm
  rw [congrFun (c.m_b_mod_two L N) x]
  rcases Nat.mod_two_eq_zero_or_one L with he'|he'
  · rw [he'] at hm' ⊢
    exact h₀ hm'
  rw [he'] at hm' ⊢
  exact h₁ hm'

#print axioms XXZ.StringsIX.Resonance.Model.m_b_mod_two
#print axioms XXZ.StringsIX.Resonance.Model.m_b_common
#print axioms XXZ.StringsIX.Resonance.Model.m_b_nonresonant
#print axioms XXZ.StringsIX.Resonance.Model.m_b_deriv_lower
#print axioms XXZ.StringsIX.Resonance.Model.m_b_quotient
#print axioms XXZ.StringsIX.Resonance.Model.m_b_quotient_lower
end XXZ.StringsIX.Resonance.Model
end
