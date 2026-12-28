import AnnalsGibbs.ClaudeTBASegm
import AnnalsGibbs.ClaudeTBARes3
import AnnalsGibbs.ClaudeTBAPlaneOp

/-! Three intermediate identities in the segment and terminal calculations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA

theorem Seg.interior_product (h Q : ℕ → ℂ) (i k j : ℕ) :
    let Y := Seg.Yr h Q
    let l := ∑ a ∈ Finset.Ico (i+1) k, Y a
    let r := ∑ a ∈ Finset.Ico (k+1) j, Y a
    (l + Y k) * (Y k + r) = Y k * (l + Y k + r) + l*r := by
  intro Y l r
  ring

namespace Res

theorem open_ratio_slit {η w : ℂ} (h : Reg η w) (g : ℝ) :
    (1 + tB η g) / (1 - tB η g) ∈ Complex.slitPlane := by
  have hi : (tB η g).re = 0 := by
    unfold tB
    rw [show (-2 * (g:ℂ)) = ((-2 * g : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv,
      Complex.re_ofReal_mul,Complex.inv_re,h.sinh_re,zero_div,mul_zero]
  have hn : 1 - tB η g ≠ 0 := by simpa [tB_neg,sub_eq_add_neg] using one_add_tB h (-g)
  let r := (1 + tB η g) / (1 - tB η g)
  change 0 < r.re ∨ r.im ≠ 0
  by_cases him : r.im = 0
  · have he : r * (1 - tB η g) = 1 + tB η g := div_mul_cancel₀ _ hn
    have hr := congrArg Complex.re he
    simp only [Complex.mul_re,Complex.sub_re,Complex.add_re,Complex.one_re,hi,him,
      zero_mul,sub_zero,add_zero,mul_one] at hr
    exact Or.inl (by rw [hr]; exact zero_lt_one)
  exact Or.inr him

theorem open_log_ratio {η w : ℂ} (h : Reg η w) (g : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.log ((1 + tB η u) / (1 - tB η u)))
      (-4 / (Complex.sinh η * (1 - tB η g ^ 2))) g := by
  have ht : HasDerivAt (tB η) (-2 / Complex.sinh η) g := by
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := g)).const_mul (-2:ℂ)).div_const (Complex.sinh η)
    unfold tB
    exact hd.congr_deriv (by simp)
  have hm : 1 - tB η g ≠ 0 := by simpa [tB_neg,sub_eq_add_neg] using one_add_tB h (-g)
  have hp := one_add_tB h g
  have hd := ((ht.const_add 1).div (ht.const_sub 1) hm).clog_real (open_ratio_slit h g)
  refine hd.congr_deriv ?_
  have hs := h.ne
  simp only [Pi.div_apply]
  rw [show 1 - tB η g ^ 2 = (1-tB η g)*(1+tB η g) by ring]
  field_simp
  ring

end Res

namespace Plane

theorem terminal_shift_terms (c d k : ℝ) (G_D G_v : ℂ) :
    let C := fun r => (Ch r k : ℂ)
    let H := 2*C c*G_D - 2*C d*G_v
    C (c-d)/C d*G_D + (C (c+d)/C c - 2*C d)*G_v =
      C (c-d)/(2*C c*C d)*H := by
  intro C H
  have hc : C c ≠ 0 := Complex.ofReal_ne_zero.mpr (Ch_pos c k).ne'
  have hd : C d ≠ 0 := Complex.ofReal_ne_zero.mpr (Ch_pos d k).ne'
  have ha : C (c+d) = 2*C c*C d - C (c-d) := by
    apply eq_sub_of_add_eq
    simpa [C] using congrArg Complex.ofReal (two_Ch c d k).symm
  rw [ha]
  dsimp only [H]
  field_simp
  ring

end Plane

theorem terminal_modulus (s x u y σ : ℝ) (hs : s ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    ‖Complex.cosh (s * ((x:ℂ) + Complex.I * ((y:ℂ) - σ * Real.pi / s) - u) / 2)‖ =
      ‖Complex.sinh (s * ((x:ℂ) - u + Complex.I * y) / 2)‖ := by
  let z := s * ((x:ℂ) - u + Complex.I * y) / 2
  have ht : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h : s * ((x:ℂ) + Complex.I * ((y:ℂ) - σ * Real.pi / s) - u) / 2 =
      z - (σ:ℂ)*((Real.pi:ℂ)/2)*Complex.I := by
    dsimp [z]
    field_simp
    ring
  rw [h,Complex.cosh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I]
  rcases hσ with rfl | rfl <;>
    simp [Complex.cos_pi_div_two,Complex.sin_pi_div_two,z]

#print axioms Seg.interior_product
#print axioms Res.open_log_ratio
#print axioms Plane.terminal_shift_terms
#print axioms terminal_modulus
end XXZ.AnnalsGibbs.TBA
end
