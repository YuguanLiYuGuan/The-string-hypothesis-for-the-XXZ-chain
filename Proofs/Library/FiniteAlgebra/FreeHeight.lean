import XXZ.PhaseThreeFreeNodes
import XXZ.PhaseThreeFreeRoots

/-! Step 60, free point §6. Uniform bounds for the factors in (5)
and (8) at any reciprocal or signed choice of spectral points.
Use the squared-node estimates already proved in FreeNodes. -/
noncomputable section
open Real Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {a b : Fin (2*n)} {z : ℂ}

theorem height_ge_one (n : ℕ) : 1 ≤ height n := by unfold height; simp
theorem height_ge_two (a : Fin (2*n)) : 2 ≤ height n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := a.isLt;omega)
  unfold height
  linarith

private theorem angle_phase (i : Fin n) : Step34.angle i = angle i := by
  unfold Step34.angle angle Step34.Modes.phase height
  push_cast
  ring

private theorem node_sq_cos (p : Pairing n) (a : Fin (2*n)) :
    node p a ^ 2 = 4 * cos (angle (pairOf p a))^2 := by
  obtain ⟨⟨i,b⟩,rfl⟩ := p.surjective a
  rw [pair_pairOf_apply,←angle_phase]
  cases b
  · rw [pair_node_false];ring
  · rw [pair_node_true];ring

theorem signedNode_sq (p : Pairing n) (a : Fin (2*n)) :
    signedNode p a ^ 2 = (secSq (pairOf p a) : ℂ) := by
  rw [signedNode,div_pow,←Complex.ofReal_pow,node_sq_cos,secSq]
  push_cast
  rw [neg_sq,show (2:ℂ)^2 = 4 by norm_num,div_mul_eq_div_div,
    div_self (by norm_num : (4:ℂ) ≠ 0),one_div]

theorem signedNode_bound (p : Pairing n) (a : Fin (2*n)) :
    ‖signedNode p a‖ ≤ height n := by
  have h : ‖signedNode p a‖^2 ≤ height n ^ 2 := by
    rw [←norm_pow,signedNode_sq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (secSq_bounds _).1)]
    exact (secSq_bounds _).2
  nlinarith [norm_nonneg (signedNode p a),height_ge_one n]

private theorem point_sin (i : Fin n) : (height n)⁻¹ ≤ sin (angle i) := by
  have ht : 0 < π / height n := div_pos pi_pos (zero_lt_one.trans_le (height_ge_one n))
  have hl : π / height n ≤ angle i := le_mul_of_one_le_left ht.le (by simp)
  have hu : angle i ≤ π / 2 := by
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have h := mul_le_mul_of_nonneg_right hi ht.le
    have e : (2*(n:ℝ)+1)*(π / height n) = π :=
      mul_div_cancel₀ _ (zero_lt_one.trans_le (height_ge_one n)).ne'
    unfold angle
    linarith
  refine le_trans ?_ (Real.mul_le_sin (ht.le.trans hl) hu)
  calc
    _ = 2/π * (π / height n / 2) := by
      have := zero_lt_one.trans_le (height_ge_one n)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem cross_bound (h : pairOf p a ≠ pairOf p b) :
    ‖(-signedNode p a - signedNode p b)⁻¹‖ ≤ height n ^ 4 := by
  have hs : ‖signedNode p a ^ 2 - signedNode p b ^ 2‖⁻¹ ≤ height n ^ 2 := by
    rw [signedNode_sq,signedNode_sq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact inv_le_of_inv_le₀ (by have := height_ge_one n; nlinarith) (secSq_sep _ _ h)
  have hne : signedNode p a ^ 2 - signedNode p b ^ 2 ≠ 0 := by
    rw [signedNode_sq,signedNode_sq,Ne,sub_eq_zero,Complex.ofReal_inj]
    intro he
    have hlt : 0 < (height n ^ 2)⁻¹ := by have := zero_lt_one.trans_le (height_ge_one n); positivity
    exact (hlt.trans_le (secSq_sep _ _ h)).ne (by rw [he,sub_self,abs_zero])
  have e : (-signedNode p a - signedNode p b)⁻¹ =
      (signedNode p b - signedNode p a) / (signedNode p a ^ 2 - signedNode p b ^ 2) := by
    have he : signedNode p a ^ 2 - signedNode p b ^ 2 =
        (-signedNode p a - signedNode p b) * (signedNode p b - signedNode p a) := by ring
    rw [he] at hne ⊢
    rw [div_mul_eq_div_div_swap,div_self (right_ne_zero_of_mul hne),one_div]
  rw [e,norm_div,div_eq_mul_inv]
  have hd : ‖signedNode p b - signedNode p a‖ ≤ height n^2 := by
    have h₁ : ‖signedNode p b‖ ≤ height n := signedNode_bound _ _
    have h₂ : ‖signedNode p a‖ ≤ height n := signedNode_bound _ _
    exact (norm_sub_le _ _).trans (by nlinarith [height_ge_two a])
  exact (mul_le_mul hd hs (by positivity) (sq_nonneg _)).trans
    (le_of_eq (by ring))

namespace SpectralPoint
theorem abs_one (h : SpectralPoint p a z) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one h.root (by omega)

theorem numerator_ne (h : SpectralPoint p a z) : 1+z^2 ≠ 0 := by
  rw [h.node_eq]
  exact mul_ne_zero (by exact_mod_cast node_ne_zero p a) h.ne

theorem num_inv_le (h : SpectralPoint p a z) : ‖1+z^2‖⁻¹ ≤ height n := by
  have hn := signedNode_bound p a
  rw [signedNode,norm_div,norm_neg,Complex.norm_ofNat,div_eq_mul_inv] at hn
  rw [h.node_eq,norm_mul,h.abs_one,mul_one]
  linarith [height_ge_one n]

theorem denom_inv_le (h : SpectralPoint p a z) : ‖z^2-1‖⁻¹ ≤ height n := by
  let i := pairOf p a
  have e : (z^2-1)^2 = (((node p a ^ 2 - 4 : ℝ):ℂ))*z^2 := by
    push_cast
    linear_combination (1+z^2+(node p a:ℂ)*z) * h.node_eq
  have e' := congrArg norm e
  rw [norm_pow,norm_mul,norm_pow,h.abs_one,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,node_sq_cos] at e'
  have ht := Real.sin_sq (angle i)
  have hsin := point_sin i
  have hl : 0 < (height n)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (height_ge_one n))
  have he : ‖z^2-1‖^2 = (2*sin (angle i))^2 := by
    rw [e',abs_of_nonpos (by change 4*cos (angle i)^2 - 4 ≤ 0; nlinarith [sq_nonneg (sin (angle i))])]
    change -(4*cos (angle i)^2 - 4) = _
    nlinarith
  exact inv_le_of_inv_le₀ (zero_lt_one.trans_le (height_ge_one n))
    (by nlinarith [norm_nonneg (z^2-1)])

end SpectralPoint
end XXZ.Step60.Free
