import XXZ.PhaseThreeFreeVacuum

/-! Step 60, free point §1 and §6. The spectral point corresponding to
a signed mode and the simple vacuum zero there. The lemmas allow either
reciprocal root, as well as switching to the opposite mode. -/
noncomputable section
open Polynomial
namespace XXZ.Step60.Free
open Step33 Step34 Step34.Modes Step37
variable {n : ℕ} {p : Pairing n} {a : Fin (2*n)} {z : ℂ}

def point (p : Pairing n) (a : Fin (2*n)) : ℂ :=
  Complex.exp ((phase (2*n+1) (number p a) : ℂ) * Complex.I)

structure SpectralPoint (p : Pairing n) (a : Fin (2*n)) (z : ℂ) : Prop where
  root : z ^ (2*(2*n+1)) = 1
  node_eq : 1 + z^2 = (node p a : ℂ) * z

theorem point_spec (p : Pairing n) (a : Fin (2*n)) : SpectralPoint p a (point p a) := by
  constructor
  · unfold point
    rw [← Complex.exp_nat_mul]
    refine Eq.trans ?_ (Complex.exp_nat_mul_two_pi_mul_I (number p a))
    congr 1
    unfold phase
    push_cast
    have h : 2*(n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
    field_simp
  · have h : point p a ≠ 0 := Complex.exp_ne_zero _
    rw [node,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.cos,
      neg_mul, Complex.exp_neg]
    change 1 + point p a^2 = 2 * ((point p a + (point p a)⁻¹)/2) * point p a
    field_simp
    ring

def vacuumC (n : ℕ) : ℂ[X] := (vacuum n).map Complex.ofRealHom
def vacuumSlope (n : ℕ) (z : ℂ) := 4*(2*(n:ℂ)+1)/(z*(z^2-1))

namespace SpectralPoint

theorem neg (h : SpectralPoint p a z) : SpectralPoint p (partner p a) (-z) := by
  constructor
  · rw [pow_mul,neg_sq,←pow_mul,h.root]
  · rw [node_partner,Complex.ofReal_neg,neg_mul_neg,neg_sq,h.node_eq]

theorem ne (h : SpectralPoint p a z) : z ≠ 0 := by
  intro e
  have := h.node_eq
  simp [e] at this

theorem sq_ne (h : SpectralPoint p a z) : z^2 ≠ 1 := by
  intro e
  have he : (node p a : ℂ)^2 = 4 := by
    rw [← mul_one ((node p a : ℂ)^2), ← e, ←mul_pow, ←h.node_eq,e]
    norm_num
  have he' : node p a ^ 2 = 4 := by exact_mod_cast he
  nlinarith [sq_abs (node p a),node_abs_lt p a, abs_nonneg (node p a)]

theorem denom_ne (h : SpectralPoint p a z) : z^2-1 ≠ 0 := sub_ne_zero.mpr h.sq_ne

private theorem factor (n : ℕ) :
    vacuumC n * (X^2-1) = C 2 * (X^(2*(2*n+1))-1) := by
  have e := congrArg (Polynomial.map Complex.ofRealHom) (vacuum_factor n)
  simpa only [vacuumC,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,map_C,map_X,
    Complex.ofRealHom_eq_coe,Complex.ofReal_ofNat,pow_mul] using e

theorem vac_zero (h : SpectralPoint p a z) : (vacuumC n).eval z = 0 := by
  have e := congrArg (eval z) (factor n)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,h.root,
    sub_self,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right h.denom_ne

theorem vac_slope (h : SpectralPoint p a z) :
    (derivative (vacuumC n)).eval z = vacuumSlope n z := by
  have e := congrArg (fun P => (derivative P).eval z) (factor n)
  simp only [derivative_mul, _root_.map_sub, derivative_X_pow, derivative_one, derivative_C,
    eval_add,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one,
    h.vac_zero,zero_mul,add_zero,zero_add,sub_zero] at e
  rw [vacuumSlope,eq_div_iff (mul_ne_zero h.ne h.denom_ne),mul_left_comm,
    e,show 2*(2*n+1)-1 = 4*n+1 by omega]
  have hpow : z^(4*n+1)*z=1 := by
    rw [←pow_succ,show 4*n+1+1 = 2*(2*n+1) by omega,h.root]
  push_cast
  linear_combination 4*(2*(n:ℂ)+1) * hpow

theorem vac_slope_ne (h : SpectralPoint p a z) : vacuumSlope n z ≠ 0 := by
  have hn : 2*(n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
  exact div_ne_zero (mul_ne_zero (by norm_num) hn) (mul_ne_zero h.ne h.denom_ne)

end SpectralPoint
end XXZ.Step60.Free
