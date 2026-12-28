import XXZ.PhaseFourDetFixedResidual
import XXZ.PhaseFourDetOrbitPairBound

/-!
The first term of the group equation in Proposition 3.7.
On the unit circle the orbit polynomial has norm at most 2^m.
For a polynomial of degree k the resulting factor is at most 2^n
as soon as k*m ≤ n. The same estimate applies to site variations
in Appendix A, alg_bounds.tex, lines 655–658.
-/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.HR
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary
  Step65.Orbits.Annulus Step65.Orbits.Rational

variable {n m d k : ℕ} {R F : ℂ[X]}

theorem ell_product (hm : 0 < m) (hk : k * m ≤ n)
    (hr : R.natDegree ≤ n) (hf : F.natDegree ≤ k) (j : ℕ) :
    ‖(normPoly (angle d m) R * F.comp (orbitEll m d)).coeff j‖ ≤
      (coeffSum R * 11^n)^2 * (coeffSum F * 2^n) := by
  have hR := coeffSum_nonneg R
  have hF := coeffSum_nonneg F
  apply (coeff_euclidean _ _).trans
  apply euclidean_le (by positivity)
  intro z hz
  rw [eval_mul, norm_mul, eval_comp]
  refine mul_le_mul ((prod_unit m d R hz).trans ?_) ?_ (norm_nonneg _) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hr) hR) _
  have hL : ‖(orbitEll m d).eval z‖ ≤ 2^m := by
    rw [ell_norm]
    simpa only [hz, one_add_one_eq_two] using (disc hm 0).upper z
  refine (eval_growth hf (one_le_pow₀ (by norm_num)) hL).trans ?_
  rw [← pow_mul, Nat.mul_comm m k]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) hF

/-- In coefficient coordinates a variation uses the lower polynomial of
degree strictly less than 2k. Its coefficient sum is linear in the size
of that variation, including when k = 0. -/
theorem trim_ell_product (hm : 0 < m) (hk : k * m ≤ n)
    (hr : R.natDegree ≤ n) (v : Values k 0) :
    ‖trim n (normPoly (angle d m) R * (basePoly k v).comp (orbitEll m d))‖ ≤
      (coeffSum R * 11^(2*n))^2 * ((((2*k:ℕ):ℝ)+1) * ‖v‖ * 2^(2*n)) := by
  have hf := natDegree_le_of_degree_le (base_degree v).le
  have hc : coeffSum (basePoly k v) ≤ (((2*k:ℕ):ℝ)+1) * ‖v‖ := by
    apply sum_of_coeff hf
    intro i
    rw [base_coeff]
    split
    · exact norm_le_pi_norm _ _
    rw [norm_zero]
    exact norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hkm : 2*k*m ≤ 2*n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hk
  exact (ell_product (d := d) hm hkm (hr.trans (by omega)) hf (baseIndex n i).val).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))

end XXZ.Paper93B.HR
