import XXZ.Paper93BJCRealized
import XXZ.Paper93BGBPhysical
import XXZ.PhaseFourDetNodePolynomial

/-! Appendix A, equation (PS-lower).  In the half-filled chart the
coefficient correction in the companion vanishes by Nodes.companion_half.
The change of variable uses IsAlgClosed.eval_surjective from mathlib4
v4.36.0, Mathlib/FieldTheory/IsAlgClosed/Basic.lean, Apache-2.0.
The quantitative bound for the composed pair is GB.homogeneous_orbit. -/

noncomputable section
open Polynomial Real
namespace XXZ.Paper93B.JC
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Chart
  Step61.Auxiliary Step61.Site Step65.Orbits Step65.Orbits.Annulus

variable {n m d k : ℕ} {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem change_variable (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ) (u : ℂ) :
    (max 1 ‖(orbitLambda m d).eval u‖)^k ≤
      exp n * (max 1 ‖u‖)^(m*k) := by
  have hd : max 1 ‖(orbitLambda m d).eval u‖ ≤ (‖u‖+1)^m :=
    max_le (one_le_pow₀ (le_add_of_nonneg_left (norm_nonneg _))) ((disc hm d).upper u)
  have he : ‖u‖+1 ≤ 2 * max 1 ‖u‖ := by
    rw [two_mul]
    exact add_le_add (le_max_right _ _) (le_max_left _ _)
  have hp : (2:ℝ)^(m*k) ≤ exp n := by
    refine (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _).trans ?_
    rw [←exp_nat_mul,mul_one,exp_le_exp]
    exact_mod_cast (show m*k ≤ n by rw [Nat.mul_comm]; exact hk)
  refine (pow_le_pow_left₀ (by positivity) hd k).trans ?_
  rw [←pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he (m*k)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

theorem lower_of_orbit (hm : 0 < m) (hk : k*m ≤ n)
    (v : Param n m k 0) {c : ℝ}
    (ho : GB.OrbitBounds n m d (Chart.monic v.1) (first v.2.1)
      (companion d v) (exp (c*n))) (z : ℂ) :
    exp (-(1+c)*n) * (max 1 ‖z‖)^k ≤
      ‖(first v.2.1).eval z‖ + ‖(second ordinary v.2.1).eval z‖ := by
  have hl := disc hm d
  obtain ⟨u,hu⟩ := IsAlgClosed.eval_surjective (hl.degree.trans_ne hm.ne') z
  change (orbitLambda m d).eval u = z at hu
  have h := ho.1 u
  rw [(Centre.auxiliary_first v.2.1).natDegree_eq,eval_comp,eval_neg,eval_comp,hu,
    Nodes.companion_half hm hk,← Nodes.second_eq,eval_mul,eval_C,norm_neg,norm_mul,
    Nodes.sign_norm,one_mul] at h
  refine le_trans ?_ h
  rw [←hu]
  refine (mul_le_mul_of_nonneg_left (change_variable hm hk d u) (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←exp_add,←exp_neg]
  congr 2
  ring

/-- The same constant works for every reduced angle and every centre
preimage, including the empty pair of coefficient blocks when k = 0. -/
theorem actual_lower : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {n m d : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ},
    2 ≤ m → d.Coprime m → 0 < d → d < m → Homogeneous n m d O H A B τ →
    ∀ {R f P : Word n → ℂ[X]}, CT.Realized A τ m d R f P → CT.Attached A B m d R f P →
    ∀ (i : Word n) {k : ℕ} (x : Values k 0), centerPolynomial x = f i →
      k*m ≤ n ∧ ∀ z : ℂ, exp (-c*n)*(max 1 ‖z‖)^k ≤
        ‖(first x).eval z‖ + ‖(second ordinary x).eval z‖ := by
  obtain ⟨c,hc,ho⟩ := GB.homogeneous_orbit
  refine ⟨1+c,by positivity,?_⟩
  intro n m d O H A B τ hm hd h₀ h₁ hh R f P hr ha i k x hx
  obtain ⟨j,w,v,hb,rfl⟩ := realized_base hr ha i x hx
  have hk := hb.bound
  refine ⟨hk,?_⟩
  by_cases hn : m ≤ n
  · exact lower_of_orbit (by omega) hk v (ho hm hn hd h₀ h₁ hh j _ _ _
      (monic_degree _).1 hb.first_eq hb.second_eq)
  have hz : k = 0 := by
    by_contra! h
    exact hn ((Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero h)).trans hk)
  have hp := Centre.auxiliary_first v.2.1
  have he := eq_one_of_monic_natDegree_zero hp.monic (hp.natDegree_eq.trans hz)
  intro z
  subst k
  rw [he,eval_one,norm_one,pow_zero,mul_one]
  exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
     (neg_nonpos.mpr (by positivity)) (by positivity))).trans (le_add_of_nonneg_right (norm_nonneg _))

end XXZ.Paper93B.JC
