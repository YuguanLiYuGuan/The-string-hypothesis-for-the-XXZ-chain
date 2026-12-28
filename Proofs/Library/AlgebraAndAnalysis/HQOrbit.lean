import XXZ.Paper93BHQFar

/-! A nonvanishing estimate for the actual trace in the homogeneous case.
The normalization is the same at each point of a fibre. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Paper93B.HQ
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step65.Orbits.Annulus

variable {n m d k : ℕ} {R f : ℂ[X]} {v z : ℂ}

theorem denominator_eval (m d k : ℕ) (R : ℂ[X]) (v : ℂ) :
    (denominator m d k R).eval (s v) =
      R.eval (s (v+angle d m/2)) * R.eval (s (v-angle d m/2)) *
      ((s v+1) * ((m:ℂ)⁻¹ * (derivative (orbitZ m)).eval (s v))) *
      ((orbitLambda m 0).eval (s v))^(2*k-1) := by
  rw [denominator,eval_mul,eval_mul,Step61.Limit.prod_eval (argSum_eval v (angle d m))
    (argProd_eval v (angle d m)) _ rfl,headPoly,eval_mul,eval_add,eval_X,eval_C,
    eval_mul,eval_C,eval_pow]

theorem denominator_safe (h : (denominator m d k R).eval (s v) ≠ 0) :
    Safe R (angle d m) v := by
  rw [denominator_eval] at h
  have h' := left_ne_zero_of_mul h
  have h'' := left_ne_zero_of_mul h'
  rw [Safe,add_comm]
  exact ⟨left_ne_zero_of_mul (right_ne_zero_of_mul h'),left_ne_zero_of_mul h'',
    right_ne_zero_of_mul h''⟩

theorem avg_normalized (hm : 0 < m) (d k n : ℕ) (R : ℂ[X]) (v : ℂ) :
    (m:ℂ)/((orbitLambda m 0).eval (s v))^(2*k-1) *
        avg m (angle d m) v (X^(2*n)) R =
    ∑ j : Fin m, let u := v+(j.val:ℂ)*angle d m
      (s u)^(2*n)/(denominator m d k R).eval (s u) := by
  rw [avg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [denominator_eval,eval_pow,eval_X,orbitLambda,eval_sub,eval_sub,
    orbitZ_shift (angle_eq hm d)]
  simp only [eval_C,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem positive_preimage (hm : 2 ≤ m) (hd : d.Coprime m)
    (hz : (2:ℝ)^m < ‖z‖) :
    ∃ v : ℂ, 0 < v.re ∧ (orbitEll m d).eval (s v) = z := by
  obtain ⟨v,hv,_⟩ := select_point hm hd z
  rcases lt_trichotomy 0 v.re with h|h|h
  · exact ⟨v,h,hv⟩
  · have hu := (disc (by omega : 0 < m) 0).upper (s v)
    rw [←ell_norm m d,hv] at hu
    have he : ‖s v‖ ≤ 1 := by
      rw [s,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (imaginary_hyp h.symm).1
    exact (hz.not_ge (hu.trans (pow_le_pow_left₀ (by positivity) (by linarith) _))).elim
  · refine ⟨-v,by simpa using h,?_⟩
    simpa only [s,sinh_neg,neg_sq] using hv

theorem orbit_root (hn : 1 ≤ n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : R.Monic) (hdeg : R.natDegree + k*m = n)
    {B : ℝ} (hb : 0 ≤ B) (hR : ∀ r, R.IsRoot r → ‖r‖ ≤ B)
    (ht : TraceAt m d (X^(2*n)) R f) (hf : f.Monic) (hf' : f.natDegree = 2*k)
    (hz : f.IsRoot z) :
    ‖z‖ ≤ (4*(2*(n:ℝ))*(headRadius m + (2+4*B)) + 1)^m := by
  by_cases hk : k = 0
  · have he : f = 1 := by
      apply hf.degree_le_zero_iff_eq_one.mp
      rw [degree_eq_natDegree hf.ne_zero,hf',hk]
      simp
    simp [IsRoot,he] at hz
  have hm' : 0 < m := by omega
  let K := headRadius m + (2+4*B)
  let L := 4*(2*(n:ℝ))*K
  have hK : 1 ≤ K := by unfold K; linarith [head_one m]
  have hL : 1 ≤ L := by
    have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold L
    nlinarith
  by_contra! h
  change (L+1)^m < ‖z‖ at h
  obtain ⟨v,hv,he⟩ := positive_preimage hm hd
    ((pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ L+1 by linarith) m).trans_lt h)
  have hh : (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1) := by
    intro e
    simp [orbitEll,e] at he
    rw [←he,norm_zero] at h
    exact h.not_ge (by positivity)
  let u (j : Fin m) := v+(j.val:ℂ)*angle d m
  let D := denominator m d k R
  obtain ⟨hD,hD'⟩ := denominator_degree hm' (Nat.pos_of_ne_zero hk) hr hdeg d
  have estimates (j : Fin m) :
      D.eval (s (u j)) ≠ 0 ∧ 0 < ((s (u j))^(2*n)/D.eval (s (u j))).re := by
    have hu : L < ‖s (u j)‖ := by
      have ha := (disc hm' 0).upper (s (u j))
      rw [←ell_norm m d,show (orbitEll m d).eval (s (u j)) = z from
        (shifted_ell (angle_eq hm' d) v j.val).trans he] at ha
      by_contra! hl
      exact h.not_ge (ha.trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
    have hb' : 4*(D.natDegree:ℝ)*K < ‖s (u j)‖ := by
      rw [show D.natDegree = 2*n from hD',Nat.cast_mul,Nat.cast_ofNat]
      exact hu
    have h' := outside hD hK (fun _ hy => denominator_roots hm' hb hR hy) hb'
    rw [hD'] at h'
    exact h'
  have havg := ht v hv hh (fun j => denominator_safe (estimates j).1)
  rw [he,show f.eval z = 0 from hz] at havg
  have hzero := (mul_eq_zero.mp havg).resolve_left (sub_ne_zero.mpr hh)
  have hsum := avg_normalized hm' d k n R v
  rw [hzero,mul_zero] at hsum
  have hpos : 0 < (∑ j : Fin m, (s (u j))^(2*n)/D.eval (s (u j))).re := by
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun j _ => (estimates j).2) ⟨⟨0,hm'⟩,Finset.mem_univ _⟩
  exact hpos.ne' (congrArg Complex.re hsum.symm)

end XXZ.Paper93B.HQ
