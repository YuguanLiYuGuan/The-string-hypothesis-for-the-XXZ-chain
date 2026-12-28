import XXZ.PhaseFourDetOrbitApplied
import XXZ.PhaseFourDetOrbitMignotte

/-! Step 63 resonance §2 (5). In the first derivative of the
centre equation, retain one factor P(ℓ) or T(ℓ) in every term.
The two cofactors have degree ≤ 2n−deg(P(λ)). -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {n m d c : ℕ} {A B : ℂ → ℂ[X]} {U V R P T F : ℂ[X]}

def ellD (m d : ℕ) (F : ℂ[X]) :=
  C (((-1:ℂ)^d*m)⁻¹) * ((1+X)*F.derivative)

def cofactor (m d : ℕ) (R U F : ℂ[X]) :=
  C (deriv (δ m) (angle d m)) *
    Step61.Limit.prodForm (cosh (angle d m)) R.natDegree R * F + W (angle d m) U R

theorem ellD_comp (hm : 0 < m) (d : ℕ) (P : ℂ[X]) :
    ellD m d (P.comp (orbitEll m d)) =
      (1+X)*orbitB m*(P.derivative.comp (orbitEll m d)) := by
  have hn : (-1:ℂ)^d*m ≠ 0 := mul_ne_zero (by simp) (by exact_mod_cast hm.ne')
  have he : C (((-1:ℂ)^d*m)⁻¹) * (C ((-1:ℂ)^d) * C (m:ℂ)) = 1 := by
    rw [←map_mul,←map_mul,inv_mul_cancel₀ hn,map_one]
  rw [ellD,derivative_comp,orbitEll,derivative_C_mul,derivative_sub,derivative_C,sub_zero,
    orbit_derivative]
  linear_combination ((1+X)*orbitB m*(P.derivative.comp
    (C ((-1:ℂ)^d) * (orbitZ m - C ((orbitZ m).eval (-1)))))) * he

theorem ellD_degree (h : F.natDegree ≤ c) (m d : ℕ) :
    (ellD m d F).natDegree ≤ c := by
  by_cases hz : F.natDegree = 0
  · simp [ellD,derivative_of_natDegree_zero hz]
  have ht : (1+X : ℂ[X]).natDegree = 1 := by
    rw [add_comm,←C_1,natDegree_X_add_C]
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  rw [ht]
  have := natDegree_derivative_lt hz
  omega

theorem ell_degree_le (h : (P.comp (orbitLambda m d)).natDegree ≤ c) :
    (P.comp (orbitEll m d)).natDegree ≤ c := by
  rw [natDegree_comp,orbitLambda,natDegree_sub_C] at h
  rwa [natDegree_comp,orbitEll,natDegree_C_mul (by simp),natDegree_sub_C]

theorem cofactor_degree (hm : 2 ≤ m) (hd : d.Coprime m) (hr : R.Monic)
    (hs : R.natDegree+c=n) (hu : U.natDegree ≤ n) (hf : F.natDegree ≤ c) :
    (cofactor m d R U F).natDegree ≤ n+R.natDegree := by
  have hp := (Step61.Limit.prod_degree (angle d m) hr rfl).2
  have hn : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    apply (Nat.add_le_add (natDegree_C_mul_le _ _) hf).trans
    omega
  exact (W_le hn U R).trans (Nat.add_le_add hu le_rfl)

theorem factor_linearW (hm : 2 ≤ m) (hd : d.Coprime m) (R P T U V : ℂ[X]) :
    linearW (angle d m) (R*T.comp (orbitLambda m d)) (R*P.comp (orbitLambda m d)) U V =
      P.comp (orbitEll m d)*W (angle d m) V R -
      T.comp (orbitEll m d)*W (angle d m) U R := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  apply positive_ext
  intro v hv
  have hn : s (v+angle d m/2)-s (v-angle d m/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
  apply mul_left_cancel₀ hn
  rw [linearW,linear_term hm' hs,W_eval]
  simp only [eval_mul,eval_comp,eval_sub,(orbit_values (angle_eq hm' d) v).1,
    (orbit_values (angle_eq hm' d) v).2]
  linear_combination -(P.eval ((orbitEll m d).eval (s v))) * W_eval (angle d m) V R v +
    T.eval ((orbitEll m d).eval (s v)) * W_eval (angle d m) U R v

theorem center_pair (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : RegularPair n m d A B)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V) :
    C (deriv (δ m) (angle d m)) * X^(2*n) =
      P.comp (orbitEll m d)*cofactor m d R V
        (P.comp (orbitEll m d)+ellD m d (T.comp (orbitEll m d))) -
      T.comp (orbitEll m d)*cofactor m d R U (ellD m d (P.comp (orbitEll m d))) := by
  have he := center_equation hm hd h ha hb hu hv
  rw [ha,hb,factor_linearW hm hd,base,wronskian,sub_comp,mul_comp,mul_comp,map_one] at he
  unfold cofactor
  rw [ellD_comp (by omega),ellD_comp (by omega)]
  linear_combination he

end XXZ.Step65.Orbits.Annulus

end

/-! Step 63 resonance §2 (5). Choose the same preimage of λ(x)
under ℓ as for the reduced row estimate. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d c N : ℕ} {P T J K : ℂ[X]} {x z a : ℂ}

def lowerConstant (c N : ℕ) (a : ℂ) (J K : ℂ[X]) :=
  3^c * (6^(c+N) * ‖a‖⁻¹) * ((coeffSum J+coeffSum K)*10^N)

theorem lambda_lower (hm : 0 < m) (he : (orbitLambda m d).eval x = z) :
    b 1 x ≤ 3*b m z := by
  have ht : b 1 x ≤ 1+‖x‖ := by
    have hh := b_pow (by decide : 0 < 1) x
    rw [pow_one] at hh
    rw [hh,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  have hb := one_b m z
  rcases le_total ‖x‖ 1 with hx|hx
  · linarith
  have hl := (disc hm d).lower hx
  rw [he] at hl
  have h := le_of_pow_le_pow_left₀ hm.ne' (b_pos m z).le (hl.trans (norm_le_power hm z))
  linarith

theorem centre_norm (hm : 2 ≤ m) (hd : d.Coprime m) (ha : a ≠ 0)
    (hj : J.natDegree ≤ N) (hk : K.natDegree ≤ N)
    (he : C a*X^(c+N) = P.comp (orbitEll m d)*J - T.comp (orbitEll m d)*K)
    (x : ℂ) :
    b 1 x^c ≤ lowerConstant c N a J K *
      (‖(P.comp (orbitLambda m d)).eval x‖+‖(T.comp (orbitLambda m d)).eval x‖) := by
  let z := (orbitLambda m d).eval x
  have hm' : 0 < m := by omega
  have hz := b_pos m z
  obtain ⟨v,hv,hy⟩ := select_point hm hd z
  have h₀ : ‖s v‖ ≤ 10*b m z := by linarith [ell_upper hm' hv]
  have h₁ : ‖a‖*‖s v‖^(c+N) ≤ ((coeffSum J+coeffSum K)*10^N)*
      (‖P.eval z‖+‖T.eval z‖)*b m z^N := by
    have ht : ‖(C a * X^(c+N)).eval (s v)‖ = ‖a‖*‖s v‖^(c+N) := by
      rw [eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow]
    rw [←ht,he,eval_sub,eval_mul,eval_mul,eval_comp,eval_comp,hv]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left (eval_shifted hj h₀) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (eval_shifted hk h₀) (norm_nonneg _))).trans
    have hpos := coeffSum_nonneg J
    have hpos' := coeffSum_nonneg K
    linarith only [show 0 ≤ ‖P.eval z‖ * (coeffSum K * 10^N * b m z^N) by positivity,
      show 0 ≤ ‖T.eval z‖ * (coeffSum J * 10^N * b m z^N) by positivity]
  rw [eval_comp,eval_comp]
  apply (pow_le_pow_left₀ (b_pos 1 x).le (lambda_lower hm' (d:=d) (z:=z) (x:=x) rfl) c).trans
  rw [mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hz N)
  rw [mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.le (ell_lower hm' hv hy) (c+N)) (by positivity : 0 ≤ (3:ℝ)^c)).trans
  rw [mul_pow]
  have hx := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 6^(c+N)*‖a‖⁻¹ by positivity)
  rw [←mul_assoc,mul_assoc (6^(c+N)) ‖a‖⁻¹,inv_mul_cancel₀ (norm_pos_iff.mpr ha).ne',
    mul_one] at hx
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (3:ℝ)^c)).trans
  exact le_of_eq (by unfold lowerConstant z;ring)

theorem pair_lower (hm : 2 ≤ m) (hd : d.Coprime m) (ha : a ≠ 0)
    (hj : J.natDegree ≤ N) (hk : K.natDegree ≤ N)
    (he : C a*X^(c+N) = P.comp (orbitEll m d)*J - T.comp (orbitEll m d)*K)
    (x : ℂ) :
    (b 1 x^c)^2 ≤ 2*(lowerConstant c N a J K)^2 *
      (‖(P.comp (orbitLambda m d)).eval x‖^2+‖(T.comp (orbitLambda m d)).eval x‖^2) := by
  apply (pow_le_pow_left₀ (pow_nonneg (b_pos 1 x).le _) (centre_norm hm hd ha hj hk he x) 2).trans
  rw [mul_pow,mul_comm 2,mul_assoc ((lowerConstant c N a J K)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (‖(P.comp (orbitLambda m d)).eval x‖-‖(T.comp (orbitLambda m d)).eval x‖)]

end XXZ.Step65.Orbits.Annulus

end

/-! Step 63 resonance §2 (5). Bounds for the two cofactors.
Evaluating the composition P(ℓ) on the unit circle via P(λ)
avoids a power of the denominator in the exponent. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart
variable {n m d c : ℕ} {P T R U F : ℂ[X]} {z : ℂ}

theorem unit_points (m d : ℕ) (hz : ‖z‖ = 1) :
    ∃ v, s v = z ∧ ‖s (v+angle d m/2)‖ ≤ 11 ∧ ‖s (v-angle d m/2)‖ ≤ 11 := by
  obtain ⟨w,hw,he⟩ := x_preimage z
  obtain ⟨v,rfl⟩ := as_exp hw
  rw [x_exp] at he
  have hb : b 1 0 = 1 := by simp [b]
  have ht : ‖s v‖ ≤ 2*b 1 0 := by rw [he,hz,hb];norm_num
  refine ⟨v,he,?_,?_⟩
  · apply (shift_upper (by simp [angle_re]) ht).trans
    rw [hb];norm_num
  rw [sub_eq_add_neg]
  apply (shift_upper (by simp [angle_re]) ht).trans
  rw [hb];norm_num

theorem ell_comp_bound (hm : 0 < m) (h : (P.comp (orbitLambda m d)).natDegree ≤ c) :
    coeffSum (P.comp (orbitEll m d)) ≤
      (c+1:ℝ)*(coeffSum (P.comp (orbitLambda m d))*11^c) := by
  apply (coeffSum_le (ell_degree_le h)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (mul_nonneg (coeffSum_nonneg _) (by positivity))
  intro z hz
  obtain ⟨v,rfl,hv,_⟩ := unit_points m d hz
  have ht := eval_disk h hv
  rwa [eval_comp,(orbit_values (angle_eq hm d) v).1,←eval_comp] at ht

theorem ellD_bound (hm : 0 < m) (hf : F.natDegree ≤ c) (d : ℕ) :
    coeffSum (ellD m d F) ≤ (c+1:ℝ)*(2*c*coeffSum F*2^c) := by
  have hf' := coeffSum_nonneg F
  apply (coeffSum_le (ellD_degree hf m d)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (by positivity)
  intro z hz
  have hd := growth_derivative (d:=0) (by decide : 0 < 1)
    (m:=c) (P:=F) (fun _ => by simpa using hf) z
  rw [pow_zero,one_mul] at hd
  rw [ellD,eval_mul,eval_C,eval_mul,eval_add,eval_one,eval_X,norm_mul,norm_inv,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast hm : (1:ℝ) ≤ m))).trans
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans
  rw [norm_one]
  exact hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (b_pos _ _).le (b_unit (by decide : 0 < 1) hz) _) (by positivity))

theorem add_bound (hp : P.natDegree ≤ c) (ht : T.natDegree ≤ c) :
    coeffSum (P+T) ≤ (c+1:ℝ)*(coeffSum P+coeffSum T) := by
  apply (coeffSum_le ((natDegree_add_le _ _).trans (max_le hp ht))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (add_nonneg (coeffSum_nonneg _) (coeffSum_nonneg _))
  intro z hz
  rw [eval_add]
  exact (norm_add_le _ _).trans (add_le_add (value_unit hz _) (value_unit hz _))

theorem prod_unit (m d : ℕ) (R : ℂ[X]) (hz : ‖z‖ = 1) :
    ‖(Step61.Limit.prodForm (cosh (angle d m)) R.natDegree R).eval z‖ ≤
      (coeffSum R*11^R.natDegree)^2 := by
  obtain ⟨v,rfl,hv,hv'⟩ := unit_points m d hz
  rw [Step61.Limit.prod_eval (argSum_eval v (angle d m)) (argProd_eval v (angle d m))
    R rfl,norm_mul,pow_two]
  exact mul_le_mul (eval_disk le_rfl hv) (eval_disk le_rfl hv')
    (norm_nonneg _) (mul_nonneg (coeffSum_nonneg _) (by positivity))

theorem cofactor_bound (hm : 2 ≤ m) (hd : d.Coprime m) (hr : R.Monic)
    (hs : R.natDegree+c=n) (hu : U.natDegree ≤ n) (hf : F.natDegree ≤ c) :
    coeffSum (cofactor m d R U F) ≤
      (n+R.natDegree+1:ℝ)*(‖deriv (δ m) (angle d m)‖*(coeffSum R*11^R.natDegree)^2*
        coeffSum F + coeffSum (W (angle d m) U R)) := by
  have hf' := coeffSum_nonneg F
  have hw := coeffSum_nonneg (W (angle d m) U R)
  apply (coeffSum_le (cofactor_degree hm hd hr hs hu hf)).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (by positivity)
  intro z hz
  rw [cofactor,eval_add,eval_mul,eval_mul,eval_C]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (prod_unit m d R hz) (norm_nonneg _))
    (value_unit hz _) (norm_nonneg _) (by positivity)) (value_unit hz _)

end XXZ.Step65.Orbits.Annulus
