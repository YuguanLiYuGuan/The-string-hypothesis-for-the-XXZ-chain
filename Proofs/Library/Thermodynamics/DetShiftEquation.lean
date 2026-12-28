import XXZ.PhaseFourDetShiftScale

/-! Step 60 isotropic §2. Keep the monic quotient as a variable.
The first equation has degree < 2s and the second has degree < 2n.
Substituting y = e z into the original residual recovers the sum of
these two equations multiplied by explicit powers of e. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Det.Isotropic.Shift
open Step37.FcWronskian
variable {n m : ℕ}

def A (z : ℂ) (V R : ℂ[X]) :=
  norm (argSum (cosh z)) (argProd (cosh z)) V +
    (1+X)*diff (argSum (cosh z)) (argProd (cosh z)) R V

def G (z : ℂ) (u : ℂ[X]) := norm (scaledSum z) (scaledProd z) u

def K (z : ℂ) (u p V : ℂ[X]) :=
  (1+down (z^2))*G z (V.comp (down (z^2)))*diff (scaledSum z) (scaledProd z) p u

def upper (z : ℂ) (V R a : ℂ[X]) := A z V R - a.scaleRoots (z^2)

def lower (z : ℂ) (u p V a c : ℂ[X]) := G z u * a + K z u p V - c

variable {u p V R a c : ℂ[X]} {z : ℂ}

theorem scaled_factor (hu : u.natDegree = m) :
    (norm (argSum (cosh z)) (argProd (cosh z)) (u.scaleRoots (z^2))).comp (down (z^2)) =
      C (z^2)^(2*m)*G z u := by
  rw [norm_comp (sum_comp z) (prod_comp z),small_comp,hu,norm_scale,G]

theorem scaled_divided (hm : m ≤ n) (hu : u.natDegree = m) (hp : p.natDegree ≤ m)
    (hz : z ≠ 0) :
    (diff (argSum (cosh z)) (argProd (cosh z))
      (companion p (2*n-m+1) (z^2)) (u.scaleRoots (z^2))).comp (down (z^2)) =
        C (z^2)^(2*n)*diff (scaledSum z) (scaledProd z) p u := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hz))
  rw [diff_comp (sum_comp z) (prod_comp z),companion_comp _ (hp.trans (by omega)),
    small_comp,hu,diff_scale,show 2*n-m+1+m = 2*n+1 by omega,pow_succ]
  ring

theorem scaled_residual (hm : m ≤ n) (hu : u.natDegree = m) (hp : p.natDegree ≤ m)
    (hz : z ≠ 0) (ha : a.natDegree = 2*(n-m)) (hc : c.natDegree = 2*n)
    {x : Index n → ℂ} (hQ : Q n x = u.scaleRoots (z^2)*V)
    (hT : T n x = companion p (2*n-m+1) (z^2)*V+R*u.scaleRoots (z^2)) :
    (site n (cosh z) x - c.scaleRoots (z^2) -
      norm (argSum (cosh z)) (argProd (cosh z)) (u.scaleRoots (z^2)) *
        upper z V R a).comp (down (z^2)) =
      C (z^2)^(2*n) * lower z u p V a c := by
  rw [split _ _ _ _ _ _ _ hQ hT,upper,A]
  simp only [sub_comp,add_comp,mul_comp,one_comp,X_comp]
  rw [scaled_factor hu,scaled_divided hm hu hp hz,small_comp,small_comp,ha,hc,
    norm_comp (sum_comp z) (prod_comp z) V]
  have eq : C (z^2)^(2*m)*C (z^2)^(2*(n-m)) = C (z^2)^(2*n) := by
    rw [←pow_add,show 2*m+2*(n-m) = 2*n by omega]
  unfold lower K G
  linear_combination a*norm (scaledSum z) (scaledProd z) u*eq

theorem to_site (hm : m ≤ n) (hu : u.natDegree = m) (hp : p.natDegree ≤ m)
    (hz : z ≠ 0) (ha : a.natDegree = 2*(n-m)) (hc : c.natDegree = 2*n)
    {x : Index n → ℂ} (hQ : Q n x = u.scaleRoots (z^2)*V)
    (hT : T n x = companion p (2*n-m+1) (z^2)*V+R*u.scaleRoots (z^2))
    (hlarge : upper z V R a = 0) (hsmall : lower z u p V a c = 0) :
    site n (cosh z) x = c.scaleRoots (z^2) := by
  have he := scaled_residual hm hu hp hz ha hc hQ hT
  rw [hlarge,hsmall,mul_zero,mul_zero,sub_zero] at he
  apply Polynomial.funext
  intro y
  have hh := congrArg (fun f : ℂ[X] => f.eval (y/z^2)) he
  simp only [eval_comp,down,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ (pow_ne_zero 2 hz),
    eval_sub,eval_zero] at hh
  exact sub_eq_zero.mp hh

theorem large_at_zero (ha : a.Monic) :
    upper 0 V R a = Large.output V R - X^a.natDegree := by
  rw [upper,A,cosh_zero,large_output,zero_pow (by decide : (2:ℕ) ≠ 0),scaleRoots_zero,
    ha.leadingCoeff,one_smul]

theorem norm_const (s t : ℂ[X]) (v : ℂ) : norm s t (C v) = C (v^2) := by
  simp only [norm,atRoot_C,map_pow]
  ring

theorem diff_constMul (s t P U : ℂ[X]) (v : ℂ) :
    diff s t (C v * P) U = C v * diff s t P U := by
  simp only [diff,map_mul,atRoot_C,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem small_at_zero (F : ℂ[X]) :
    lower 0 u p V (diff Rational.s Rational.t F 1) c =
      diff Rational.s Rational.t (F*u + C (V.eval 0^2)*p) u - c := by
  have h : V.comp (down (0^2)) = C (V.eval 0) := by
    rw [down,zero_pow (by decide : (2:ℕ) ≠ 0),map_zero,zero_mul,←C_0,comp_C]
  have hh : diff Rational.s Rational.t (F*u) u =
      diff Rational.s Rational.t F 1 * norm Rational.s Rational.t u := by
    simpa only [one_mul] using diff_mul Rational.s Rational.t 1 u F
  rw [lower,K,h,G,G,sum_zero,prod_zero,norm_const,diff_add,hh,diff_constMul,down,
    zero_pow (by decide : (2:ℕ) ≠ 0),map_zero,zero_mul]
  ring

open Step61.Auxiliary in
theorem full_eq {m b : ℕ} (x : Idx m b → ℂ) :
    full 0 Rational.K x =
      X * diff Rational.s Rational.t (second (diag Rational.K) x) (first x) := by
  apply Polynomial.funext
  intro y
  by_cases hy : y = 0
  · rw [hy,←coeff_zero_eq_eval_zero,Rational.constant_zero,eval_mul,eval_X,zero_mul]
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
  have hs : Rational.s.eval y = (u+1/2)^2+(u-1/2)^2 := by rw [←hu];simp [Rational.s];ring
  have ht : Rational.t.eval y = (u+1/2)^2*(u-1/2)^2 := by rw [←hu];simp [Rational.t];ring
  have hn : (u+1/2)^2-(u-1/2)^2 ≠ 0 := by
    rw [show (u+1/2)^2-(u-1/2)^2 = 2*u by ring]
    exact mul_ne_zero two_ne_zero fun h => hy (by rw [←hu,h];norm_num)
  apply mul_left_cancel₀ hn
  rw [Rational.full_eval hs ht,eval_mul,eval_X,mul_left_comm,eval_diff _ _ _ _ hs ht]

end XXZ.Step65.Det.Isotropic.Shift
