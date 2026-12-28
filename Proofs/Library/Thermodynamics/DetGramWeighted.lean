import XXZ.PhaseFourDetGramWeights

/-! Step70_det §4.2. Bounds depending on the center x rather than
the endpoints of the chosen compact interval. The generic weight g
may be specialized to 1+x+max(−log |x|,0). -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a d h : ℕ} {A : ℝ}

/-- Apply an unscaled evaluation to one coefficient, divide by C(y)
and then mix the two rows associated to the same center. -/
theorem mix_bound (e : OrderPairs p a d) (γ : Fin p → ℂ) (g : Fin d → ℝ)
    (hγ : ∀ i, ‖γ i‖ ≤ 1)
    (he : ∀ i, g (e (.inl (.inl i)))=g (e (.inl (.inr i))))
    (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ ≤ g i) (j : Fin d) :
    ‖(mix e γ *ᵥ x) j‖ ≤ 2*g j := by
  obtain ⟨ha,hb,hc⟩ := mix_action e γ x
  obtain ⟨(i|i)|i,rfl⟩ := e.surjective j
  · rw [ha,norm_mul,two_mul]
    have hi := hx (e (.inl (.inl i)))
    exact (mul_le_of_le_one_left (norm_nonneg _) (hγ i)).trans
      (hi.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hi)))
  · rw [hb,two_mul,←he]
    apply (norm_sub_le _ _).trans
    apply add_le_add (hx _)
    rw [he]
    exact hx _
  rw [hc,two_mul]
  apply (hx _).trans
  exact le_add_of_nonneg_right ((norm_nonneg _).trans (hx _))

theorem normalized_cost (y : Fin (2*q) → ℂ) (n b : ℕ) (hn : n=q+b)
    (i : Fin (2*q)) (j : Fin (2*q) ⊕ Fin (2*b)) {K : ℝ} (hK : 1 ≤ K)
    (hy : ‖y i‖ ≤ K) (hz : ‖(y i)⁻¹‖ ≤ K) :
    ‖(normalize (fun k => ((X:ℂ[X])^(2*n)).eval (y k)) * evaluate y (2*b)) i j‖ ≤
      (K^n)^4 := by
  rw [normalize,diagonal_mul,norm_mul,eval_pow,eval_X,←neg_inv,norm_neg,←inv_pow,norm_pow]
  have hv : ‖evaluate y (2*b) i j‖ ≤ K^(2*n) := by
    have hh (k : ℕ) (hk : k ≤ 2*n) : ‖y i ^ k‖ ≤ K^(2*n) := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hy _).trans (pow_le_pow_right₀ hK hk)
    rcases j with j|j
    · rw [evaluate,fromCols_apply_inl,vandermonde_apply]
      exact hh j.val (by omega)
    exact hh (2*q+j.val) (by omega)
  have h₀ := zero_le_one.trans hK
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hv
    (norm_nonneg _) (by positivity)).trans
  rw [←pow_add,←pow_mul,show 2*n+2*n=n*4 by omega]

namespace Window
variable {w : Window n q b p a} {g : Fin q → ℝ}

/-- x lists the centers. g is any common upper bound on 1, x and
−log x, constant on the two rows mixed together. -/
structure Weights (w : Window n q b p a) (g : Fin q → ℝ) (A : ℝ) : Prop where
  npos : 1 ≤ n
  floor : 66 ≤ A
  imag : w.η.re=0
  injective : Function.Injective w.root
  one : ∀ i, 1 ≤ g i
  center : ∀ i, ∃ x : ℝ, 0 < x ∧ x/4 ≤ (w.v i).re ∧ (w.v i).re ≤ x ∧
    x ≤ g i ∧ -Real.log x ≤ g i
  selected : omittedSum w.root ≤ (A-1)*n
  outside : omittedSum w.r ≤ (A-1)*n
  denominator : ∀ i, ‖(Volume.denominator w.root i)⁻¹‖ ≤ Real.exp (A*n)
  degree : w.T.degree < n
  coeff : ∀ j, ‖w.T.coeff j‖ ≤ Real.exp (A*n)
  pairSmall : ∀ i, ‖w.γ i‖ ≤ 1
  pairSame : ∀ i, g (w.enum (w.pairs (.inl (.inl i)))).1 =
    g (w.enum (w.pairs (.inl (.inr i)))).1

def basePrice (A : ℝ) (g : Fin q → ℝ) (i : Fin q) := Real.exp (A*g i)

namespace Weights
variable (s : w.Weights g A)
include s

theorem base_large (i : Fin q) : 2 ≤ basePrice A g i := by
  have h : 1 ≤ A*g i := one_le_mul_of_one_le_of_one_le (by linarith only [s.floor]) (s.one i)
  unfold basePrice
  linarith only [h,Real.add_one_le_exp (A*g i)]

theorem base_one (i : Fin q) : 1 ≤ basePrice A g i :=
  le_trans (by norm_num) (s.base_large i)

theorem n_le (i : Fin q) : (n:ℝ) ≤ basePrice A g i ^ n := by
  have h : 1 ≤ A*g i := one_le_mul_of_one_le_of_one_le (by linarith only [s.floor]) (s.one i)
  unfold basePrice
  rw [←Real.exp_nat_mul]
  linarith only [Real.add_one_le_exp (n*(A*g i)),
    le_mul_of_one_le_right (Nat.cast_nonneg n) h]

theorem constant (i : Fin q) : Real.exp (A*n) ≤ basePrice A g i^n := by
  rw [basePrice,←Real.exp_nat_mul,Real.exp_le_exp]
  have h : 0 ≤ A*n := mul_nonneg (by linarith only [s.floor]) (Nat.cast_nonneg _)
  exact (le_mul_of_one_le_right h (s.one i)).trans_eq (by ring)

theorem base_upper (i : Fin q) : Real.exp (2*(w.v i).re) ≤ basePrice A g i := by
  obtain ⟨x,_,_,h₁,h₂,_⟩ := s.center i
  rw [basePrice,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (show (0:ℝ) ≤ 2 by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [s.floor]) (by linarith only [s.one i]))

theorem variable_bound (i : Fin q) {u : ℂ} (hu : u.re=(w.v i).re) :
    ‖base u‖ ≤ basePrice A g i ∧ ‖(base u)⁻¹‖ ≤ basePrice A g i := by
  obtain ⟨x,hx,h₀,_,_,hl⟩ := s.center i
  rw [←hu] at h₀
  have hlow : 0 < x/4 := by positivity
  rw [base,norm_pow,←inv_pow,norm_pow]
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) (hyperbolic (hlow.le.trans h₀)).2.1 _).trans
    rw [hu,sq,←Real.exp_add,←two_mul]
    exact s.base_upper i
  apply (pow_le_pow_left₀ (norm_nonneg _) (inverse_sinh hlow h₀) _).trans
  rw [show (2/(x/4))^2 = 64*(x⁻¹)^2 by ring,show x⁻¹=Real.exp (-Real.log x) by rw [Real.exp_neg,Real.exp_log hx],
    sq,←Real.exp_add,basePrice]
  apply (mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ Real.exp 64 by
    linarith only [Real.add_one_le_exp 64]) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [hl,s.one i,mul_le_mul_of_nonneg_right s.floor (show 0 ≤ g i by
    linarith only [s.one i])]

theorem speed_bound (i : Fin q) : ‖w.speed i‖ ≤ basePrice A g i^n := by
  obtain ⟨x,hx,h₀,_⟩ := s.center i
  have hh : (2*w.v i).re=2*(w.v i).re := by simp
  rw [speed,norm_div,Complex.norm_ofNat]
  apply le_trans (b:=basePrice A g i)
  · apply (div_le_self (norm_nonneg _) (show (1:ℝ) ≤ 2 by norm_num)).trans
    apply (hyperbolic (z:=2*w.v i) (by linarith only [hh,h₀,hx])).2.1.trans
    rw [hh]
    exact s.base_upper i
  exact le_self_pow₀ (s.base_one i) (Nat.ne_of_gt s.npos)

end Weights
end Window
end XXZ.Step70.Volume
