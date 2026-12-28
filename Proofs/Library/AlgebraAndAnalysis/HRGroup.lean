import XXZ.Paper93BHRZero

/-! The Euclidean bounds for h, dE and its inverse control all five
terms of Proposition 3.7 for a group with no complete string. -/
noncomputable section
open Real
namespace XXZ.Paper93B.HR
open Step33 Step34 Step37 Step61.Site Step61.Limit Step65.Orbits.Rational Step65.Orbits.Nodes

/-- The vector on the left consists of the M coefficients of h = H mod R.
The two inequalities for each bijection are operator bounds in both directions. -/
def groupEstimates (a : Shape) (x : Point a.n) (K : ℝ) : Prop :=
  ∃ U : ℝ, 0 ≤ U ∧ length₂ (a.pr x ∘ Sum.inr) + 4*U ≤ K ∧
    Function.Bijective (a.dE x) ∧ Function.Bijective (a.dΦ x) ∧
    (∀ t, length₂ (a.dE x t) ≤ U * length₂ t) ∧
    (∀ t, length₂ t ≤ U * length₂ (a.dE x t)) ∧
    (∀ t, length₂ (a.dΦ x t) ≤ U * length₂ t) ∧
    (∀ t, length₂ t ≤ U * length₂ (a.dΦ x t))

theorem frame_zero (f : Frame) (hk : f.k = 0)
    (x : Point f.n) (hx : f.shape.Φ x = 0) (he : f.shape.pr x = f.chosen)
    {K : ℝ} (hh : f.euclideanEstimates K) :
    groupEstimates f.shape x (2*K) := by
  obtain ⟨U,hU,hl,_,hf,hi⟩ := hh
  have hu : f.shape.dE x = f.dResidual :=
    congrArg (fderiv ℂ f.residual) he
  rw [← hu] at hf hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := zero_derivatives f.shape hk x hx hf hi
  refine ⟨U,hU,?_,h₁,h₂,hf,hi,h₃,h₄⟩
  rw [he,f.chosen_eq]
  change length₂ f.residueVector + 4*U ≤ 2*K
  have hpos : 0 ≤ length₂ f.residueVector := Real.sqrt_nonneg _
  linarith

theorem double_exp {n : ℕ} {C : ℝ} (hn : 1 ≤ n) :
    2*exp (C*n*log (2*n)) ≤ exp ((2+C)*n*log (2*n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1/2 ≤ log (2*n) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith))
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hp : 2 ≤ exp (2*n*log (2*n)) := le_trans
    (by nlinarith [mul_le_mul hn' hl (by norm_num) (by positivity)]) (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq ?_
  rw [←exp_add,add_mul (2:ℝ) C,add_mul]

theorem actual_zero {s p : ℕ} (hs : 2 ≤ s) (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {O : Mat n} {H : ℂ → FcMat n}
      {A B : Word n → ℂ → Polynomial ℂ} {τ : Word n → ℂ → ℂ → ℂ},
      s ≤ n → Homogeneous n s p O H A B τ → ∀ i : Word n,
      ∃ f : Frame, f.n=n ∧ f.m=s ∧ f.d=p ∧ f.A=A i ∧ f.B=B i ∧
        ∃ x : Point f.n, f.shape.Φ x = 0 ∧ f.shape.pr x = f.chosen ∧
          (f.k = 0 → groupEstimates f.shape x (exp (C*n*log (2*n)))) := by
  obtain ⟨C,hC,h⟩ := GB.group_residual hs hp h₀ h₁
  refine ⟨2+C,by positivity,?_⟩
  intro n O H A B τ hn hh i
  obtain ⟨f,hf,hm,hd,hA,hB,_,he⟩ := h hn hh i
  obtain ⟨x,hx,_,_,hu⟩ := f.site_exists
  refine ⟨f,hf,hm,hd,hA,hB,x,hx,hu,?_⟩
  intro hk
  obtain ⟨U,hU,hk',hrest⟩ := frame_zero f hk x hx hu he
  exact ⟨U,hU,hk'.trans (double_exp (by omega)),hrest⟩

end XXZ.Paper93B.HR
