import XXZ.Paper93BHS

/-! Lemma 5.4, (ctr:operator) in the zero weight space. The rectangular
matrices denote the restrictions of raising and lowering on either side
of the product, so that the intermediate words need not have zero weight.
R is the sum of squared moduli of the nonzero-site coefficients. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Paper93B.HS
open Step61.Site.Fusion.Spin.Pass
variable {ι τ γ : Type} [Fintype ι] [Fintype τ] [Fintype γ] [DecidableEq ι]

structure Operators (ι τ : Type) where
  H : Matrix ι ι ℂ
  EL : Matrix ι τ ℂ
  ER : Matrix τ ι ℂ
  FL : Matrix ι τ ℂ
  FR : Matrix τ ι ℂ
  E : Matrix τ ι ℂ

def Operators.T (A : Operators ι τ) (c : ℂ) : Matrix ι ι ℂ :=
  A.H * A.H + (1/2:ℂ) • (A.EL * A.FR + A.FL * A.ER) -
    c • A.H - c • (A.FL * A.E) - (c^2/4) • (1 : Matrix ι ι ℂ)

structure Bounds (A : Operators ι τ) (k : ℕ) (R : ℝ) : Prop where
  h : square A.H ≤ (Fintype.card ι:ℝ)*R/2
  el : square A.EL ≤ (Fintype.card ι:ℝ)*R/2
  er : square A.ER ≤ (Fintype.card ι:ℝ)*R/2
  fl : square A.FL ≤ (Fintype.card ι:ℝ)*R/2
  fr : square A.FR ≤ (Fintype.card ι:ℝ)*R/2
  e : square A.E ≤ (Fintype.card ι:ℝ)*k

variable {A : Operators ι τ} {U : Matrix ι ι ℂ} {k : ℕ} {R : ℝ}

omit [Fintype τ] [DecidableEq ι] in
theorem h_le {d b : ℝ} (hd : 0 ≤ d) (hk : 0 < k) (hr : 0 ≤ R) (hb : 0 ≤ b)
    (he : square A.H = d * ((2*k*R - b)/(4*(2*(k:ℝ)-1)))) :
    square A.H ≤ d*R/2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [he, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [div_le_div_iff₀ (by linarith : 0 < 4*(2*(k:ℝ)-1)) (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') hr]

/-- The mixed term before applying the arithmetic-geometric mean inequality. -/
theorem mixed (b : Bounds A k R) (hu : U*Uᴴ=1) (c : ℂ) :
    total U (c • (A.FL * A.E)) ≤
      ‖c‖ * Real.sqrt (((Fintype.card ι:ℝ)*R/2) * ((Fintype.card ι:ℝ)*k)) := by
  rw [scale]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ square A.FL := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  exact (product_sq hu A.FL A.E).trans (mul_le_mul b.fl b.e
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (h.trans b.fl))

theorem total_bound (b : Bounds A k R) (hk : 0 < k) (hr : 0 ≤ R) (hu : U*Uᴴ=1) (c : ℂ) :
    total U (A.T c) ≤ (Fintype.card ι:ℝ)*(2*(R+(k:ℝ)*‖c‖^2)) := by
  have h1 := product hu A.H A.H
  have h2 := product hu A.EL A.FR
  have h3 := product hu A.FL A.ER
  have h4 := product hu A.H (c • (1 : Matrix ι ι ℂ))
  have h5 := product hu A.FL (c • A.E)
  rw [Matrix.mul_smul,Matrix.mul_one,square_scale,square_one] at h4
  rw [Matrix.mul_smul,square_scale] at h5
  have h6 := mul_le_mul_of_nonneg_left b.e (sq_nonneg ‖c‖)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h7 : 0 ≤ (Fintype.card ι:ℝ)*R := by positivity
  have h8 := mul_le_mul_of_nonneg_right hk'
    (show 0 ≤ (Fintype.card ι:ℝ)*‖c‖^2 by positivity)
  have h9 : 0 ≤ (Fintype.card ι:ℝ)*‖c‖^2 := by positivity
  unfold Operators.T
  refine (sub _ _ _).trans ?_
  rw [scale U 1,total_one hu,norm_div,norm_pow,Complex.norm_ofNat]
  refine (add_le_add (sub U _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (sub U _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add U _ _) le_rfl) le_rfl) le_rfl).trans ?_
  rw [scale U (A.EL * A.FR + A.FL * A.ER),norm_div,norm_one,Complex.norm_ofNat]
  have ha := add U (A.EL * A.FR) (A.FL * A.ER)
  linarith only [b.h,b.el,b.er,b.fl,b.fr,h1,h2,h3,h4,h5,h6,h7,h8,h9,ha]

theorem eigenvalue_bound (b : Bounds A k R) (hk : 0 < k) (hr : 0 ≤ R)
    {c : ℂ} {Λ : γ → ℂ} (h : HasDiagonal (A.T c))
    (hc : (A.T c).charpoly = ∏ a, (X - C (Λ a))) :
    (∑ a, ‖Λ a‖) ≤ (Fintype.card γ:ℝ)*(2*(R+(k:ℝ)*‖c‖^2)) := by
  obtain ⟨V,hV,he,hn⟩ := by_characteristic h hc
  rw [he,hn]
  exact total_bound b hk hr hV c

end XXZ.Paper93B.HS
