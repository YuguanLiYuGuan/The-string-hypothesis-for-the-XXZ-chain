import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import AnnalsGibbs.ClaudeTBAPress
import AnnalsGibbs.ClaudeTBAField

/-!
Concentration of the number of particles and of the energy under the Gibbs law (14_limits.tex, first paragraph of Section 7.1).

If the scaled logarithmic moment generating function of X_L converges to a function that is differentiable at zero with the derivative m, the two
Chernoff bounds give P(|X_L/L - m| ≥ ε) ≤ 2e^{-cL}.  For the XXZ chain the moment generating function of N - L/2 is Z_L(b,z+δ)/Z_L(b,z) and that of
𝐇 is Z_L(b-δ,z)/Z_L(b,z).  So the convergence L⁻¹log Z_L → P implies N/L → 1/2 + P_z and E/L → -P_b in probability, with an exponential rate.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The Chernoff bounds -/

section Chernoff
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

theorem upper_tail {ℓ : ℕ → ℝ} (hℓ : ∀ᶠ L in atTop, 0 < ℓ L) (X : ∀ L, Ω L → ℝ)
    (hi : ∀ L δ, Integrable (fun ω => Real.exp (δ * X L ω)) (P L)) {Λ : ℝ → ℝ}
    (hΛ : ∀ δ, Tendsto (fun L => Real.log (∫ ω, Real.exp (δ * X L ω) ∂(P L)) / ℓ L) atTop (𝓝 (Λ δ))) {m : ℝ}
    (h0 : Λ 0 = 0) (hd : HasDerivAt Λ m 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, (P L).real {ω | (m + ε) * ℓ L ≤ X L ω} ≤ Real.exp (-(c * ℓ L)) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), Λ δ < δ * (m + ε/2) := by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (0:ℝ) (fun x hx => ne_of_gt hx : Ioi (0:ℝ) ⊆ {0}ᶜ))
    filter_upwards [h2.eventually (gt_mem_nhds (show m < m + ε/2 by linarith)), self_mem_nhdsWithin] with δ h3 h4
    rw [slope_def_field, h0, sub_zero, sub_zero, div_lt_iff₀ h4] at h3
    linarith
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h3
  refine ⟨δ * ε / 2, by positivity, ?_⟩
  filter_upwards [(hΛ δ).eventually (gt_mem_nhds h2), hℓ] with L h4 h5
  have h6 : 0 < ∫ ω, Real.exp (δ * X L ω) ∂(P L) := integral_exp_pos (hi L δ)
  rw [div_lt_iff₀ h5, Real.log_lt_iff_lt_exp h6] at h4
  refine (measure_ge_le_exp_mul_mgf ((m + ε) * ℓ L) hδ.le (hi L δ)).trans ?_
  have h7 : mgf (X L) (P L) δ ≤ Real.exp (δ * (m + ε/2) * ℓ L) := h4.le
  refine (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- Exponential concentration from the limit of the logarithmic moment generating function. -/
theorem concentration {ℓ : ℕ → ℝ} (hℓ : ∀ᶠ L in atTop, 0 < ℓ L) (X : ∀ L, Ω L → ℝ)
    (hi : ∀ L δ, Integrable (fun ω => Real.exp (δ * X L ω)) (P L)) {Λ : ℝ → ℝ}
    (hΛ : ∀ δ, Tendsto (fun L => Real.log (∫ ω, Real.exp (δ * X L ω) ∂(P L)) / ℓ L) atTop (𝓝 (Λ δ))) {m : ℝ}
    (hd : HasDerivAt Λ m 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop, (P L).real {ω | ε ≤ |X L ω / ℓ L - m|} ≤ 2 * Real.exp (-(c * ℓ L)) := by
  have h0 : Λ 0 = 0 := by
    refine tendsto_nhds_unique (hΛ 0) ?_
    simp
  obtain ⟨c₁, hc₁, h1⟩ := upper_tail P hℓ X hi hΛ h0 hd hε
  have hd' : HasDerivAt (fun δ => Λ (-δ)) (-m) 0 := by
    have h2 : HasDerivAt Λ m (-0) := by rwa [neg_zero]
    have h3 : HasDerivAt (fun δ => Λ (-δ)) (m * -1) 0 := HasDerivAt.comp (0:ℝ) h2 (hasDerivAt_neg (0:ℝ))
    rwa [mul_neg_one] at h3
  obtain ⟨c₂, hc₂, h2⟩ := upper_tail P hℓ (fun L ω => -X L ω) (fun L δ => by simpa using hi L (-δ)) (Λ := fun δ => Λ (-δ))
    (fun δ => by simpa using hΛ (-δ)) (by simpa using h0) hd' hε
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [h1, h2, hℓ] with L h3 h4 h5
  have h6 : {ω | ε ≤ |X L ω / ℓ L - m|} ⊆ {ω | (m + ε) * ℓ L ≤ X L ω} ∪ {ω | (-m + ε) * ℓ L ≤ -X L ω} := by
    intro ω hω
    rcases le_abs.1 (show ε ≤ |X L ω / ℓ L - m| from hω) with h | h
    · left
      have : m + ε ≤ X L ω / ℓ L := by linarith
      exact (le_div_iff₀ h5).1 this
    · right
      have : -m + ε ≤ -X L ω / ℓ L := by rw [neg_div]; linarith
      exact (le_div_iff₀ h5).1 this
  have e : ∀ c, min c₁ c₂ ≤ c → Real.exp (-(c * ℓ L)) ≤ Real.exp (-(min c₁ c₂ * ℓ L)) := fun c hc =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc h5.le))
  calc (P L).real {ω | ε ≤ |X L ω / ℓ L - m|} ≤ (P L).real ({ω | (m + ε) * ℓ L ≤ X L ω} ∪ {ω | (-m + ε) * ℓ L ≤ -X L ω}) :=
        measureReal_mono h6
    _ ≤ _ := (measureReal_union_le _ _).trans (by
        linarith [h3.trans (e c₁ (min_le_left _ _)), h4.trans (e c₂ (min_le_right _ _))])

/-- The means converge as well, by Jensen's inequality. -/
theorem mean_tendsto {ℓ : ℕ → ℝ} (hℓ : ∀ᶠ L in atTop, 0 < ℓ L) (X : ∀ L, Ω L → ℝ) (hX : ∀ L, Integrable (X L) (P L))
    (hi : ∀ L δ, Integrable (fun ω => Real.exp (δ * X L ω)) (P L)) {Λ : ℝ → ℝ}
    (hΛ : ∀ δ, Tendsto (fun L => Real.log (∫ ω, Real.exp (δ * X L ω) ∂(P L)) / ℓ L) atTop (𝓝 (Λ δ))) {m : ℝ}
    (hd : HasDerivAt Λ m 0) : Tendsto (fun L => (∫ ω, X L ω ∂(P L)) / ℓ L) atTop (𝓝 m) := by
  have h0 : Λ 0 = 0 := by
    refine tendsto_nhds_unique (hΛ 0) ?_
    simp
  have j : ∀ L δ, δ * ∫ ω, X L ω ∂(P L) ≤ Real.log (∫ ω, Real.exp (δ * X L ω) ∂(P L)) := fun L δ => by
    rw [Real.le_log_iff_exp_le (integral_exp_pos (hi L δ)), ← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
      ((hX L).const_mul δ) (hi L δ)
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hs' : ∀ δ, slope Λ 0 δ = Λ δ / δ := fun δ => by rw [slope_def_field, h0, sub_zero, sub_zero]
  rw [tendsto_order]
  constructor
  · intro a ha
    have h1 := hs.mono_left (nhdsWithin_mono (0:ℝ) (fun x hx => ne_of_lt hx : Iio (0:ℝ) ⊆ {0}ᶜ))
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h3 : δ < 0 := h3
    rw [hs', lt_div_iff_of_neg h3] at h2
    filter_upwards [(hΛ δ).eventually (gt_mem_nhds h2), hℓ] with L h4 h5
    rw [div_lt_iff₀ h5] at h4
    rw [lt_div_iff₀ h5]
    have h6 : δ * (∫ ω, X L ω ∂(P L)) < δ * (a * ℓ L) := by nlinarith [j L δ]
    exact lt_of_mul_lt_mul_of_nonpos_left h6 h3.le
  · intro a ha
    have h1 := hs.mono_left (nhdsWithin_mono (0:ℝ) (fun x hx => ne_of_gt hx : Ioi (0:ℝ) ⊆ {0}ᶜ))
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h3 : 0 < δ := h3
    rw [hs', div_lt_iff₀ h3] at h2
    filter_upwards [(hΛ δ).eventually (gt_mem_nhds h2), hℓ] with L h4 h5
    rw [div_lt_iff₀ h5] at h4
    rw [div_lt_iff₀ h5]
    have h6 : δ * (∫ ω, X L ω ∂(P L)) < δ * (a * ℓ L) := by nlinarith [j L δ]
    exact lt_of_mul_lt_mul_left h6 h3.le

end Chernoff

/-! ### Joint eigenvectors of 𝐇 and N -/

variable {n : ℕ}

/-- The number of down spins of a configuration. -/
def cnt (σ : Conf n) : ℕ := ∑ i, if σ i then 1 else 0

/-- The matrix does not change the number of down spins. -/
def Cons (A : Matrix (Conf n) (Conf n) ℂ) : Prop := ∀ σ τ, cnt σ ≠ cnt τ → A σ τ = 0

theorem Cons.add {A B : Matrix (Conf n) (Conf n) ℂ} (hA : Cons A) (hB : Cons B) : Cons (A + B) := fun σ τ h => by
  rw [Matrix.add_apply, hA σ τ h, hB σ τ h, add_zero]

theorem Cons.smul {A : Matrix (Conf n) (Conf n) ℂ} (hA : Cons A) (c : ℂ) : Cons (c • A) := fun σ τ h => by
  rw [Matrix.smul_apply, hA σ τ h, smul_zero]

theorem Cons.sum {ι : Type*} {s : Finset ι} {A : ι → Matrix (Conf n) (Conf n) ℂ} (hA : ∀ i ∈ s, Cons (A i)) : Cons (∑ i ∈ s, A i) :=
  fun σ τ h => by rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun i hi => hA i hi σ τ h

theorem cons_diag (d : Conf n → ℂ) : Cons (Matrix.diagonal d) := fun σ τ h =>
  Matrix.diagonal_apply_ne _ fun e => h (congrArg cnt e)

/-- A hop changes the spins at j and k only and exchanges them. -/
theorem cons_hop {j k : Fin n} (hjk : j ≠ k) {m m' : Matrix Bool Bool ℂ} (h1 : ∀ a b, m a b ≠ 0 → a = false ∧ b = true)
    (h2 : ∀ a b, m' a b ≠ 0 → a = true ∧ b = false) : Cons (site j m * site k m') := fun σ τ h => by
  rw [site_mul hjk]
  by_cases h3 : ∀ i, i ≠ j → i ≠ k → σ i = τ i
  · rw [ite_eq_left h3]
    by_contra h4
    obtain ⟨a1, a2⟩ := h1 _ _ (left_ne_zero_of_mul h4)
    obtain ⟨b1, b2⟩ := h2 _ _ (right_ne_zero_of_mul h4)
    refine h ?_
    unfold cnt
    rw [Fintype.sum_eq_add_sum_compl j, Fintype.sum_eq_add_sum_compl j]
    have hk : k ∈ ({j} : Finset (Fin n))ᶜ := by simpa using hjk.symm
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk, a1, a2, b1, b2]
    have e : ∑ x ∈ ({j} : Finset (Fin n))ᶜ.erase k, (if σ x then 1 else 0) = ∑ x ∈ ({j} : Finset (Fin n))ᶜ.erase k, if τ x then 1 else 0 :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hi
        rw [h3 i hi.2 hi.1]
    rw [e]; simp
  · rw [ite_eq_right h3]

theorem sp_ne (a b : Bool) (h : ((1/2 : ℂ) • (pauliX + Complex.I • pauliY)) a b ≠ 0) : a = false ∧ b = true := by
  cases a <;> cases b <;> simp [pauliX, pauliY] at h ⊢

theorem sm_ne (a b : Bool) (h : ((1/2 : ℂ) • (pauliX - Complex.I • pauliY)) a b ≠ 0) : a = true ∧ b = false := by
  cases a <;> cases b <;> simp [pauliX, pauliY] at h ⊢

theorem bond_cons (Δ φ : ℝ) {j k : Fin n} (h : j ≠ k) : Cons (bond Δ φ j k) := by
  unfold bond
  refine Cons.add (Cons.smul (Cons.add (Cons.smul (cons_hop h sp_ne sm_ne) _) (Cons.smul ?_ _)) _) (Cons.smul ?_ _)
  · have e : sm j * sp k = sp k * sm j := site_comm h _ _
    rw [e]
    exact cons_hop h.symm sp_ne sm_ne
  · rw [zz_diag]; exact cons_diag _

theorem sz_cons (j : Fin n) : Cons (sz j) := by rw [sz_diag]; exact cons_diag _

theorem num_cons (n : ℕ) : Cons (num n) := by
  unfold num
  have h := (Cons.sum (s := Finset.univ) fun (j : Fin n) _ => sz_cons j).smul (-1)
  rwa [neg_one_smul] at h

theorem num_diag (n : ℕ) : num n = Matrix.diagonal fun σ => ((((cnt σ : ℕ) : ℝ) - (n:ℝ)/2 : ℝ) : ℂ) := by
  unfold num
  ext σ τ
  rw [Matrix.neg_apply, Matrix.sum_apply]
  by_cases e : σ = τ
  · subst e
    rw [Matrix.diagonal_apply_eq]
    have h1 : ∀ j : Fin n, (sz j) σ σ = (((1/2 : ℝ) - (if σ j then 1 else 0 : ℕ) : ℝ) : ℂ) := fun j => by
      rw [sz_diag, Matrix.diagonal_apply_eq]
      cases σ j <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Complex.ofReal_sum, Finset.sum_sub_distrib, ← Complex.ofReal_neg]
    unfold cnt
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · rw [Matrix.diagonal_apply_ne _ e, Finset.sum_eq_zero fun j _ => by rw [sz_diag, Matrix.diagonal_apply_ne _ e], neg_zero]

variable (J h hL hR Δ φ : ℝ) (per : Bool)

theorem physH_cons (n : ℕ) : Cons (physH J h hL hR Δ φ per n) := by
  unfold physH
  refine Cons.add (Cons.add (Cons.smul (Cons.sum fun j _ => bond_cons Δ 0 (Fin.castSucc_lt_succ).ne) _) ?_) (Cons.smul (num_cons _) _)
  split
  · exact Cons.smul (bond_cons Δ φ (Fin.last_pos).ne') _
  · exact Cons.add (Cons.smul (sz_cons _) _) (Cons.smul (sz_cons _) _)

theorem bH_cons (n : ℕ) : Cons (bH J h hL hR Δ φ per n) := by
  unfold bH
  have h1 : physH J h hL hR Δ φ per n - (h : ℂ) • num (n+2) = physH J h hL hR Δ φ per n + (-(h:ℂ)) • num (n+2) := by
    rw [neg_smul, sub_eq_add_neg]
  rw [h1]
  exact Cons.smul (Cons.add (physH_cons J h hL hR Δ φ per n) (Cons.smul (num_cons _) _)) _

theorem bH_herm (n : ℕ) : (bH J h hL hR Δ φ per n).IsHermitian := by
  unfold bH
  have e2 : (-2 / J : ℂ) = ((-2 / J : ℝ) : ℂ) := by push_cast; rfl
  rw [e2]
  exact smul_herm _ ((physH_herm J h hL hR Δ φ per n).sub (smul_herm h (num_herm _)))

/-- An orthonormal basis of joint eigenvectors of A and N, the columns of U, with the eigenvalues E_i and M_i. -/
structure EigBasis (A : Matrix (Conf n) (Conf n) ℂ) where
  U : Matrix (Conf n) (Conf n) ℂ
  E : Conf n → ℝ
  M : Conf n → ℕ
  unit : Uᴴ * U = 1
  hE : A * U = U * Matrix.diagonal fun i => ((E i : ℝ) : ℂ)
  hM : num n * U = U * Matrix.diagonal fun i => ((((M i : ℕ) : ℝ) - (n:ℝ)/2 : ℝ) : ℂ)

/-- A Hermitian matrix that is block diagonal for a function f has an orthonormal eigenbasis whose vectors live on single fibres of f. -/
theorem exists_blocks {N ι : Type*} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι] (f : N → ι) {A : Matrix N N ℂ}
    (hA : A.IsHermitian) (hc : ∀ σ τ, f σ ≠ f τ → A σ τ = 0) : ∃ (U : Matrix N N ℂ) (l : N → ℝ), Uᴴ * U = 1 ∧
      A * U = U * Matrix.diagonal (fun i => (l i : ℂ)) ∧ ∀ σ τ, f σ ≠ f τ → U σ τ = 0 := by
  let e : (Σ i : ι, {σ : N // f σ = i}) ≃ N := Equiv.sigmaFiberEquiv f
  let AM : ∀ i : ι, Matrix {σ : N // f σ = i} {σ : N // f σ = i} ℂ := fun i => A.submatrix Subtype.val Subtype.val
  have hAM : ∀ i, (AM i).IsHermitian := fun i => hA.submatrix _
  choose V l v1 v2 v3 v4 using fun i => diag_form (hAM i)
  have hA' : A.submatrix e e = Matrix.blockDiagonal' AM := by
    ext ⟨i, σ⟩ ⟨j, τ⟩
    by_cases h : i = j
    · subst h; rw [Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      refine hc _ _ ?_
      change f σ.1 ≠ f τ.1
      rw [σ.2, τ.2]
      exact h
  have w1 : (Matrix.blockDiagonal' V)ᴴ * Matrix.blockDiagonal' V = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have : (fun k => (V k)ᴴ * V k) = 1 := funext v1
    rw [this, Matrix.blockDiagonal'_one]
  have w2 : A.submatrix e e * Matrix.blockDiagonal' V = Matrix.blockDiagonal' V *
      Matrix.blockDiagonal' (fun i => Matrix.diagonal fun x => (l i x : ℂ)) := by
    rw [hA', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    conv_lhs => rw [v3 i]
    rw [Matrix.mul_assoc, v1, Matrix.mul_one]
  rw [Matrix.blockDiagonal'_diagonal] at w2
  refine ⟨(Matrix.blockDiagonal' V).submatrix e.symm e.symm, fun σ => l (e.symm σ).1 (e.symm σ).2, ?_, ?_, fun σ τ h => ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, w1, Matrix.submatrix_one_equiv]
  · have h1 := congrArg (fun Q => Q.submatrix e.symm e.symm) w2
    beta_reduce at h1
    rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm _, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.submatrix_submatrix,
      Matrix.submatrix_diagonal_equiv, e.self_comp_symm, Matrix.submatrix_id_id] at h1
    exact h1
  · exact Matrix.blockDiagonal'_apply_ne V _ _ h

theorem cnt_lt (σ : Conf n) : cnt σ < n + 1 := by
  refine Nat.lt_succ_of_le ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
  · split <;> simp
  · simp

/-- A Hermitian matrix that conserves the number of down spins has an orthonormal basis of joint eigenvectors with N. -/
theorem exists_eigBasis {A : Matrix (Conf n) (Conf n) ℂ} (hA : A.IsHermitian) (hc : Cons A) : Nonempty (EigBasis A) := by
  obtain ⟨U, l, h1, h2, h3⟩ := exists_blocks (fun σ : Conf n => (⟨cnt σ, cnt_lt σ⟩ : Fin (n+1))) hA fun σ τ h => hc σ τ fun h' => h (Fin.ext h')
  refine ⟨⟨U, l, cnt, h1, h2, ?_⟩⟩
  rw [num_diag]
  ext σ τ
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : cnt σ = cnt τ
  · rw [h, mul_comm]
  · rw [h3 σ τ fun h' => h (congrArg Fin.val h'), zero_mul, mul_zero]

/-! ### The Gibbs law of the joint eigenvalues -/

theorem trace_exp_basis {N : Type*} [Fintype N] [DecidableEq N] {A U : Matrix N N ℂ} {l : N → ℝ} (u : Uᴴ * U = 1)
    (h : A * U = U * Matrix.diagonal fun i => (l i : ℂ)) : (NormedSpace.exp A).trace = ((∑ i, Real.exp (l i) : ℝ) : ℂ) := by
  have u2 : U * Uᴴ = 1 := mul_eq_one_comm.1 u
  have h4 : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv u
  have h5 : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse u)
  have h3 : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by rw [← h, Matrix.mul_assoc, u2, Matrix.mul_one]
  rw [h3, ← h4, Matrix.exp_conj U _ h5, h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, u, Matrix.one_mul, Matrix.exp_diagonal,
    Matrix.trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

namespace EigBasis
variable {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A)

/-- The weight e^{-bE_i + z(M_i - L/2)}. -/
def wt (b z : ℝ) (i : Conf n) : ℝ := Real.exp (-b * B.E i + z * ((B.M i : ℝ) - (n:ℝ)/2))

/-- Z = Tr e^{-bA + z(N - L/2)} = Σ_i e^{-bE_i + z(M_i - L/2)}. -/
theorem trace_eq (b z : ℝ) : (NormedSpace.exp ((-b : ℂ) • A + (z : ℂ) • num n)).trace.re = ∑ i, B.wt b z i := by
  rw [trace_exp_basis (l := fun i => -b * B.E i + z * ((B.M i : ℝ) - (n:ℝ)/2)) B.unit, Complex.ofReal_re]
  · rfl
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, B.hE, B.hM]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal]
    push_cast
    simp only [smul_eq_mul]
    ring

theorem wt_pos (b z : ℝ) (i : Conf n) : 0 < B.wt b z i := Real.exp_pos _

theorem sum_pos (b z : ℝ) : 0 < ∑ i, B.wt b z i := Finset.sum_pos (fun i _ => B.wt_pos b z i) Finset.univ_nonempty

/-- The Gibbs law on the joint eigenvectors, with the probabilities e^{-bE_i + z(M_i - L/2)}/Z. -/
def law (b z : ℝ) : Measure (Conf n) := ∑ i, ENNReal.ofReal (B.wt b z i / ∑ k, B.wt b z k) • Measure.dirac i

instance (b z : ℝ) : IsProbabilityMeasure (B.law b z) := by
  constructor
  unfold law
  rw [sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (B.wt_pos b z i).le (B.sum_pos b z).le, ← Finset.sum_div,
    div_self (B.sum_pos b z).ne', ENNReal.ofReal_one]

theorem law_integral (b z : ℝ) (f : Conf n → ℝ) : ∫ i, f i ∂(B.law b z) = (∑ i, B.wt b z i * f i) / ∑ k, B.wt b z k := by
  unfold law
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_nonneg (B.wt_pos b z i).le (B.sum_pos b z).le), smul_eq_mul]
  ring

theorem mgf_M (b z δ : ℝ) : ∫ i, Real.exp (δ * ((B.M i : ℝ) - (n:ℝ)/2)) ∂(B.law b z) = (∑ i, B.wt b (z+δ) i) / ∑ i, B.wt b z i := by
  rw [law_integral]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wt
  rw [← Real.exp_add]; congr 1; ring

theorem mgf_E (b z δ : ℝ) : ∫ i, Real.exp (δ * B.E i) ∂(B.law b z) = (∑ i, B.wt (b-δ) z i) / ∑ i, B.wt b z i := by
  rw [law_integral]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wt
  rw [← Real.exp_add]; congr 1; ring

end EigBasis

variable {J h hL hR Δ φ : ℝ} {per : Bool}

theorem Zp_eq (B : EigBasis (bH J h hL hR Δ φ per n)) (b z : ℝ) : Zp J h hL hR φ per Δ b z n = ∑ i, B.wt b z i := B.trace_eq b z

/-- **Concentration of the particle number and of the energy.**  Let L⁻¹ log Z_L(b',z') → P(b',z') for all real b', z', let P have the partial
derivatives -e in b and m in z at (b,z), and choose for every length a basis of joint eigenvectors of 𝐇 and N.  Under the Gibbs law
|N/L - (1/2 + m)| and |E/L - e| are smaller than ε outside an event of probability 2e^{-cL}, and the means of N/L and E/L converge to 1/2 + m and e. -/
theorem gibbs_concentration {P : ℝ → ℝ → ℝ} (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z)))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) {b z e m : ℝ} (hb : HasDerivAt (fun b => P b z) (-e) b)
    (hz : HasDerivAt (fun z => P b z) m z) :
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ((B n).law b z).real {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - (1/2 + m)|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ))) ∧
      ((B n).law b z).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ)))) ∧
    Tendsto (fun n => (∫ i, ((B n).M i : ℝ) ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 (1/2 + m)) ∧
    Tendsto (fun n => (∫ i, (B n).E i ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 e) := by
  have hℓ : ∀ᶠ n : ℕ in atTop, (0:ℝ) < ((n+2 : ℕ) : ℝ) := Eventually.of_forall fun n => by positivity
  have h1 : ∀ δ, Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop
      (𝓝 (P b (z+δ) - P b z)) := fun δ => by
    refine ((hP b (z+δ)).sub (hP b z)).congr fun n => ?_
    unfold freeE
    rw [(B n).mgf_M, Zp_eq (B n), Zp_eq (B n), Real.log_div ((B n).sum_pos _ _).ne' ((B n).sum_pos _ _).ne', sub_div]
  have h2 : ∀ δ, Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (B n).E i) ∂((B n).law b z)) / ((n+2 : ℕ):ℝ)) atTop
      (𝓝 (P (b-δ) z - P b z)) := fun δ => by
    refine ((hP (b-δ) z).sub (hP b z)).congr fun n => ?_
    unfold freeE
    rw [(B n).mgf_E, Zp_eq (B n), Zp_eq (B n), Real.log_div ((B n).sum_pos _ _).ne' ((B n).sum_pos _ _).ne', sub_div]
  have d1 : HasDerivAt (fun δ => P b (z+δ) - P b z) m 0 := by
    have h3 : HasDerivAt (fun z => P b z) m (z+0) := by rwa [add_zero]
    have h4 : HasDerivAt (fun δ => P b (z+δ)) (m * 1) 0 := HasDerivAt.comp (0:ℝ) h3 ((hasDerivAt_id (0:ℝ)).const_add z)
    rw [mul_one] at h4
    exact h4.sub_const _
  have d2 : HasDerivAt (fun δ => P (b-δ) z - P b z) e 0 := by
    have h3 : HasDerivAt (fun b => P b z) (-e) (b-0) := by rwa [sub_zero]
    have h4 : HasDerivAt (fun δ => P (b-δ) z) (-e * -1) 0 := HasDerivAt.comp (0:ℝ) h3 ((hasDerivAt_id (0:ℝ)).const_sub b)
    rw [mul_neg_one, neg_neg] at h4
    exact h4.sub_const _
  have e1 : ∀ (n : ℕ) (x : ℝ), (x - ((n+2 : ℕ):ℝ)/2) / ((n+2 : ℕ):ℝ) = x / ((n+2 : ℕ):ℝ) - 1/2 := fun n x => by
    have : ((n+2 : ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨fun ε hε => ?_, ?_, ?_⟩
  · obtain ⟨c₁, c1, g1⟩ := concentration (fun n => (B n).law b z) hℓ (fun n i => ((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)
      (fun n δ => Integrable.of_finite) h1 d1 hε
    obtain ⟨c₂, c2, g2⟩ := concentration (fun n => (B n).law b z) hℓ (fun n i => (B n).E i) (fun n δ => Integrable.of_finite) h2 d2 hε
    refine ⟨min c₁ c₂, lt_min c1 c2, ?_⟩
    filter_upwards [g1, g2] with n g3 g4
    have e : ∀ c, min c₁ c₂ ≤ c → 2 * Real.exp (-(c * ((n+2 : ℕ):ℝ))) ≤ 2 * Real.exp (-(min c₁ c₂ * ((n+2 : ℕ):ℝ))) := fun c hc =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity)))) (by norm_num)
    refine ⟨le_trans (le_of_eq ?_) (g3.trans (e c₁ (min_le_left _ _))), g4.trans (e c₂ (min_le_right _ _))⟩
    congr 1
    ext i
    change ε ≤ |_| ↔ ε ≤ |_|
    rw [e1, show ((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - (1/2 + m) = ((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - 1/2 - m by ring]
  · have g1 := mean_tendsto (fun n => (B n).law b z) hℓ (fun n i => ((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2)
      (fun n => Integrable.of_finite) (fun n δ => Integrable.of_finite) h1 d1
    refine (g1.const_add (1/2)).congr fun n => ?_
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul, e1]
    ring
  · exact mean_tendsto (fun n => (B n).law b z) hℓ (fun n i => (B n).E i) (fun n => Integrable.of_finite)
      (fun n δ => Integrable.of_finite) h2 d2

/-- The conclusion of `gibbs_concentration` with the limits ν of N/L and e of E/L. -/
def Concentrated (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) (b z ν e : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    ((B n).law b z).real {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ))) ∧
    ((B n).law b z).real {i | ε ≤ |(B n).E i / (n+2 : ℕ) - e|} ≤ 2 * Real.exp (-(c * (n+2 : ℕ)))) ∧
  Tendsto (fun n => (∫ i, ((B n).M i : ℝ) ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 ν) ∧
  Tendsto (fun n => (∫ i, (B n).E i ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 e)

/-- **The easy plane.**  Assume at every rational angle 0 < α ≤ 1/2 that L⁻¹ log Z_L tends to the function P of (4.27) for all b, z.  Then at
every angle 0 < α ≤ 1/2 the free energy per site tends to P, and for z ≤ 0 (all real z if α is rational) the number of down spins and the energy per
site concentrate exponentially at ν and e of the TBA solution, with convergence of the means. -/
theorem plane_thermodynamics (hJ : J ≠ 0) (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)))
    {α : ℝ} {N : ℕ∞} (h0 : 0 < α) (h1 : α ≤ 1/2) (hN : Plane.IsLen α N) {b z : ℝ} (hz : N = ⊤ → z ≤ 0)
    (B : ∀ n, EigBasis (bH J h hL hR (Real.cos (π * α)) φ per n)) :
    (∀ b z, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) ∧
      Concentrated B b z (Plane.nuE N α b z) (Plane.enE N α b z) := by
  have h2 : ∀ b z, Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := fun b z =>
    pressure_all hJ h hL hR φ per (fun α a1 a2 a3 => hr α a1 a2 a3 b z) h0 h1
  have h3 := Plane.variational hN b hz
  have h4 := gibbs_concentration h2 B h3.deriv_b h3.deriv_z
  have e : 1/2 + (Plane.nuE N α b z - 1/2) = Plane.nuE N α b z := by ring
  rw [e] at h4
  exact ⟨h2, h4⟩

/-- **Δ = 1.**  If L⁻¹ log Z_L tends to the function (4.8) of the solution of (4.2)-(4.4) for all b and z, then N/L and E/L concentrate
exponentially at ν and e of (4.6), at every z ≤ 0. -/
theorem isotropic_thermodynamics {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per 1 b z) atTop
      (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR 1 φ per n)) {b z : ℝ} (hz : z ≤ 0) :
    Concentrated B b z (densityTBA volume (holes (l z b) (T z b)) (T z b))
      (energyTBA volume (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 (holes (l z b) (T z b)) (T z b)) := by
  have h1 := gibbs_concentration hP B ((prop_4_3_isotropic hl hT).deriv_b z b) ((field_isotropic hl hT).deriv_z z hz b)
  rwa [add_sub_cancel] at h1

/-- **Δ > 1**, with the same statement on the circle. -/
theorem easyAxis_thermodynamics (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop
      (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) {b z : ℝ} (hz : z ≤ 0) :
    Concentrated B b z (densityTBA volume (holes (l z b) (T z b)) (T z b))
      (energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (holes (l z b) (T z b)) (T z b)) := by
  have h1 := gibbs_concentration hP B ((prop_4_3_easyAxis hΔ hl hT).deriv_b z b) ((field_easyAxis hΔ hl hT).deriv_z z hz b)
  rwa [add_sub_cancel] at h1

#print axioms isotropic_thermodynamics
#print axioms easyAxis_thermodynamics
#print axioms concentration
#print axioms mean_tendsto
#print axioms exists_eigBasis
#print axioms gibbs_concentration
#print axioms plane_thermodynamics
end XXZ.AnnalsGibbs.TBA.Chain
end
