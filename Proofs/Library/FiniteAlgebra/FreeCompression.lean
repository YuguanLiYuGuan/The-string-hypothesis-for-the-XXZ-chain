import XXZ.PhaseThreeMain
import XXZ.PhaseThreeDirectFree

/-! Step 60, free point §4 and values §2. At any real X, use the
specialized saturated order to choose a frame. Its characters separate
the frame vectors. Differentiating the commutation relations then
diagonalizes the first derivatives inside a block of equal values.
No separation at first order is claimed by this argument. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step60.Direct
open Step33 Step34 Step36 Step37 Step61.Fixed

variable {n : ℕ}

def slope (x : ℝ) (P : Matrix (Word n) (Word n) ℚ[X]) : Mat n :=
  P.map fun p => eval₂RingHom (algebraMap ℚ ℝ) x (derivative p)

def opSlope (n : ℕ) (x : ℝ) (j : ℕ) : Mat n := slope x (transferCoeff n j)

theorem slope_mul (x : ℝ) (P Q : Matrix (Word n) (Word n) ℚ[X]) :
    slope x (P * Q) =
      slope x P * Q.map (eval₂RingHom (algebraMap ℚ ℝ) x) +
      P.map (eval₂RingHom (algebraMap ℚ ℝ) x) * slope x Q := by
  apply Matrix.ext
  intro i j
  simp only [slope,Matrix.map_apply,Matrix.add_apply,Matrix.mul_apply,map_sum,
    derivative_mul,map_add,map_mul,Finset.sum_add_distrib]

private theorem differentiate_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U B A D E : Matrix ι ι ℝ) (a b : ι → ℝ)
    (hA : A.transpose = A) (hB : B.transpose = B)
    (hAU : A*U = U*diagonal a) (hBU : B*U = U*diagonal b)
    (he : D*B + A*E = E*A + B*D)
    {i k : ι} (ha : a i = a k) (hb : b i ≠ b k) :
    (U.transpose * D * U) i k = 0 := by
  have hUA : U.transpose * A = diagonal a * U.transpose := by
    have h := congrArg Matrix.transpose hAU
    rwa [transpose_mul,transpose_mul,hA,diagonal_transpose] at h
  have hUB : U.transpose * B = diagonal b * U.transpose := by
    have h := congrArg Matrix.transpose hBU
    rwa [transpose_mul,transpose_mul,hB,diagonal_transpose] at h
  have h : (U.transpose*D*U)*diagonal b + diagonal a*(U.transpose*E*U) =
      (U.transpose*E*U)*diagonal a + diagonal b*(U.transpose*D*U) := by
    calc
      _ = U.transpose * (D*B+A*E) * U := by
        rw [mul_add, add_mul, Matrix.mul_assoc (U.transpose*D) U, ← hBU,
          ← Matrix.mul_assoc (diagonal a) _ U, ← Matrix.mul_assoc (diagonal a) U.transpose,
          ← hUA]
        simp only [Matrix.mul_assoc]
      _ = U.transpose * (E*A+B*D) * U := by rw [he]
      _ = _ := by
        rw [mul_add, add_mul, Matrix.mul_assoc (U.transpose*E) U, ← hAU,
          ← Matrix.mul_assoc (diagonal b) _ U, ← Matrix.mul_assoc (diagonal b) U.transpose,
          ← hUB]
        simp only [Matrix.mul_assoc]
  have q := congrArg (fun M => M i k) h
  simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,ha] at q
  apply (mul_eq_zero.mp (show (b i-b k)*(U.transpose*D*U) i k = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hb)
  linarith

def SaturatedFrame (x : ℝ) (U : Mat n) : Prop :=
  ∃ b : Word n → Word n → ℝ, (Matrix.of b).det ≠ 0 ∧
    ∀ j, (rb_basis n (fullRank_all n) j).val.map (eval₂RingHom (algebraMap ℚ ℝ) x) * U =
      U * diagonal (b j)

/-- The eigenbasis is independent of the transfer coefficient index.
For a given index j even equality of the j-th eigenvalues alone
suffices for the off-diagonal derivative entry to vanish. -/
theorem saturated_frame (n : ℕ) (x : ℝ) :
    ∃ (U : Mat n) (β γ : ℕ → Word n → ℝ), U.transpose * U = 1 ∧ SaturatedFrame x U ∧
      (∀ j, opCoeff n x j * U = U * diagonal (β j)) ∧
      ∀ j i k, β j i = β j k →
        (U.transpose * opSlope n x j * U) i k = diagonal (γ j) i k := by
  let a := rb_basis n (fullRank_all n)
  let φ := eval₂RingHom (algebraMap ℚ ℝ) x
  let B := fun j => (a j).val.map φ
  have hs (j) : (B j).transpose = B j := by
    unfold B
    rw [← Matrix.transpose_map,order_transpose n (coeffCommute_all n) (a j).property]
  have hc (i j) : B i * B j = B j * B i := by
    unfold B
    rw [← Matrix.map_mul,← Matrix.map_mul,order_commute n (coeffCommute_all n)
      (a i).property (a j).property]
  have hg : traceGram B ≠ 0 := by
    unfold B
    rw [traceGram_map]
    exact Arithmetic.traceGram_real_ne (order n) (grm_saturated (jointAlgebra n))
      a (grm_order_transpose n (coeffCommute_all n)) φ
  obtain ⟨U,b,hU,hU',hBU,hB⟩ := jnt_exists_joint_orthogonal_full B hs hc
  have hdet := obs_det_frame_ne_zero B U b hU hB hg
  have hsep := fun i k (hne : i ≠ k) => obs_separate b hdet hne
  have hA (j i) : opCoeff n x j * B i = B i * opCoeff n x j := by
    unfold B opCoeff φ
    rw [← Matrix.map_mul, ← Matrix.map_mul, order_commute n (coeffCommute_all n)
      (transferCoeff_mem_order n j) (a i).property]
  choose β hβ using fun j => obs_commutant_diagonal B hs U b hU' hBU hsep _ (hA j)
  refine ⟨U,β,fun j i => (U.transpose * opSlope n x j * U) i i,hU,⟨b,hdet,hBU⟩,hβ,?_⟩
  intro j i k he
  by_cases hik : i = k
  · subst k
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ hik]
  obtain ⟨l,hl⟩ := hsep _ _ hik
  have hs' : (opCoeff n x j).transpose = opCoeff n x j := by
    unfold opCoeff
    rw [← Matrix.transpose_map,grm_transferCoeff_transpose]
  apply differentiate_commute U (B l) (opCoeff n x j) (opSlope n x j) (slope x (a l).val)
    (β j) (b l) hs' (hs l) (hβ j) (hBU l) _ he hl
  have h := congrArg (slope x) (order_commute n (coeffCommute_all n)
    (transferCoeff_mem_order n j) (a l).property)
  rwa [slope_mul,slope_mul] at h

theorem compressed_frame (n : ℕ) (x : ℝ) :
    ∃ (U : Mat n) (β γ : ℕ → Word n → ℝ), U.transpose * U = 1 ∧
      (∀ j, opCoeff n x j * U = U * diagonal (β j)) ∧
      ∀ j i k, β j i = β j k →
        (U.transpose * opSlope n x j * U) i k = diagonal (γ j) i k := by
  obtain ⟨U,β,γ,hU,-,hβ,hγ⟩ := saturated_frame n x
  exact ⟨U,β,γ,hU,hβ,hγ⟩

/-- Label the joint frame at X = 0 by the Slater words. The labels
may be permuted within each set of equal singly occupied modes. -/
theorem saturated_free_frame (p : Pairing n) :
    ∃ (U : Mat n) (σ : Equiv.Perm (Word n)) (γ : ℕ → Word n → ℝ),
      U.transpose * U = 1 ∧ SaturatedFrame 0 U ∧
      (∀ j, opCoeff n 0 j * U =
        U * diagonal (fun i => (freeEigen p (σ i)).coeff j)) ∧
      (∀ w i, ((slaterMatrix p).transpose * U) w i ≠ 0 →
        singles p w = singles p (σ i)) ∧
      ∀ j i k, singles p (σ i) = singles p (σ k) →
        (U.transpose * opSlope n 0 j * U) i k = diagonal (γ j) i k := by
  obtain ⟨U,β,γ,hU,hS,hβ,hγ⟩ := saturated_frame n 0
  let V := slaterMatrix p
  have hv : V.transpose * V = 1 := slater_orthogonal p
  have hv' : V * V.transpose = 1 := mul_eq_one_comm.mp hv
  have hdet : (V.transpose * U).det ≠ 0 := by
    have h : (V.transpose*U).transpose * (V.transpose*U) = 1 := by
      rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc V,hv',one_mul,hU]
    have e := congrArg Matrix.det h
    rw [det_mul,det_one] at e
    exact right_ne_zero_of_mul (ne_zero_of_eq_one e)
  obtain ⟨σ,hσ⟩ := obs_exists_perm _ hdet
  have he (j w i) (h : (V.transpose * U) w i ≠ 0) :
      (freeEigen p w).coeff j = β j i :=
    obs_eigenvalue_eq V _ U hv hv' _ (β j) (opCoeff_slater p j) (hβ j) w i h
  have e (j i) : (freeEigen p (σ i)).coeff j = β j i := he j _ _ (hσ i)
  refine ⟨U,σ,γ,hU,hS,?_,?_,?_⟩
  · intro j
    simp only [e,hβ]
  · intro w i h
    apply (eigen_iff _ _ _).mp
    ext j
    rw [he j w i h,e]
  · intro j i k h
    apply hγ
    rw [←e,←e, (eigen_iff p _ _).mpr h]

theorem compressed_free_frame (p : Pairing n) :
    ∃ (U : Mat n) (σ : Equiv.Perm (Word n)) (γ : ℕ → Word n → ℝ),
      U.transpose * U = 1 ∧
      (∀ j, opCoeff n 0 j * U =
        U * diagonal (fun i => (freeEigen p (σ i)).coeff j)) ∧
      (∀ w i, ((slaterMatrix p).transpose * U) w i ≠ 0 →
        singles p w = singles p (σ i)) ∧
      ∀ j i k, singles p (σ i) = singles p (σ k) →
        (U.transpose * opSlope n 0 j * U) i k = diagonal (γ j) i k := by
  obtain ⟨U,σ,γ,hU,-,hβ,hs,hγ⟩ := saturated_free_frame p
  exact ⟨U,σ,γ,hU,hβ,hs,hγ⟩

end XXZ.Step60.Direct
