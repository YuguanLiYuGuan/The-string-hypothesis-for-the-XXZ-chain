import XXZ.PhaseThreeImaginaryMem
import XXZ.Step37Joint

/-! Step 60, literature §4.3. When η is purely imaginary, 2 cosh η
is real. Diagonalize all commuting real symmetric coefficient matrices,
then extend the same basis to the complex algebra they generate. -/
noncomputable section
open Matrix Polynomial
namespace XXZ.Step37
open Step33

private theorem complex_joint_basis {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (hs : ∀ j, (A j).transpose = A j)
    (hc : ∀ i j, A i * A j = A j * A i) :
    ∃ v : Module.Basis ι ℂ (ι → ℂ),
      ∀ j i, ∃ μ : ℂ, (A j).map Complex.ofRealHom *ᵥ v i = μ • v i := by
  have hT : ∀ j, (Matrix.toEuclideanLin (A j)).IsSymmetric := fun j =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr (hs j))
  have hC : ∀ i j, (Matrix.toEuclideanLin (A i) : Module.End ℝ (EuclideanSpace ℝ ι)) *
      Matrix.toEuclideanLin (A j) = Matrix.toEuclideanLin (A j) * Matrix.toEuclideanLin (A i) := by
    intro i j
    rw [Module.End.mul_eq_comp,Module.End.mul_eq_comp,←Matrix.toLpLin_mul_same,
      ←Matrix.toLpLin_mul_same,hc i j]
  obtain ⟨b,β,hb⟩ := jnt_exists_basis (fun j => Matrix.toEuclideanLin (A j)) hT hC
  let U := Matrix.of fun s i => (b i).ofLp s
  let V := U.map Complex.ofRealHom
  have hV : V.transpose * V = 1 := by
    unfold V
    rw [←Matrix.transpose_map,← Matrix.map_mul]
    have hU : U.transpose * U = 1 := jnt_transpose_mul_self b
    rw [hU,Matrix.map_one _ (map_zero _) (map_one _)]
  let v := (Pi.basisFun ℂ ι).map (Matrix.toLin'OfInv hV (mul_eq_one_comm.mp hV))
  refine ⟨v,?_⟩
  intro j i
  refine ⟨β j i,?_⟩
  have hv : v i = Complex.ofRealHom ∘ (b i).ofLp := by
    unfold v
    rw [Module.Basis.map_apply,Pi.basisFun_apply]
    change V *ᵥ Pi.single i 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  have he : A j *ᵥ (b i).ofLp = β j i • (b i).ofLp := by
    have h := congrArg (fun x : EuclideanSpace ℝ ι => x.ofLp) (hb j i)
    simpa only [Matrix.ofLp_toLpLin,Matrix.toLin'_apply,WithLp.ofLp_smul] using h
  rw [hv]
  funext k
  rw [← RingHom.map_mulVec,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
  rfl

theorem fc_real_basis (n : ℕ) (x : ℝ) :
    ∃ v : Module.Basis (Word n) ℂ (Word n → ℂ),
      ∀ A ∈ fcAlgebra n x, ∀ i, ∃ μ : ℂ, A *ᵥ v i = μ • v i := by
  let A := fun j => (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℝ) x)
  have hs (j : ℕ) : (A j).transpose = A j := by
    unfold A
    rw [←Matrix.transpose_map,grm_transferCoeff_transpose]
  have hc (i j : ℕ) : A i * A j = A j * A i := by
    unfold A
    rw [←Matrix.map_mul,←Matrix.map_mul,(coeffCommute_all n i j).eq]
  obtain ⟨v,hv⟩ := complex_joint_basis A hs hc
  refine ⟨v,?_⟩
  intro B hB i
  unfold fcAlgebra at hB
  induction hB using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    have he : (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) (x:ℂ)) =
        (A j).map Complex.ofRealHom := by
      apply Matrix.ext
      intro s t
      simp [A,coe_eval₂RingHom,eval₂_eq_sum_range]
    beta_reduce
    rw [he]
    exact hv j i
  | algebraMap c =>
    exact ⟨c,by rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]⟩
  | add z w _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨p+q,by rw [add_mulVec,hp,hq,add_smul]⟩
  | mul z w _ _ h₁ h₂ =>
    obtain ⟨p,hp⟩ := h₁
    obtain ⟨q,hq⟩ := h₂
    exact ⟨q*p,by rw [← mulVec_mulVec,hq,mulVec_smul,hp,mul_smul]⟩

theorem imaginary_basis (n : ℕ) (η : ℂ) (hη : η.re = 0) (hn : Complex.sinh η ≠ 0) :
    ∃ (v : Module.Basis (Word n) ℂ (Word n → ℂ)) (τ : ℂ → Word n → ℂ),
      ∀ u i, Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u *ᵥ v i = τ u i • v i := by
  have he : 2 * Complex.cosh η = ((2 * Real.cos η.im : ℝ) : ℂ) := by
    have hh : (η.im : ℂ) * Complex.I = η := by
      simpa only [hη,Complex.ofReal_zero,zero_add] using η.re_add_im
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,←Complex.cosh_mul_I,hh]
  obtain ⟨v,hv⟩ := fc_real_basis n (2*Real.cos η.im)
  have h (u : ℂ) := fc_homogeneous_complex_mem n hn u
  simp only [he] at h
  choose τ hτ using (fun u => hv _ (h u))
  exact ⟨v,τ,hτ⟩

end XXZ.Step37
