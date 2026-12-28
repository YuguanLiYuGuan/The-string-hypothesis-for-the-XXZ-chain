import XXZ.PhaseThreeFreeLeading
import XXZ.PhaseThreeFreeCompression
import XXZ.PhaseThreeFreeRoots

/-! Step 60, free point §5. Polynomial lifts of rank-one projectors.
The invertible table used here is that of a saturated order basis.
We use neither invertibility for the directly specialized coefficient
algebra nor distinct first derivatives. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed Direct

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V M : Matrix ι ι ℂ}

def unitAt (i : ι) : Matrix ι ι ℂ := diagonal (Pi.single i 1)

def proj (V : Matrix ι ι ℂ) (i : ι) := V * unitAt i * V.transpose

theorem proj_action (i : ι) (b : ι → ℂ) (h : M * V = V * diagonal b) :
    M * proj V i = b i • proj V i := by
  have e : diagonal b * unitAt i = b i • unitAt i := by
    rw [unitAt,diagonal_mul_diagonal,←diagonal_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [proj,←Matrix.mul_assoc,←Matrix.mul_assoc,h,Matrix.mul_assoc V,e,
    Matrix.mul_smul,Matrix.smul_mul]

theorem proj_idem (hV : V.transpose * V = 1) (i : ι) : IsIdempotentElem (proj V i) := by
  have e : unitAt i * unitAt i = unitAt i := by
    rw [unitAt,diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  unfold IsIdempotentElem proj
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ V.transpose V,hV,mul_one,
    Matrix.mul_assoc V,e]

theorem proj_trace (hV : V.transpose * V = 1) (i : ι) : (proj V i).trace = 1 := by
  rw [proj,trace_mul_comm,←Matrix.mul_assoc,hV,one_mul,unitAt,trace_diagonal]
  simp [Pi.single_apply]

theorem proj_sum (hV : V.transpose * V = 1) : (∑ i, proj V i) = 1 := by
  have he : ∑ i : ι, unitAt i = 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [Matrix.sum_apply,unitAt,Pi.single_apply]
    · simp [Matrix.sum_apply,unitAt,h]
  unfold proj
  rw [←Matrix.sum_mul,←Matrix.mul_sum,he,mul_one,mul_eq_one_comm.mpr hV]

theorem proj_compress (i : ι) (M : Matrix ι ι ℂ) :
    proj V i * M * proj V i = (V.transpose * M * V) i i • proj V i := by
  have e (A : Matrix ι ι ℂ) : unitAt i * A * unitAt i = A i i • unitAt i := by
    apply Matrix.ext
    intro j k
    rw [unitAt,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k; simp
    · subst j; simp [hk,Ne.symm hk]
    · subst k; simp [hj]
    · by_cases hjk : j = k
      · subst k; simp [hj]
      · simp [hjk,hk,hj]
  rw [proj,←Matrix.smul_mul,←Matrix.mul_smul,←e]
  simp only [Matrix.mul_assoc]

end Frame

variable {n : ℕ} {U : Mat n} {p : Pairing n}

def toComplex (U : Mat n) : Matrix (Word n) (Word n) ℂ := U.map Complex.ofRealHom

theorem orthog_complex (h : U.transpose * U = 1) :
    (toComplex U).transpose * toComplex U = 1 := by
  rw [toComplex,←Matrix.transpose_map,←Matrix.map_mul,h,
    Matrix.map_one _ (map_zero _) (map_one _)]

private theorem complex_action {M : Mat n} {b : Word n → ℝ} (h : M*U = U*diagonal b) :
    toComplex M * toComplex U = toComplex U * diagonal (fun i => (b i:ℂ)) := by
  unfold toComplex
  rw [←Matrix.map_mul,h,Matrix.map_mul]
  have he : (diagonal b).map Complex.ofRealHom = diagonal (fun i => (b i:ℂ)) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  rw [he]

def complexPoly (M : Matrix (Word n) (Word n) ℚ[X]) :=
  M.map (mapRingHom (algebraMap ℚ ℂ))

theorem ev_complexPoly (M : Matrix (Word n) (Word n) ℚ[X]) :
    ev (complexPoly M) = toComplex (M.map (eval₂RingHom (algebraMap ℚ ℝ) 0)) := by
  apply Matrix.ext
  intro i j
  rw [ev_apply,complexPoly,toComplex,Matrix.map_apply,Matrix.map_apply,Matrix.map_apply]
  change ((M i j).map (algebraMap ℚ ℂ)).eval 0 =
    Complex.ofRealHom ((M i j).eval₂ (algebraMap ℚ ℝ) 0)
  rw [←coeff_zero_eq_eval_zero,coeff_map,eval₂_eq_eval_map,←coeff_zero_eq_eval_zero,coeff_map]
  exact DFunLike.congr_fun
    (show algebraMap ℚ ℂ = Complex.ofRealHom.comp (algebraMap ℚ ℝ) from Subsingleton.elim _ _) _

theorem coeff_proj (σ : Equiv.Perm (Word n))
    (ha : ∀ j, opCoeff n 0 j * U = U * diagonal (fun i => (freeEigen p (σ i)).coeff j))
    (i : Word n) (j : ℕ) :
    ev (complexPoly (transferCoeff n j)) * proj (toComplex U) i =
      (eigenC p (σ i)).coeff j • proj (toComplex U) i := by
  rw [ev_complexPoly,eigenC,coeff_map]
  exact proj_action i _ (complex_action (ha j))

theorem ev_smul (a : ℂ[X]) (M : Matrix (Word n) (Word n) ℂ[X]) :
    ev (a • M) = a.eval 0 • ev M := by
  apply Matrix.ext
  intro i j
  rw [ev_apply,Matrix.smul_apply,smul_eq_mul,eval_mul,Matrix.smul_apply,smul_eq_mul,ev_apply]

/-- The spectral projectors at zero have commuting polynomial lifts.
Only linear combinations of the saturated basis are used here. -/
theorem lift_proj (hU : U.transpose * U = 1) (hs : SaturatedFrame 0 U) :
    ∃ P : Word n → Matrix (Word n) (Word n) ℂ[X],
      (∀ i, ev (P i) = proj (toComplex U) i) ∧
      ∀ i j, Commute (P i) (complexPoly (transferCoeff n j)) := by
  obtain ⟨b,hdet,hb⟩ := hs
  let a := rb_basis n (fullRank_all n)
  let W := Matrix.of b
  let D := fun j => complexPoly (a j).val
  let P := fun i => ∑ j, C (W⁻¹ i j : ℂ) • D j
  have hW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdet)
  have hV := orthog_complex hU
  have hE (i j) : ev (D j) * proj (toComplex U) i = (b j i : ℂ) • proj (toComplex U) i := by
    unfold D
    rw [ev_complexPoly]
    exact proj_action i _ (complex_action (hb j))
  refine ⟨P,?_,?_⟩
  · intro i
    have e (k) : ev (P i) * proj (toComplex U) k =
        ((W⁻¹ * W) i k : ℂ) • proj (toComplex U) k := by
      unfold P
      rw [map_sum,Matrix.sum_mul,Matrix.mul_apply,Complex.ofReal_sum,Finset.sum_smul]
      refine sum_congr rfl fun j _ => ?_
      rw [ev_smul,eval_C,Matrix.smul_mul,hE,smul_smul,Complex.ofReal_mul]
      rfl
    rw [←mul_one (ev (P i)),←proj_sum hV,Matrix.mul_sum]
    simp [e,hW,Matrix.one_apply,ite_smul]
  · intro i j
    show P i * _ = _ * P i
    unfold P
    rw [Matrix.sum_mul,Matrix.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul]
    unfold D complexPoly
    rw [←Matrix.map_mul,←Matrix.map_mul,order_commute n (coeffCommute_all n)
      (a k).property (transferCoeff_mem_order n j)]

end XXZ.Step60.Free
