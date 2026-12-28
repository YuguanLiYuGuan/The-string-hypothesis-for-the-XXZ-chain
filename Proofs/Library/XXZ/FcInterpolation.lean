import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-! Polynomial interpolation in the two independent spectral parameters
and then in x. See §6.1 of the review of the finite-chain degree proof. -/
noncomputable section
open Polynomial
namespace XXZ.Step37

theorem fc_infinite_t {η : ℝ} (he : 0 < η) :
    Set.Infinite ((fun u : ℝ => Real.sinh u / Real.sinh (u+η)) '' Set.Ioi 0) := by
  apply (Set.Ioi_infinite (0:ℝ)).image
  intro u hu v hv h
  have h' := (div_eq_div_iff (Real.sinh_pos_iff.mpr (add_pos hu he)).ne'
    (Real.sinh_pos_iff.mpr (add_pos hv he)).ne').mp h
  rw [Real.sinh_add, Real.sinh_add] at h'
  have hz : Real.sinh (u-v) * Real.sinh η = 0 := by
    rw [Real.sinh_sub]
    linear_combination h'
  exact sub_eq_zero.mp (Real.sinh_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (Real.sinh_pos_iff.mpr he).ne'))

theorem fc_infinite_x :
    Set.Infinite ((fun η : ℝ => 2 * Real.cosh η) '' Set.Ioi 0) := by
  apply (Set.Ioi_infinite (0:ℝ)).image
  intro u hu v hv h
  exact Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr (Set.mem_Ioi.mp hu).le)
    (Set.mem_Ici.mpr (Set.mem_Ioi.mp hv).le) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)

variable {ι : Type*} [Fintype ι] {T : Set ℝ}

theorem fc_coeff_commute (A : Matrix ι ι ℝ[X]) (B : Matrix ι ι ℝ)
    (hT : Set.Infinite T) (h : ∀ t ∈ T, Commute (A.map (evalRingHom t)) B)
    (j : ℕ) : Commute (A.map (fun p => p.coeff j)) B := by
  have hc : A * B.map C = B.map C * A := by
    apply Matrix.ext
    intro a b
    apply eq_of_infinite_eval_eq
    apply hT.mono
    intro t ht
    have e : (B.map C).map (evalRingHom t) = B := by
      ext i k
      simp only [Matrix.map_apply, coe_evalRingHom, eval_C]
    have q : (A * B.map C).map (evalRingHom t) = (B.map C * A).map (evalRingHom t) := by
      rw [Matrix.map_mul, Matrix.map_mul, e, (h t ht).eq]
    exact congrArg (fun M => M a b) q
  show _ * _ = _ * _
  apply Matrix.ext
  intro a b
  have q := congrArg (fun M : Matrix ι ι ℝ[X] => (M a b).coeff j) hc
  simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C, coeff_C_mul] at q
  exact q

theorem fc_coefficients (A : Matrix ι ι ℝ[X]) (hT : Set.Infinite T)
    (h : ∀ t ∈ T, ∀ u ∈ T, Commute (A.map (evalRingHom t)) (A.map (evalRingHom u)))
    (i j : ℕ) : Commute (A.map (fun p => p.coeff i)) (A.map (fun p => p.coeff j)) := by
  apply fc_coeff_commute A _ hT _ i
  intro t ht
  exact (fc_coeff_commute A _ hT (fun u hu => h u hu t ht) j).symm

theorem fc_x_commute (A B : Matrix ι ι ℚ[X]) (hT : Set.Infinite T)
    (h : ∀ x ∈ T, Commute (A.map (eval₂RingHom (algebraMap ℚ ℝ) x))
      (B.map (eval₂RingHom (algebraMap ℚ ℝ) x))) : Commute A B := by
  show _ * _ = _ * _
  apply Matrix.ext
  intro a b
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply eq_of_infinite_eval_eq
  apply hT.mono
  intro x hx
  have q : (A * B).map (eval₂RingHom (algebraMap ℚ ℝ) x) =
      (B * A).map (eval₂RingHom (algebraMap ℚ ℝ) x) := by
    rw [Matrix.map_mul,Matrix.map_mul,(h x hx).eq]
  simp only [Set.mem_ofPred_eq,eval_map]
  exact congrArg (fun M => M a b) q

end XXZ.Step37
