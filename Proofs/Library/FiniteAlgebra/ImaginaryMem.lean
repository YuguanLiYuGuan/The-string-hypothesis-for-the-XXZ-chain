import XXZ.FcSpectral
import XXZ.BetheTransferContinuity

/-! Step 60, literature §4.3. The zero-shift double row belongs to
the algebra of the specialized coefficients for every complex
spectral parameter. At a pole of the change of variable use the
closedness of this finite-dimensional subspace. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology
namespace XXZ.Step37
open Step33

private theorem complex_eval_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ[X][X]) (x t : ℂ) (U : Subalgebra ℂ (Matrix ι ι ℂ))
    (h : ∀ j, (A.map fun q => q.coeff j).map (eval₂RingHom (algebraMap ℚ ℂ) x) ∈ U) :
    A.map (tr_ev x t) ∈ U := by
  let d := fun p : ι × ι => (A p.1 p.2).natDegree
  let N := Finset.univ.sup d + 1
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  have he : A.map (tr_ev x t) =
      ∑ j ∈ Finset.range N, t^j • (A.map fun q => q.coeff j).map φ := by
    apply Matrix.ext
    intro i k
    have hd : (A i k).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (s := Finset.univ) (f := d) (Finset.mem_univ (i,k)))
    rw [Matrix.map_apply, tr_ev_apply, eval₂_eq_sum_range' _ hd, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply,Matrix.map_apply,Matrix.map_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Subalgebra.sum_mem _ fun i _ => U.smul_mem (h i) _

theorem fc_complex_eval_mem (n : ℕ) (x t : ℂ) :
    (transferPoly n).map (tr_ev x t) ∈ fcAlgebra n x :=
  complex_eval_sum (transferPoly n) x t _ fun i =>
    Algebra.subset_adjoin (Set.mem_range_self i)

private theorem complex_weight_identity (η u : ℂ) (hd : Complex.sinh (u+η) ≠ 0) :
    (Complex.sinh η / Complex.sinh (u+η))^2 =
      1 - 2 * Complex.cosh η * (Complex.sinh u / Complex.sinh (u+η)) +
        (Complex.sinh u / Complex.sinh (u+η))^2 := by
  field_simp
  rw [Complex.sinh_add]
  linear_combination (Complex.sinh u)^2 * Complex.cosh_sq_sub_sinh_sq η -
    (Complex.sinh η)^2 * Complex.cosh_sq_sub_sinh_sq u

private theorem homogeneous_mem_regular (n : ℕ) {η u : ℂ} (hn : Complex.sinh η ≠ 0)
    (hd : Complex.sinh (u+η) ≠ 0) :
    Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u ∈ fcAlgebra n (2*Complex.cosh η) := by
  have h := fc_complex_eval_mem n (2*Complex.cosh η) (Complex.sinh u / Complex.sinh (u+η))
  have ha : Complex.sinh η / Complex.sinh (u+η) *
      (Complex.sinh (u+η) / Complex.sinh η) = 1 := by field_simp
  have hb : Complex.sinh η / Complex.sinh (u+η) *
      (Complex.sinh u / Complex.sinh η) = Complex.sinh u / Complex.sinh (u+η) := by field_simp
  have he : (transferPoly n).map (tr_ev (2*Complex.cosh η) (Complex.sinh u / Complex.sinh (u+η))) =
      (Complex.sinh η / Complex.sinh (u+η))^(2*(2*n)) •
        Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u := by
    rw [tr_transferPoly_ev _ _ _ (complex_weight_identity η u hd),
      ← transfer_eq_inhomogeneous, ← transfer_scale, ha, hb, mul_one]
  rw [he] at h
  have hc := pow_ne_zero (2*(2*n)) (div_ne_zero hn hd)
  simpa only [inv_smul_smul₀ hc] using (fcAlgebra n (2*Complex.cosh η)).smul_mem h
    (((Complex.sinh η / Complex.sinh (u+η))^(2*(2*n)))⁻¹)

theorem fc_homogeneous_complex_mem (n : ℕ) {η : ℂ} (hn : Complex.sinh η ≠ 0) (u : ℂ) :
    Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u ∈ fcAlgebra n (2*Complex.cosh η) := by
  by_cases hd : Complex.sinh (u+η) = 0
  · have hc : Complex.cosh (u+η) ≠ 0 := by
      intro h
      have he := Complex.cosh_sq_sub_sinh_sq (u+η)
      simp [h,hd] at he
    have ht : Tendsto (fun t : ℝ => u + (t:ℂ)) (𝓝[>] 0) (𝓝 u) := by
      have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h.const_add u
    have hlim := Bethe.inhomogeneousSectorTransfer_tendsto_sites (2*n) n η
      (δ := fun _ => 0) (δ₀ := 0) (fun _ => tendsto_const_nhds) ht
    apply (fcAlgebra n (2*Complex.cosh η)).toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht'
    apply homogeneous_mem_regular n hn
    change 0 < t at ht'
    rw [add_right_comm,Complex.sinh_add,hd,zero_mul,zero_add,←Complex.ofReal_sinh]
    exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht').ne')
  exact homogeneous_mem_regular n hn hd

end XXZ.Step37
