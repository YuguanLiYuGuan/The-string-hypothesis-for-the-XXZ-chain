import XXZ.FcRank

/-! Specializing the actual homogeneous double row, with x = 2 cosh η.
Only positive real spectral parameters are needed in polynomial recovery. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step37
open Step33

private theorem ev_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ[X][X]) (x t : ℝ) (U : Subalgebra ℂ (Matrix ι ι ℂ))
    (hU : ∀ j, (A.map fun p => p.coeff j).map
      (eval₂RingHom (algebraMap ℚ ℂ) (x : ℂ)) ∈ U) :
    (A.map (tr_ev x t)).map Complex.ofRealHom ∈ U := by
  let d := fun p : ι × ι => (A p.1 p.2).natDegree
  let N := Finset.univ.sup d + 1
  let φ := eval₂RingHom (algebraMap ℚ ℂ) (x : ℂ)
  have hc (q : ℚ[X]) :
      Complex.ofRealHom (eval₂RingHom (algebraMap ℚ ℝ) x q) = φ q := by
    simp [φ, coe_eval₂RingHom, eval₂_eq_sum_range]
  have he : (A.map (tr_ev x t)).map Complex.ofRealHom =
      ∑ j ∈ Finset.range N, (t : ℂ)^j • (A.map fun p => p.coeff j).map φ := by
    apply Matrix.ext
    intro i k
    have hd : (A i k).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (s := Finset.univ) (f := d) (Finset.mem_univ (i,k)))
    rw [Matrix.map_apply, Matrix.map_apply, tr_ev_apply, eval₂_eq_sum_range' _ hd, map_sum,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hc, Matrix.smul_apply, Matrix.map_apply,
      Matrix.map_apply, smul_eq_mul, mul_comm]
    rfl
  rw [he]
  exact Subalgebra.sum_mem _ fun i _ => U.smul_mem (hU i) _

theorem fc_eval_mem (n : ℕ) (x t : ℝ) :
    ((transferPoly n).map (tr_ev x t)).map Complex.ofRealHom ∈ fcAlgebra n (x : ℂ) := by
  exact ev_mem (transferPoly n) x t _ fun i =>
    Algebra.subset_adjoin (Set.mem_range_self i)

theorem fc_homogeneous_mem (n : ℕ) {η u : ℝ} (hη : 0 < η) (hu : 0 < u) :
    Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u ∈
      fcAlgebra n ((2 * Real.cosh η : ℝ) : ℂ) := by
  have hs (x : ℝ) (hx : 0 < x) : Complex.sinh x ≠ 0 := by
    rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hx).ne'
  have hd := hs _ (add_pos hu hη)
  rw [Complex.ofReal_add] at hd
  have hc := pow_ne_zero (2*(2*n)) (div_ne_zero (hs η hη) hd)
  have h := fc_eval_mem n (2 * Real.cosh η) (Real.sinh u / Real.sinh (u+η))
  rw [evaluated_eq_inhomogeneous n η u hη hu] at h
  simpa only [inv_smul_smul₀ hc] using
    (fcAlgebra n ((2 * Real.cosh η : ℝ) : ℂ)).smul_mem h
      (((Complex.sinh η / Complex.sinh ((u : ℂ) + η))^(2*(2*n)))⁻¹)

end XXZ.Step37
