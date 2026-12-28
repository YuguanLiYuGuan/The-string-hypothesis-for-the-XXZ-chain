import XXZ.PhaseThreeAway
import XXZ.Step37Observe
import XXZ.Step37RealBasis

/-! Step 61 fixed, §5. Evaluate the actual saturated order of step 37 at
X = 1. Every polynomial in the directly specialized coefficient matrices
commutes with this order. Its joint frame therefore diagonalizes all those
polynomials and the physical Hamiltonian at Δ = 1/2. -/

noncomputable section
open Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

def orderAtOne (a : order n) : Mat n :=
  (a.val.map realMap).map (Polynomial.eval (1 : ℝ))

def directAtOne (n : ℕ) : Subalgebra ℝ (Mat n) :=
  Algebra.adjoin ℝ (Set.range fun j =>
    orderAtOne (n := n) ⟨transferCoeff n j, transferCoeff_mem_order n j⟩)

theorem orderAtOne_commute (a b : order n) :
    orderAtOne a * orderAtOne b = orderAtOne b * orderAtOne a := by
  unfold orderAtOne
  rw [← deg_map_mul, ← deg_map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    order_commute n (coeffCommute_all n) a.property b.property]

theorem directAtOne_commute {T : Mat n} (hT : T ∈ directAtOne n) (a : order n) :
    T * orderAtOne a = orderAtOne a * T := by
  symm
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hT ?_
  rintro _ ⟨j, rfl⟩
  exact orderAtOne_commute a _

theorem orderAtOne_symm (a : order n) : (orderAtOne a)ᵀ = orderAtOne a := by
  unfold orderAtOne
  rw [← Matrix.transpose_map, ← Matrix.transpose_map,
    order_transpose n (coeffCommute_all n) a.property]

theorem orderAtOne_chain (hn : 1 ≤ n) (a : order n) :
    (hopping n + (1/2:ℝ) • W n) * orderAtOne a =
      orderAtOne a * (hopping n + (1/2:ℝ) • W n) := by
  have hh : hopping n + (1/2:ℝ) • W n =
      (1/2:ℝ) • (realH n).map (Polynomial.eval (1:ℝ)) := by
    rw [realH, deg_eval_H]
    ext i j
    simp [W, hopping_eq_hopQ, rb_realK_apply]
    ring
  unfold orderAtOne
  rw [hh, Matrix.smul_mul, Matrix.mul_smul, ← deg_map_mul, ← deg_map_mul,
    rb_commute_realH n hn (coeffCommute_all n) a.property]

/-- The nonzero determinant separates all D joint eigenlines even when
the Hamiltonian itself has repeated eigenvalues. -/
theorem orderAtOne_frame (hn : 1 ≤ n) (a : Word n → order n)
    (hg : traceGram (fun j => orderAtOne (a j)) ≠ 0) :
    ∃ (U : Mat n) (β : Word n → Word n → ℝ) (E : Word n → ℝ),
      Uᵀ * U = 1 ∧
      (∀ j, orderAtOne (a j) = U * diagonal (β j) * Uᵀ) ∧
      (∀ j, (hopping n + (1/2:ℝ) • W n) *ᵥ Uᵀ j = E j • Uᵀ j) ∧
      ∀ T ∈ directAtOne n, ∃ d, T = U * diagonal d * Uᵀ := by
  let A (j : Word n) := orderAtOne (a j)
  have hs (j : Word n) : (A j)ᵀ = A j := orderAtOne_symm _
  obtain ⟨U, β, hU, hU', hdiag, he⟩ := jnt_exists_joint_orthogonal_full A hs
    (fun i j => orderAtOne_commute (a i) (a j))
  have hdet := obs_det_frame_ne_zero A U β hU he hg
  have h := obs_commutant_diagonal A hs U β hU' hdiag
    (fun _ _ hne => obs_separate β hdet hne)
  obtain ⟨E, hE⟩ := h (hopping n + (1/2:ℝ) • W n) (fun j => orderAtOne_chain hn (a j))
  refine ⟨U, β, E, hU, he, ?_, ?_⟩
  · intro j
    ext s
    change ((hopping n + (1/2:ℝ) • W n) * U) s j = E j * U s j
    rw [hE, mul_diagonal, mul_comm (U s j) (E j)]
  · intro T hT
    obtain ⟨d, hd⟩ := h T (fun j => directAtOne_commute hT (a j))
    exact ⟨d, by rw [← hd, Matrix.mul_assoc, hU', Matrix.mul_one]⟩

end XXZ.Step61.Fixed
