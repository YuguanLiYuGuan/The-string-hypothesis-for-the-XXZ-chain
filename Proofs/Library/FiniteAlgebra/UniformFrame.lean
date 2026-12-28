import XXZ.PhaseThreeUniformInput
import XXZ.PhaseThreeFiltered

/-! Extend the joint orthogonal frame from PhaseThreeLinkOrder to
any real value of X. The spectral normalization is X = 2Δ. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

theorem orderAt_commute (x : ℝ) (a b : order n) :
    orderAt x a * orderAt x b = orderAt x b * orderAt x a := by
  unfold orderAt
  rw [← deg_map_mul, ← deg_map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    order_commute n (coeffCommute_all n) a.property b.property]

theorem directAt_commute {x : ℝ} {T : Mat n} (hT : T ∈ directAt n x) (a : order n) :
    T * orderAt x a = orderAt x a * T := by
  symm
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hT ?_
  rintro _ ⟨j, rfl⟩
  have e : opCoeff n x j = orderAt x (n:=n) ⟨transferCoeff n j,transferCoeff_mem_order n j⟩ := by
    ext i k
    simp only [opCoeff,orderAt,Matrix.map_apply,realMap,Polynomial.coe_eval₂RingHom]
    exact (Polynomial.eval_map _ _).symm
  rw [e]
  exact orderAt_commute x a _

theorem orderAt_symm (x : ℝ) (a : order n) : (orderAt x a)ᵀ = orderAt x a := by
  unfold orderAt
  rw [← Matrix.transpose_map, ← Matrix.transpose_map,
    order_transpose n (coeffCommute_all n) a.property]

theorem orderAt_chain (hn : 1 ≤ n) (x : ℝ) (a : order n) :
    (hopping n + (x/2) • W n) * orderAt x a =
      orderAt x a * (hopping n + (x/2) • W n) := by
  have hh : hopping n + (x/2) • W n =
      (1/2:ℝ) • (realH n).map (Polynomial.eval x) := by
    rw [realH, deg_eval_H]
    ext i j
    by_cases h : i = j <;> simp [W, hopping_eq_hopQ, rb_realK_apply,h]
    ring
  unfold orderAt
  rw [hh, Matrix.smul_mul, Matrix.mul_smul, ← deg_map_mul, ← deg_map_mul,
    rb_commute_realH n hn (coeffCommute_all n) a.property]

/-- The nonzero determinant separates all D joint eigenlines even when
the Hamiltonian itself has repeated eigenvalues. -/
theorem orderAt_frame (hn : 1 ≤ n) (x : ℝ) (a : Word n → order n)
    (hg : traceGram (fun j => orderAt x (a j)) ≠ 0) :
    ∃ (U : Mat n) (β : Word n → Word n → ℝ) (E : Word n → ℝ),
      Uᵀ * U = 1 ∧
      (∀ j, orderAt x (a j) = U * diagonal (β j) * Uᵀ) ∧
      (∀ j, (hopping n + (x/2) • W n) *ᵥ Uᵀ j = E j • Uᵀ j) ∧
      ∀ T ∈ directAt n x, ∃ d, T = U * diagonal d * Uᵀ := by
  let A (j : Word n) := orderAt x (a j)
  have hs (j : Word n) : (A j)ᵀ = A j := orderAt_symm x _
  obtain ⟨U, β, hU, hU', hdiag, he⟩ := jnt_exists_joint_orthogonal_full A hs
    (fun i j => orderAt_commute x (a i) (a j))
  have hdet := obs_det_frame_ne_zero A U β hU he hg
  have h := obs_commutant_diagonal A hs U β hU' hdiag
    (fun _ _ hne => obs_separate β hdet hne)
  obtain ⟨E, hE⟩ := h (hopping n + (x/2) • W n) (fun j => orderAt_chain hn x (a j))
  refine ⟨U, β, E, hU, he, ?_, ?_⟩
  · intro j
    ext s
    change ((hopping n + (x/2) • W n) * U) s j = E j * U s j
    rw [hE, mul_diagonal, mul_comm (U s j) (E j)]
  · intro T hT
    obtain ⟨d, hd⟩ := h T (fun j => directAt_commute hT (a j))
    exact ⟨d, by rw [← hd, Matrix.mul_assoc, hU', Matrix.mul_one]⟩

end XXZ.Step61.Fixed
