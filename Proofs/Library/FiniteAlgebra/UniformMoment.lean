import XXZ.PhaseThreeUniformNorm

/-! For fixed v and input e, keep the hopping coefficient t as the
variable of the scalar polynomial vᵀ T_m(H(t)/(.498 n)) e. The given
eigenvector equation need only hold at the final point. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed.Uniform
open Step33 Step34 Step37

variable {n : ℕ}

open Polynomial Polynomial.Chebyshev

def entry (i j : Word n) : ℝ[X] :=
  C (scale n) * (C (hopping n i j) * X + C ((1/2:ℝ)*W n i j))

theorem entry_eval (i j : Word n) {t : ℝ} (ht : t ≠ 0) :
    (entry i j).eval t = chain n (scale n*t) (1/(2*t)) i j := by
  rw [entry,chain_scaled,at_node n ht]
  simp only [eval_mul,eval_C,eval_add,eval_X,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem entry_deg (i j : Word n) : (entry i j).natDegree ≤ 1 := by
  refine (natDegree_C_mul_le ..).trans (natDegree_add_le _ _ |>.trans ?_)
  exact max_le ((natDegree_C_mul_le ..).trans natDegree_X.le) (by rw [natDegree_C]; exact Nat.zero_le _)

theorem powers_poly (e : Word n → ℝ) (l : ℕ) :
    ∃ F : Word n → ℝ[X], (∀ s, (F s).natDegree ≤ l) ∧
      ∀ (t : ℝ), t ≠ 0 → ∀ i,
        (F i).eval t = (chain n (scale n*t) (1/(2*t)) ^ l *ᵥ e) i := by
  induction l with
  | zero => exact ⟨fun i => C (e i), by simp, by simp⟩
  | succ l ih =>
    obtain ⟨F,hF,he⟩ := ih
    refine ⟨fun i => ∑ j, entry i j * F j, ?_, ?_⟩
    · intro i
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_mul_le_of_le (entry_deg i j) (hF j)).trans (by omega)
    intro t ht i
    rw [pow_succ',← Matrix.mulVec_mulVec]
    simp only [eval_finsetSum,eval_mul,fun j => entry_eval i j ht,he t ht,Matrix.mulVec,dotProduct]

def test (v e : Word n → ℝ) (t : ℝ) : ℝ :=
  ∑ l ∈ range (m n + 1), (T ℝ (m n : ℤ)).coeff l *
    (v ⬝ᵥ (chain n (scale n*t) (1/(2*t)) ^ l *ᵥ e))

theorem test_poly (v e : Word n → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ m n ∧ ∀ t : ℝ, t ≠ 0 → P.eval t = test v e t := by
  choose F hF he using powers_poly e
  refine ⟨∑ l ∈ range (m n+1), C ((T ℝ (m n:ℤ)).coeff l) * ∑ s, C (v s)* F l s, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro l hl
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_sum_le_of_forall_le
    intro s _
    exact (natDegree_C_mul_le ..).trans ((hF l s).trans (mem_range_succ_iff.mp hl))
  intro t ht
  simp only [eval_finsetSum,eval_mul,eval_C,fun l => he l t ht,test,dotProduct]

private theorem eigen_moment {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {v : ι → ℝ} {x : ℝ} (hv : A *ᵥ v = x • v) (e : ι → ℝ) (l : ℕ) :
    v ⬝ᵥ (A ^ l *ᵥ e) = x ^ l * (v ⬝ᵥ e) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ← mulVec_mulVec, hA.dotProduct_mulVec_comm, hv, dotProduct_smul,
      dotProduct_comm _ v, ih, smul_eq_mul, pow_succ']
    ring

theorem test_eigen {v : Word n → ℝ} {t x : ℝ}
    (hv : chain n (scale n*t) (1/(2*t)) *ᵥ v = x • v) (e : Word n → ℝ) :
    test v e t = cheb n x * (v ⬝ᵥ e) := by
  simp only [test,cheb,eval_eq_sum_range,natDegree_T,Int.natAbs_natCast,
    eigen_moment (chain_symm ..) hv e,sum_mul,mul_assoc]

private theorem sum_kept (f : Word n → ℝ) (hf : ∀ s, f s ≠ 0 → retained s) :
    ∑ s, f s = ∑ s : Kept n, f s.val := by
  rw [← sum_filter_of_ne (p := retained) (fun s _ => hf s)]
  exact sum_subtype _ (by simp) f

private theorem scalar_moment {μ Δ : ℝ} {e : Word n → ℝ}
    (he : ∀ s, e s ≠ 0 → initial s) (v : Word n → ℝ) {l : ℕ} (hl : l ≤ m n) :
    v ⬝ᵥ (chain n μ Δ ^ l *ᵥ e) =
      ∑ i, levels n μ Δ i ^ l * coefficient (transform n μ Δ) (restrictWord e) i *
        coefficient (transform n μ Δ) (restrictWord v) i := by
  let U := transform n μ Δ
  let u := compressed n μ Δ ^ l *ᵥ restrictWord e
  have hs : v ⬝ᵥ (chain n μ Δ ^ l *ᵥ e) = restrictWord v ⬝ᵥ u := by
    unfold u
    rw [← restricted_powers he hl]
    exact sum_kept (fun t => v t * (chain n μ Δ ^ l *ᵥ e) t)
      (fun _ h => retained_of_ne he hl (right_ne_zero_of_mul h))
  have hd : restrictWord v ⬝ᵥ u = (U *ᵥ u) ⬝ᵥ (U *ᵥ restrictWord v) := by
    rw [← Matrix.dotProduct_transpose_mulVec U (restrictWord v) (U *ᵥ u),
      Matrix.mulVec_mulVec u Uᵀ U,
      show Uᵀ * U = 1 from transform_orthogonal _ _ _, one_mulVec]
  rw [hs,hd]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a => a * (U *ᵥ restrictWord v) i)
    (eigen_moment (compressed_hermitian n μ Δ).isSymm (transform_eigen n μ Δ i)
      (restrictWord e) l)

theorem test_at {e : Word n → ℝ} (he : ∀ s, e s ≠ 0 → initial s)
    (v : Word n → ℝ) (t : ℝ) :
    test v e t =
      ∑ j, cheb n (levels n (scale n*t) (1/(2*t)) j) *
        coefficient (transform n (scale n*t) (1/(2*t))) (restrictWord e) j *
        coefficient (transform n (scale n*t) (1/(2*t))) (restrictWord v) j := by
  simp only [test,cheb,eval_eq_sum_range,natDegree_T,Int.natAbs_natCast,Finset.sum_mul]
  rw [Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [scalar_moment he v (mem_range_succ_iff.mp hl),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end XXZ.Step61.Fixed.Uniform
