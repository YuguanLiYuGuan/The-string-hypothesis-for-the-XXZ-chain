import XXZ.PhaseThreeBaxterContinue
import XXZ.PhaseThreePeriodDense

/-! A nonzero Q of degree at most n for every joint character of the
physical homogeneous chain at imaginary anisotropy. No leading
coefficient normalization is imposed at a root of unity. -/
noncomputable section
open Matrix Polynomial Complex Finset
namespace XXZ.Step60.Fusion
open Step33 Step37 FcWronskian
variable {n : ℕ} {η : ℂ}

def ofCoeffs (c : Fin (n+1) → ℂ) : ℂ[X] := ∑ j, C (c j) * X ^ j.val

theorem ofCoeffs_eval (c : Fin (n+1) → ℂ) (u : ℂ) :
    (ofCoeffs c).eval u = evalCoeffs c u := by
  simp [ofCoeffs,evalCoeffs,eval_finsetSum]

theorem ofCoeffs_ne (c : Fin (n+1) → ℂ) (hc : c ≠ 0) : ofCoeffs c ≠ 0 := by
  intro hz
  apply hc
  ext j
  have eq := congrArg (fun P : ℂ[X] => P.coeff j.val) hz
  simpa [ofCoeffs,finsetSum_coeff,coeff_C_mul,coeff_X_pow,← Fin.ext_iff] using eq

theorem ofCoeffs_degree (c : Fin (n+1) → ℂ) : (ofCoeffs c).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
  simpa using Nat.le_of_lt_succ j.isLt

def T (n : ℕ) (η u : ℂ) := Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u

def solves (n : ℕ) (η : ℂ) (τ : ℂ → ℂ) (p : ℂ[X]) : Prop :=
  ∀ u : ℂ, τ u * normDen n η u * p.eval (s (u+η/2)) =
      numeratorA (n := n) 0 η u * p.eval (s (u-η/2)) +
      numeratorD (n := n) 0 η u * p.eval (s (u+3*η/2))

theorem baxter_exists (hη : η.re = 0) (hn : sinh η ≠ 0)
    {v : Word n → ℂ} (hv : v ≠ 0) (τ : ℂ → ℂ)
    (he : ∀ u, T n η u *ᵥ v = τ u • v) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ solves n η τ p := by
  unfold T at he
  let A (u : ℂ) (j : Fin (n+1)) := rowValue η u (normDen n η u * τ u)
    (numeratorA (n := n) 0 η u) (numeratorD (n := n) 0 η u) j.val
  have hd (w : Fin (n+1) → ℂ) : (Matrix.of fun i j => A (w i) j).det = 0 := by
    have hm := alt_eigen (fun i => siteRow 0 η (w i)) (fun i => A (w i)) v
      (fun i j => rowOp_eigen _ _ _ _ _ _ _ (by rw [smul_mulVec,he,smul_smul]) _)
    rw [special_minor n hη hn w,zero_mulVec] at hm
    exact (smul_eq_zero.mp hm.symm).resolve_right hv
  obtain ⟨c,hc,h⟩ := common_kernel A hd
  refine ⟨ofCoeffs c,ofCoeffs_ne c hc,ofCoeffs_degree c,?_⟩
  intro u
  have h' := h u
  unfold A at h'
  rw [row_sum,sub_eq_zero] at h'
  simp only [ofCoeffs_eval,mul_comm (τ u)]
  exact h'

theorem solves.regular {τ : ℂ → ℂ} {p : ℂ[X]} (h : solves n η τ p) (u : ℂ)
    (hu : normDen n η u ≠ 0) :
    τ u * p.eval (s (u+η/2)) = a n η u * p.eval (s (u-η/2)) +
      d n η u * p.eval (s (u+3*η/2)) := by
  have ha : a n η u = numeratorA (n := n) 0 η u / normDen n η u := by
    simp [a,numeratorA,normDen,sitePower,s,←pow_mul]
  have hd : d n η u = numeratorD (n := n) 0 η u / normDen n η u := by
    simp [d,numeratorD,normDen,sitePower,s,←pow_mul]
  rw [ha,hd,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hu]
  rw [← h u]
  ring

end XXZ.Step60.Fusion

