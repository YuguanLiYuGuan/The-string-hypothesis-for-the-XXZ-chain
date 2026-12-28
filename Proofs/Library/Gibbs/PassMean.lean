import AnnalsGibbs.Fusion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §3. Conditional Gibbs averaging of the two passes. The input on the
small factor is a second moment, not a bound on the sampled eigenvalues. -/
noncomputable section
open Filter Real Finset
open scoped Topology Classical InnerProductSpace
namespace XXZ.AnnalsGibbs.Inversion
set_option maxHeartbeats 750000
variable {I : Type} [Fintype I] {p : I → ℝ} {A B : ℝ}

theorem weighted_cs (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (x : I → ℝ) :
    ∑ i, p i * x i ≤ √(∑ i, p i * x i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => √(p i)) (fun i => √(p i) * x i)
  simp only [mul_pow,← mul_assoc,← sq,Real.sq_sqrt (hp _),hs,Real.sqrt_one,one_mul] at h
  exact h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : I → H}

/-- A finite sum of matrix elements after moving one pass to the bra.
An adjoint can be placed on either side. -/
def Expansion (p : I → ℝ) (v : I → H) (f : I → ℂ) (N : ℕ) (A B : ℝ) : Prop :=
  ∃ U V : Fin N → H →L[ℂ] H,
    (∀ i, f i = ∑ j, ⟪U j (v i), V j (v i)⟫_ℂ) ∧
    ∀ j, (‖U j‖ ≤ A ∧ ∑ i, p i * ‖V j (v i)‖^2 ≤ B^2) ∨
         (‖V j‖ ≤ A ∧ ∑ i, p i * ‖U j (v i)‖^2 ≤ B^2)

theorem expansion_mean {f : I → ℂ} {N : ℕ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hv : ∀ i, ‖v i‖ = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : Expansion p v f N A B) :
    ∑ i, p i * ‖f i‖ ≤ N * (A * B) := by
  obtain ⟨U,V,eq,h⟩ := he
  have term (T W : H →L[ℂ] H) (hT : ‖T‖ ≤ A)
      (hW : ∑ i, p i * ‖W (v i)‖^2 ≤ B^2) :
      ∑ i, p i * ‖⟪T (v i), W (v i)⟫_ℂ‖ ≤ A * B := by
    have hm := (weighted_cs hp hs (fun i => ‖W (v i)‖)).trans (sqrt_le_iff.mpr ⟨hb,hW⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm ha)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm A]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (hp i)
    exact mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans (by rw [hv,mul_one]; exact hT))
      (norm_nonneg _)
  simp_rw [eq]
  calc
    _ ≤ ∑ i, ∑ j, p i * ‖⟪U j (v i), V j (v i)⟫_ℂ‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hp i)
    _ = ∑ j, ∑ i, p i * ‖⟪U j (v i), V j (v i)⟫_ℂ‖ := Finset.sum_comm
    _ ≤ ∑ _j : Fin N, A*B := by
      apply Finset.sum_le_sum
      intro j _
      rcases h j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact term _ _ h₁ h₂
      · simp_rw [norm_inner_symm (U j _) (V j _)]
        exact term _ _ h₁ h₂
    _ = _ := by simp


/-- The first and last passes need only operator bounds for p itself. -/
theorem operator_bound {N : ℕ} (U V : Fin N → H →L[ℂ] H)
    (h : ∀ j, ‖U j‖ ≤ A ∧ ‖V j‖ ≤ B) :
    ‖∑ j, (U j).comp (V j)‖ ≤ N*(A*B) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=univ) (fun j _ =>
    ((U j).opNorm_comp_le (V j)).trans (mul_le_mul (h j).1 (h j).2
      (norm_nonneg _) ((norm_nonneg _).trans (h j).1)))

theorem eigen_bound {P : H →L[ℂ] H} {x : H} {z : ℂ} (hx : ‖x‖ = 1)
    (hz : P x = z • x) (h : ‖P‖ ≤ A) : ‖z‖ ≤ A := by
  have he := P.le_opNorm x
  rw [hz,norm_smul,hx,mul_one,mul_one] at he
  exact he.trans h

/-- The factor L^(1/4) from conditioning is absorbed into a smaller
exponential rate. The weaker cost L+1 already suffices. -/
theorem absorb {γ : ℝ} (hg : 0 < γ) (L : ℕ) :
    ((L:ℝ)+1) * exp (-γ*L) ≤ (1+2/γ)*exp (-(γ/2)*L) := by
  have h : 0 ≤ γ/2*L := by positivity
  have e := Real.add_one_le_exp (γ/2*L)
  have a : (L:ℝ)+1 ≤ (1+2/γ)*exp (γ/2*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end XXZ.AnnalsGibbs.Inversion
end
