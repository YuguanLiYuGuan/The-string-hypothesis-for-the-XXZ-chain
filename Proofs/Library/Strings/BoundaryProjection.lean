import AnnalsGibbs.GibbsSector
import AnnalsGibbs.GibbsOrder

/-! Changing the boundary at a fixed particle number. Project the two
unscaled half exponentials on the left. The relative factors on the right
do not change, so no inverse sector probability occurs. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset WithLp Inversion.Reorder Product
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 950000
variable {n m : ℕ} {I : Type} [Fintype I] [Nonempty I]
  {x : I → Inversion.Reorder.State n} {e : I → ℝ} {K : Physical n}

theorem sector_raw (hk : IsSelfAdjoint K)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i)) :
    (sector n m * half K) * (sector n m * half K)ᴴ =
      ((↑(∑ i, Real.exp (e i))):ℂ) • density (boltzmann e) x := by
  have h := (projected_eq hk hp he).1
  rw [state,normalized,mul_smul_comm,smul_mul_assoc] at h
  have hp0 : (partition K:ℂ) ≠ 0 := by exact_mod_cast (partition_pos hk).ne'
  have t := congrArg (fun A : Physical n => (partition K : ℂ) • A) h
  simp only [smul_smul,Complex.ofReal_div,partition] at t
  unfold partition at hp0
  rw [mul_inv_cancel₀ hp0,one_smul,mul_div_cancel₀ _ hp0] at t
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (half K),half_sq hk,
      ← Matrix.mul_assoc,t]

theorem sector_normal (hk : IsSelfAdjoint K)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i))
    (hx : ∀ i, ‖x i‖ = 1) :
    let A := (sector n m * half K) * (sector n m * half K)ᴴ
    0 < A.trace.re ∧ normalized A = density (boltzmann e) x := by
  have ht : (density (boltzmann e) x).trace.re = 1 := by
    have h := density_trace (boltzmann e) x 1
    simp only [Matrix.one_mul, conjTranspose_one, op, map_one,
      one_apply_eq_self, hx, one_pow, mul_one, sum_boltzmann] at h
    exact h
  have h0 : (↑(∑ i, Real.exp (e i)) : ℂ) ≠ 0 := by exact_mod_cast (sum_weight_pos e).ne'
  dsimp only
  rw [sector_raw hk hp he,normalized,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,ht,mul_one,zero_mul,sub_zero,smul_smul,inv_mul_cancel₀ h0,one_smul]
  exact ⟨sum_weight_pos e,rfl⟩

#print axioms sector_raw
#print axioms sector_normal
end XXZ.AnnalsGibbs.Gibbs
end
