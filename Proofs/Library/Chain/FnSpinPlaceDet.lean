import InsRankBounds
import StringsIX.ClusterIXDet

/-! The two end functionals and the two end vectors may already include
the sites outside the insertions. Only the m intervening powers enter
the determinant. The physical distance in the estimate is m+1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Gibbs.Centered.Cluster
open scoped Matrix.Norms.L2Operator

def costBound (C γ K : ℝ) := max 2 (max (K^2) (4 * C^4 * Real.exp γ * K^4))

theorem two_le_costBound (C γ K : ℝ) : 2 ≤ costBound C γ K := le_max_left _ _

private theorem cost_le (C γ K : ℝ) (d e : ℕ) :
    (K^2)^(d+e) * (4 * C^4 * Real.exp γ * K^4) ≤ (costBound C γ K)^(d+e+1) := by
  have h : max (K^2) (4 * C^4 * Real.exp γ * K^4) ≤ costBound C γ K := le_max_right _ _
  have ha := (le_max_left _ _).trans h
  have hb := (le_max_right _ _).trans h
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg K) ha _) hb (by positivity)
    (pow_nonneg ((sq_nonneg K).trans ha) _)

theorem cov_bound (F : Transfer H) {C γ K : ℝ} (h : Estimates F C γ) (hK : 1 ≤ K)
    {p d m e q : ℕ} (X : Physical d) (Y : Physical e)
    (a b : H →L[ℂ] ℂ) (x y : H)
    (ha : ‖a‖ ≤ K^(d+1) * ‖X‖) (hb : ‖b‖ ≤ K^(d+1))
    (hx : ‖x‖ ≤ K^(e+1) * ‖Y‖) (hy : ‖y‖ ≤ K^(e+1))
    (hden : b ((F.T^m) y) = factor F (p+d+m+e+q)) :
    let D := factor F (p+d+m+e+q)
    ‖a ((F.T^m) x) / D - (a ((F.T^m) y) / D) * (b ((F.T^m) x) / D)‖ ≤
      (costBound C γ K)^(d+e+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*((m+1:ℕ):ℝ)) := by
  intro D
  have hc := h.nonneg
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hd := determinant h (le_refl m) a b x y
  rw [hden] at hd
  rw [scaled_det,norm_mul,norm_pow]
  refine (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) (h.normal _) 2)
    (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ 4*C^2 * (K^(d+1) * ‖X‖) * K^(d+1) * (K^(e+1) * ‖Y‖) * K^(e+1) *
        Real.exp (-γ*m) * C^2 := by gcongr
    _ = (K^2)^(d+e) * (4 * C^4 * Real.exp γ * K^4) * ‖X‖ * ‖Y‖ *
        Real.exp (-γ*((m+1:ℕ):ℝ)) := by
      have hg : Real.exp (-γ*m) = Real.exp γ * Real.exp (-γ*((m+1:ℕ):ℝ)) := by
        rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [hg,← pow_mul,Nat.mul_comm 2 (d+e),pow_mul,pow_add K d e,
        pow_succ K d,pow_succ K e]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (cost_le C γ K d e) (norm_nonneg _)

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
