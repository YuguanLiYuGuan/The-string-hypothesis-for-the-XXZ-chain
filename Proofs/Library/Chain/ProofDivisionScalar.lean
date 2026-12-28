import Bridge.ImpDisc

/-! A change of denominator for a holomorphic quotient on a shrinking disc. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Filter Metric
open scoped Topology
set_option maxHeartbeats 800000
variable {N D P : ℂ → ℂ} {ρ ε T : ℝ}

def changed (N D P : ℂ → ℂ) (s : ℂ) := N s / P s - N s / D s

theorem small (hε : ε ≤ 1/8) {u v : ℂ} (hu : ‖u-1‖ ≤ 1/4) (hv : ‖v-u‖ ≤ 2*ε) :
    1/2 ≤ ‖u‖ ∧ 1/2 ≤ ‖v‖ := by
  have h := norm_sub_norm_le (1:ℂ) u
  rw [norm_one, norm_sub_rev] at h
  have k := norm_sub_norm_le u v
  rw [norm_sub_rev] at k
  constructor <;> linarith

theorem change_bound (hε : ε ≤ 1/8) {n u v : ℂ} (hn : ‖n‖ ≤ 2*T) (hu : ‖u-1‖ ≤ 1/4)
    (hv : ‖v-u‖ ≤ 2*ε) : ‖n/v-n/u‖ ≤ 16*T*ε := by
  obtain ⟨a,b⟩ := small hε hu hv
  have hu' : 0 < ‖u‖ := by linarith
  have hv' : 0 < ‖v‖ := by linarith
  have hT : 0 ≤ T := by linarith [norm_nonneg n]
  have he : 0 ≤ ε := by linarith [norm_nonneg (v-u)]
  rw [div_sub_div _ _ (norm_pos_iff.mp hv') (norm_pos_iff.mp hu'), mul_comm v n, ← mul_sub,
      norm_div, norm_mul, norm_mul, norm_sub_rev u, div_le_iff₀ (mul_pos hv' hu')]
  calc
    _ ≤ 2*T*(2*ε) := mul_le_mul hn hv (norm_nonneg _) (by positivity)
    _ = 16*T*ε*(1/2*(1/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul b a (by norm_num) (norm_nonneg _)) (by positivity)

theorem change_hol (hε : ε ≤ 1/8) (hn : Differentiable ℂ N) (hd : Differentiable ℂ D)
    (hp : Differentiable ℂ P) (h : ∀ t ∈ ball (0:ℂ) ρ,
      ‖N t‖ ≤ 2*T ∧ ‖D t-1‖ ≤ 1/4 ∧ ‖P t - D t‖ ≤ 2*ε) :
    ImpZ.Hol (changed N D P) 0 ρ (16*T*ε) := by
  constructor
  · intro t ht
    obtain ⟨-,a,b⟩ := h t ht
    obtain ⟨u,v⟩ := small hε a b
    have hD := norm_pos_iff.mp (show 0 < ‖D t‖ by linarith)
    have hP := norm_pos_iff.mp (show 0 < ‖P t‖ by linarith)
    exact (((hn t).div (hp t) hP).sub ((hn t).div (hd t) hD)).differentiableWithinAt
  · intro t ht
    obtain ⟨x,y,z⟩ := h t ht
    exact change_bound hε x y z

def cost (M A E : ℝ) (k : ℕ) :=
  (k.factorial:ℝ)*16*A*E*(2*M/Real.log (5/4))^k

theorem cauchy {M A E γ : ℝ} {L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (h : ImpZ.Hol (changed N D P) 0 (Real.log (5/4)/(M*L))
      (16*(A*L)*(E*Real.exp (-γ*L)))) (k : ℕ) :
    ‖iteratedDeriv k (changed N D P) 0‖ ≤ cost M A E k * L^(k+1) * Real.exp (-γ*L) := by
  have hlog : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  have hr : 0 < Real.log (5/4)/(M*L) := by positivity
  refine (h.cauchy (R := (Real.log (5/4)/(M*L))/2) (by positivity) (half_lt_self hr) k).trans_eq ?_
  unfold cost
  rw [div_eq_mul_inv, ← inv_pow, inv_div, div_div_eq_mul_div, pow_succ]
  simp only [div_eq_mul_inv, mul_pow]
  ring

end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
