import XXZ.Paper93BScale
/-! 93B eq. (lim-group). The change of local parameter and the integer
product are estimated separately. The telescoping identity is the existing
PhaseThreeCount.weighted_choose with its zero summand removed. -/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace XXZ.Paper93B.Rational
open Step65 Step65.Ray Step70 Step70.Poles Step70.Angles Arithmetic PhaseThreeCount
variable {n s p : ℕ}

def Z (k : ℕ) : ℝ := ∏ j ∈ Icc 1 k, (j : ℝ) ^ (2*j*(2*k).choose (k-j))

theorem sum_powers (k : ℕ) : (∑ j ∈ Icc 1 k, 2*j*(2*k).choose (k-j)) = k*k.centralBinom := by
  have ht := weighted_choose k k le_rfl
  have hi : 2 * (∑ j ∈ range (k+1), j*(2*k).choose (k+j)) = k*k.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast ht
  rw [←hi, mul_sum]
  refine (sum_congr (s₂:=Icc 1 k) rfl (g:=fun j => 2*(j*(2*k).choose (k+j)))
    (fun j hj => ?_)).trans (sum_subset ?_ ?_)
  · rw [choose_plus k j (mem_Icc.mp hj).2, mul_assoc]
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
  · intro j hj he
    have := mem_range.mp hj
    rw [show j = 0 by simp only [mem_Icc] at he; omega]
    simp

theorem Z_pos (k : ℕ) : 0 < Z k :=
  prod_pos fun j hj => pow_pos (Nat.cast_pos.mpr (mem_Icc.mp hj).1) _

theorem log_Z (k : ℕ) :
    0 ≤ log (Z k) ∧ log (Z k) ≤ k * (k.centralBinom:ℝ) * log (2*k) := by
  have h (j) (hj : j ∈ Icc 1 k) : 1 ≤ (j:ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
  rw [Z,log_prod (fun j hj => (pow_pos (zero_lt_one.trans_le (h j hj)) _).ne')]
  simp only [log_pow]
  constructor
  · exact sum_nonneg fun j hj => mul_nonneg (by positivity) (log_nonneg (h j hj))
  have he : (k:ℝ)*k.centralBinom =
      ∑ j ∈ Icc 1 k, ((2*j*(2*k).choose (k-j):ℕ):ℝ) := by exact_mod_cast (sum_powers k).symm
  rw [he, sum_mul]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans_le (h j hj)) ?_) (by positivity)
  have hb : (j:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hj).2
  linarith [h j hj]

def cost (k : ℕ) := log (Z k) / (k.centralBinom:ℝ)

theorem cost_bound {k n : ℕ} (hk : k ≤ n) :
    0 ≤ cost k ∧ cost k ≤ n * log (2*n) := by
  have hd : (0:ℝ) < k.centralBinom := by exact_mod_cast Nat.centralBinom_pos k
  have h := log_Z k
  refine ⟨div_nonneg h.1 hd.le, ?_⟩
  have he : cost k ≤ k * log (2*k) := by
    rw [cost,div_le_iff₀ hd]
    exact h.2.trans (le_of_eq (by ring))
  refine he.trans ?_
  rcases k.eq_zero_or_pos with rfl|h₁
  · simp only [Nat.cast_zero, zero_mul]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have h₂ : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast h₁
  have : 0 ≤ log (2*k) := log_nonneg (by linarith)
  gcongr

theorem cost_mean {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (k : ∀ n, Ω n → ℕ) (hk : ∀ᶠ n in atTop, ∀ i, k n i ≤ n) :
    Tendsto (fun n => branchMean (fun i => cost (k n i)) / (n:ℝ)^2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log (2*(n:ℝ)) / n) atTop (𝓝 0) := by
    have ha := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have hb := ha.const_mul 2
    rw [mul_zero] at hb
    exact hb.congr (fun n => by dsimp; ring)
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [hk] with n he
    exact div_nonneg (div_nonneg (sum_nonneg fun i _ => (cost_bound (he i)).1)
      (by positivity)) (by positivity)
  filter_upwards [hk,eventually_gt_atTop 0] with n he hn
  have hcard : (0:ℝ) < Fintype.card (Ω n) := by exact_mod_cast Fintype.card_pos
  have hs := sum_le_sum (s:=univ) (fun i _ => (cost_bound (he i)).2)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hcard.le)
    (sq_nonneg (n:ℝ))).trans (le_of_eq ?_)
  field_simp

theorem coord_cost (hs : 2 ≤ s) (p0 : p ∈ Angle.numerators s) :
    Tendsto (fun n => (kPole n s:ℝ) / Near.W n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (5/2:ℝ) / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (by positivity) (Near.W_pos n hn).le
  filter_upwards [eventually_ge_atTop s] with n hn
  have h₁ : 0 < n := by omega
  have h₂ : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hh : (kPole n s:ℝ) = weight n s := by
    simpa [weight] using congrArg (Int.cast : ℤ → ℝ) (pole_cast (n:=n) hs)
  have hb : (⟨s,p⟩ : Poles.Index) ∈ idx n := mem_sigma.mpr ⟨mem_Icc.mpr ⟨hs,hn⟩,p0⟩
  have ht' := single_le_sum (f:=fun q : Poles.Index => weight n q.1)
    (fun _ h => Poles.nonneg (Poles.mem h).1) hb
  rw [hh,W_eq,div_le_iff₀ (by positivity)]
  refine (ht'.trans (Poles.total h₁)).trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

end XXZ.Paper93B.Rational

