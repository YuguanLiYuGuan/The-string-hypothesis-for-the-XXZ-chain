import AnnalsGibbs.ShiftDecay

/-! Finite-length rate for the free-end replacement identity.
Sum the geometric correlation bound rather than first fixing a cutoff. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}


theorem geometric_sites {N : ℕ} (i : Fin N) :
    ∑ j : Fin N, (2:ℝ)⁻¹ ^ (i.val-j.val+(j.val-i.val)) ≤ 3 := by
  let F : ℕ → ℝ := fun k => if k ≤ i.val then (2:ℝ)⁻¹ ^ (i.val-k)
    else 3 - 2*(2:ℝ)⁻¹ ^ (k-i.val)
  have he (k : ℕ) : (2:ℝ)⁻¹ ^ (i.val-k+(k-i.val)) = F (k+1) - F k := by
    rcases lt_trichotomy k i.val with hl|he|hg
    · simp only [F,show k+1 ≤ i.val by omega,hl.le,ite_true,
        Nat.sub_eq_zero_of_le hl.le,add_zero,
        show i.val-k = (i.val-(k+1))+1 by omega,pow_succ]
      ring
    · subst k; simp [F]; norm_num
    · simp only [F,show ¬k+1 ≤ i.val by omega,not_le.mpr hg,ite_false,
        Nat.sub_eq_zero_of_le hg.le,zero_add,
        show k+1-i.val = k-i.val+1 by omega,pow_succ]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℝ)⁻¹ ^ (i.val-j+(j-i.val)))]
  simp_rw [he]
  rw [Finset.sum_range_sub]
  simp only [F,not_le.mpr i.isLt,ite_false,zero_le,ite_true]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem finite_variance (b z Δ : ℝ) (r : Bool) (hd : d ≤ n) :
    variance (freeExponent b z Δ) r d n * ((n-d+1 : ℕ):ℝ) ≤
      3 * corrCost (controlSize b z Δ d) d := by
  let C := corrCost (controlSize b z Δ d) d
  let f := covariance (freeExponent b z Δ) r d n
  have ht (i : Site d n) : ∑ j, f i j ≤ 3 * C := by
    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_sites i) (corrCost_pos _ _).le)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only [f,covariance]
    rw [root_eq _ (free_self _ _ _ _)]
    exact (Complex.re_le_norm _).trans (centred_exp b z Δ r hd i j)
  have hp : 0 < ((n-d+1 : ℕ):ℝ) := by positivity
  have hsum := sum_le_sum (s:=univ) fun i _ => ht i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [variance_eq]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg (((n-d+1 : ℕ):ℝ)⁻¹))) hp.le).trans_eq ?_
  change _ = 3*C
  field_simp

theorem finite_refresh (b z Δ : ℝ) (r : Bool) (hd : d ≤ n) :
    traceNorm (Gibbs.difference (root (freeExponent b z Δ)) r d n) ^ 2 * ((n-d+1 : ℕ):ℝ) ≤
      3 * corrCost (controlSize b z Δ d) d := by
  let x := traceNorm (Gibbs.difference (root (freeExponent b z Δ)) r d n)
  rcases (show 0 ≤ x from traceNorm_nonneg _).eq_or_lt with h|h
  · change x ^ 2 * _ ≤ _
    rw [← h, zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (by norm_num) (corrCost_pos _ _).le
  have hv := variance_bound (free_self b z Δ n) r d h
  apply le_trans _ (finite_variance b z Δ r hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change x ^ 2 ≤ _
  change 2 * x * x ≤ x^2 + _ at hv
  linarith only [hv]

theorem compact_refresh {T : Type} [TopologicalSpace T] [CompactSpace T]
    {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t n, d ≤ n → ∀ r,
      traceNorm (Gibbs.difference (root (freeExponent (b t) (z t) (Δ t))) r d n) ^ 2 ≤
        C / ((n-d+1 : ℕ):ℝ) := by
  have hc : Continuous (fun t => 3 * corrCost (controlSize (b t) (z t) (Δ t) d) d) := by
    unfold corrCost controlSize shiftCost shiftError size pairBound localSize majorant tailWeight
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t n hn r
  rw [le_div_iff₀ (by positivity)]
  exact (finite_refresh _ _ _ r hn).trans
    ((Real.le_norm_self _).trans ((hC t (Set.mem_univ _)).trans (le_max_left _ _)))

#print axioms compact_refresh
#print axioms geometric_sites
#print axioms finite_variance
#print axioms finite_refresh

end XXZ.AnnalsGibbs.Gibbs.Bond
end
