import AnnalsGibbs.EndpointFree

/-! Adapt ProductResult to the scalar quotient. The comparison error
tends to zero with n for fixed d. To bound the remaining contribution
as d increases, use the mean square estimate at the centre alone.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Filter Finset Real
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {M n : ℕ} {η v : ℂ} {S : State} {R : Replaced} {H C B γ : ℝ}
  {e : ℕ → ℕ → ℝ}

def maximum (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) := √(peak S M η v n)

theorem maximum_cut (hc : 0 < C) (hcut : Cut S C) (M : ℕ) (η v : ℂ) (n d : ℕ) :
    maximum S M η v (n+d) ≤ √(size M * C) * maximum S M η v n * maximum S M η v d := by
  have hs : 0 ≤ size M * C := mul_nonneg (sq_nonneg _) hc.le
  have hn := peak_nonneg S M η v n
  unfold maximum
  rw [← Real.sqrt_mul hs, ← Real.sqrt_mul (mul_nonneg hs hn)]
  exact Real.sqrt_le_sqrt (peak_cut hc hcut M η v n d)

theorem maximum_zero (hm : Middle R) (hf : Refresh S R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0))
    (hne : ∀ d n, 0 ≤ e d n) (ho : Bounded M η v H)
    (hγ : 0 < γ) (hs : ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
      meanSq (entry (M+1) η v p i j) ≤ B * exp (-γ*d)) :
    Tendsto (maximum S M η v) atTop (𝓝 0) := by
  let small := fun d : ℕ => size M * (size M * (H^2 * (B * exp (-γ*d)) * H^2))
  have ht : Tendsto (fun d : ℕ => exp (-γ*d)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-γ)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
    simpa only [mul_comm (-γ),Real.exp_nat_mul] using hg
  have hb : Tendsto small atTop (𝓝 0) := by
    simpa only [small, mul_zero, zero_mul] using
      (((((ht.const_mul B).const_mul (H^2)).mul_const (H^2)).const_mul (size M)).const_mul (size M))
  apply tendsto_of_replacement (e:=fun d n => e d n * H^2) (fun _ => sqrt_nonneg _) hb
  · intro d hd
    simpa only [zero_mul] using (he d hd).mul_const (H^2)
  intro d hd
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [Real.sq_sqrt (peak_nonneg _ _ _ _ _),peak,sup'_le_iff]
  rintro ⟨r,adj,i,j⟩ _
  refine (hf r (fun m => W M η v r adj m i j) d hd (small d)
    (middle_bound hm ho (hs d) r adj i j) n hn).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ho r adj n i j) 2) (hne d n)) _

theorem pair_bound (h : maximum S M η v n ≤ B * exp (-γ*n)) (r : Bool)
    (i j : Coord (M+1)) :
    freeNorm S (entry (M+1) η v (order r n) i j) +
      freeNorm S (entry (M+1) η v (order r n) i j)ᴴ ≤ (2*B) * exp (-γ*n) := by
  rw [mul_assoc,two_mul]
  exact add_le_add ((Real.sqrt_le_sqrt (below S M η v r false n i j)).trans h)
    ((Real.sqrt_le_sqrt (below S M η v r true n i j)).trans h)

#print axioms maximum_cut
#print axioms maximum_zero
#print axioms pair_bound
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
