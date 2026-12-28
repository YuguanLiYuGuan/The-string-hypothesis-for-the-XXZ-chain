import AFOInsCov

/-! Proposition 3.3, Step 2. Sum the covariance after the m/3 truncation.
The last inequality uses the Hilbert-Schmidt bound for the spatial average. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
open AnnalsGibbs Matrix Finset Product
open Gibbs Gibbs.Bond Gibbs.Centered Clu
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d R m : ℕ} {r : Bool} {b z Δ C c B t : ℝ}

open StringsIX.Resonance.Model (geometric_row)

def sumCost (x C c : ℝ) (d : ℕ) := pairCost x C c d * (2 * seriesCost 1 (decay c))

theorem sumCost_pos (x : ℝ) (d : ℕ) (hC : 0 < C) (hc : 0 < c) :
    0 < sumCost x C c d := by
  have h₁ := pos_pair (c:=c) x d hC
  have h₂ := zero_lt_one.trans_le (seriesCost_ge zero_le_one (pos_decay hc))
  unfold sumCost
  positivity

theorem third_variance (hC : 0 < C) (hc : 0 < c) (h : Sep (freeExponent b z Δ n) C c)
    (r : Bool) (hd : d ≤ n) :
    Gibbs.variance (freeExponent b z Δ) r d n * ((n-d+1 : ℕ):ℝ) ≤
      sumCost (controlSize b z Δ d) C c d := by
  let A := pairCost (controlSize b z Δ d) C c d
  let f := Gibbs.covariance (freeExponent b z Δ) r d n
  have ht (i : Site d n) : ∑ j, f i j ≤ A * (2 * seriesCost 1 (decay c)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_row (pos_decay hc) i) (pos_pair _ _ hC).le)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp only [f,Gibbs.covariance]
    rw [root_eq _ (free_self _ _ _ _)]
    exact (Complex.re_le_norm _).trans (third_covariance hC hc h r hd i j)
  have hp : 0 < ((n-d+1 : ℕ):ℝ) := by positivity
  have hsum := sum_le_sum (s:=univ) fun i _ => ht i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [variance_eq]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg (((n-d+1 : ℕ):ℝ)⁻¹))) hp.le).trans_eq ?_
  change _ = A * (2 * seriesCost 1 (decay c))
  field_simp

theorem third_trace (hC : 0 < C) (hc : 0 < c) (h : Sep (freeExponent b z Δ n) C c)
    (r : Bool) (hd : d ≤ n) :
    traceNorm (Gibbs.difference (root (freeExponent b z Δ)) r d n) ^ 2 * ((n-d+1 : ℕ):ℝ) ≤
      sumCost (controlSize b z Δ d) C c d := by
  let x := traceNorm (Gibbs.difference (root (freeExponent b z Δ)) r d n)
  rcases (show 0 ≤ x from traceNorm_nonneg _).eq_or_lt with hx|hx
  · change x ^ 2 * _ ≤ _
    rw [← hx, zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact (sumCost_pos _ _ hC hc).le
  have hv := variance_bound (free_self b z Δ n) r d hx
  apply le_trans _ (third_variance hC hc h r hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change x ^ 2 ≤ _
  change 2 * x * x ≤ x^2 + _ at hv
  linarith only [hv]

theorem refresh_third {T : Type} [TopologicalSpace T] [CompactSpace T]
    {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t n, d ≤ n → ∀ r,
      Original.refreshError (b t) (z t) (Δ t) r d n ≤ C / Real.sqrt ((n-d+1 : ℕ):ℝ) := by
  obtain ⟨U,hU⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨V,hV⟩ := isCompact_univ.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn hΔ.continuousOn
  obtain ⟨C,c,hC,hc,hs⟩ := covariance_uniform (max (max U V) W)
  have hsep (t : T) (n : ℕ) : Sep (freeExponent (b t) (z t) (Δ t) n) C c :=
    hs _ _ _ ((hU t (Set.mem_univ t)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hV t (Set.mem_univ t)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((hW t (Set.mem_univ t)).trans (le_max_right _ _)) n
  have hcost : Continuous (fun t => sumCost (controlSize (b t) (z t) (Δ t) d) C c d) := by
    unfold sumCost pairCost uniformNorm base errorSize controlSize Gibbs.Bond.size Gibbs.Bond.pairBound localSize majorant tailWeight
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcost.continuousOn
  have hm : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨Real.sqrt (max M 1),Real.sqrt_pos.mpr hm,fun t n hn r => ?_⟩
  have h := (third_trace hC hc (hsep t n) r hn).trans
    ((Real.le_norm_self _).trans ((hM t (Set.mem_univ _)).trans (le_max_left _ 1)))
  have hh := free_self (b t) (z t) (Δ t) n
  rw [← Real.sqrt_div hm.le]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  unfold Original.refreshError
  dsimp only
  simp_rw [Original.refreshOn_eq hh]
  rw [Gibbs.difference,root_eq _ hh,average,traceNorm,← CFC.abs_neg,neg_sub] at h
  exact h

#print axioms third_variance
#print axioms third_trace
#print axioms refresh_third
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
end

