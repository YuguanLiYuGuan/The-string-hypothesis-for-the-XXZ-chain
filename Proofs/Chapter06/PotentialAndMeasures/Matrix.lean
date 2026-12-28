import AFYFactor

/-! A uniform estimate for the matrix expansion of (2.7) and the fused
transfer matrices. Work on one coordinate disc after clearing fixed
boundary poles. Choose one maximal component of the same eigenvector for
the entire disc, including points where the meromorphic formula is singular. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter Metric
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {N : ℕ} {C D R : ℝ} {ι : Type*} [Fintype ι]

def DiscBound (N : ℕ) (C R : ℝ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (closedBall 0 R) ∧
  ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ Real.exp (C*N)

theorem DiscBound.sum {f : ι → ℂ → ℂ}
    (hf : ∀ i, DiscBound N C R (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp (D*N)) :
    DiscBound N (D+C) R (fun z => ∑ i, f i z) := by
  refine ⟨fun z hz => Finset.analyticAt_fun_sum _ fun i _ => (hf i).1 z hz, ?_⟩
  intro z hz
  calc
    _ ≤ ∑ i, ‖f i z‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, Real.exp (C*N) := Finset.sum_le_sum fun i _ => (hf i).2 z hz
    _ = (Fintype.card ι : ℝ) * Real.exp (C*N) := by simp [nsmul_eq_mul]
    _ ≤ _ := by rw [add_mul,Real.exp_add]; gcongr

/-- Coefficients independent of the number of sites are in b.
Each of the N local factors contributes at most exp C. -/
theorem DiscBound.path {b : ℂ → ℂ} {f : Fin N → ℂ → ℂ}
    (hb : DiscBound N D R b) (hf : ∀ i, DiscBound 1 C R (f i)) :
    DiscBound N (D+C) R (fun z => b z * ∏ i, f i z) := by
  refine ⟨fun z hz => (hb.1 z hz).mul
    (Finset.analyticAt_fun_prod _ fun i _ => (hf i).1 z hz), ?_⟩
  intro z hz
  have h : ‖∏ i, f i z‖ ≤ Real.exp (C*N) := by
    rw [norm_prod, mul_comm C, Real.exp_nat_mul]
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => norm_nonneg (f i z)) (fun i _ => (hf i).2 z hz)
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hb.2 z hz) h (norm_nonneg _) (Real.exp_pos _).le

/-- Scalar analytic continuation from a common right eigenvector.
No simplicity, normality or spectral separation is required. -/
theorem DiscBound.eigenvalue {T : ι → ι → ℂ → ℂ} {v : ι → ℂ}
    (hT : ∀ i j, DiscBound N C R (T i j)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp (D*N))
    (hv : ∃ i, v i ≠ 0) :
    ∃ A, DiscBound N (D+C) R A ∧ ∀ z a : ℂ,
      (∀ i, ∑ j, T i j z * v j = a * v i) → A z = a := by
  classical
  obtain ⟨j,hj⟩ := hv
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨j, Finset.mem_univ _⟩
  have hp := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
  refine ⟨fun z => ∑ j, T i j z * (v j / v i), DiscBound.sum (f := fun j z =>
    T i j z * (v j / v i)) (fun j => ?_) hc, ?_⟩
  · refine ⟨fun z hz => ((hT i j).1 z hz).mul analyticAt_const, fun z hz => ?_⟩
    rw [norm_mul,norm_div]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hp).2
      (hi j (Finset.mem_univ _)))).trans ((hT i j).2 z hz)
  · intro z a ha
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ha i, mul_div_cancel_right₀ _ (norm_pos_iff.mp hp)]

/-- An entry is a sum over auxiliary indices and (for two rows) the
intermediate spin states. The length in this lemma counts site factors,
so it is L for periodic ends and 2L for open ends. -/
theorem fused_of_paths {κ : Type*} [Fintype κ]
    {b : ι → ι → κ → ℂ → ℂ} {f : ι → ι → κ → Fin N → ℂ → ℂ}
    {v : ι → ℂ} {E H : ℝ} {u₀ v₀ : ℝ} {y : ℝ → ℝ}
    (hb : ∀ i j k, DiscBound N D R (b i j k))
    (hf : ∀ i j k l, DiscBound 1 C R (f i j k l))
    (hκ : (Fintype.card κ : ℝ) ≤ Real.exp (E*N))
    (hι : (Fintype.card ι : ℝ) ≤ Real.exp (H*N))
    (hv : ∃ i, v i ≠ 0) (g : ℂ → ℂ) (U : Set ℂ)
    (hu : ∀ x ∈ Icc u₀ v₀, (y x:ℂ) ∈ U)
    (he : ∀ z ∈ U, ∀ i,
       ∑ j, (∑ k, b i j k z * ∏ l, f i j k l z) * v j = g z * v i)
    (hp : ∀ x ∈ Icc u₀ v₀, InversionAt N (H+(E+(D+C))) (g (y x))) :
    ∃ A, FusedFactor N (H+(E+(D+C))) R y u₀ v₀ A ∧ Set.EqOn A g U := by
  have hT : ∀ i j, DiscBound N (E+(D+C)) R (fun z => ∑ k, b i j k z * ∏ l, f i j k l z) := by
    intro i j
    exact DiscBound.sum (f := fun k z => b i j k z * ∏ l, f i j k l z)
      (fun k => DiscBound.path (hb i j k) (hf i j k)) hκ
  obtain ⟨A,hA,ha⟩ := DiscBound.eigenvalue
    (T := fun i j z => ∑ k, b i j k z * ∏ l, f i j k l z) hT hι hv
  have h : Set.EqOn A g U := fun z hz => ha z (g z) (he z hz)
  refine ⟨A, ⟨hA.1, hA.2, ?_⟩, h⟩
  intro x hx
  rw [h (hu x hx)]
  exact hp x hx

#print axioms fused_of_paths
#print axioms DiscBound.path
#print axioms DiscBound.sum
#print axioms DiscBound.eigenvalue
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
