import StringsIX.RatDifferentTaylor

/-! §4, coefficient comparison. Two paths have the same lower
derivatives. When composing with a holomorphic scalar function, the
difference at the first unconstrained order is multiplied by the
ordinary derivative. The paths may have complex values. -/
noncomputable section
namespace XXZ.StringsIX.Column
open Filter Finset
open scoped Topology
set_option maxHeartbeats 1200000
variable {X Y : ℝ → ℂ} {F : ℂ → ℂ}

theorem chain_at (hx : AnalyticAt ℝ X 0) (hf : AnalyticAt ℂ F (X 0)) (n : ℕ) :
    iteratedDeriv (n+1) (F ∘ X) 0 =
      (∑ i ∈ range n, (n.choose i:ℂ) * iteratedDeriv (i+1) X 0 *
        iteratedDeriv (n-i) (deriv F ∘ X) 0) +
      iteratedDeriv (n+1) X 0 * deriv F (X 0) := by
  have hd : deriv (F ∘ X) =ᶠ[𝓝 0] deriv X * (deriv F ∘ X) := by
    filter_upwards [hx.eventually_analyticAt,
      hx.continuousAt.eventually hf.eventually_analyticAt] with r hr hr'
    exact (hr'.differentiableAt.hasDerivAt.scomp r hr.differentiableAt.hasDerivAt).deriv
  have hu : AnalyticAt ℝ (deriv F ∘ X) 0 := hf.deriv.restrictScalars.comp hx
  rw [iteratedDeriv_succ',hd.iteratedDeriv_eq n,iteratedDeriv_mul hx.deriv.contDiffAt hu.contDiffAt,
    sum_range_succ]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero,
    Function.comp_apply,iteratedDeriv_succ']

theorem compose (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0)
    (hf : AnalyticAt ℂ F (X 0)) (n : ℕ) (hn : 0 < n)
    (he : ∀ k < n, iteratedDeriv k X 0 = iteratedDeriv k Y 0) :
    iteratedDeriv n (F ∘ X) 0 - iteratedDeriv n (F ∘ Y) 0 =
      (iteratedDeriv n X 0 - iteratedDeriv n Y 0) * deriv F (X 0) := by
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    have hxy : X 0 = Y 0 := by simpa using he 0 hn
    have hg : AnalyticAt ℂ F (Y 0) := hxy ▸ hf
    cases n with
    | zero => omega
    | succ n =>
      rw [chain_at hx hf,chain_at hy hg,← hxy,sub_mul]
      suffices hh : ∀ i ∈ range n,
          (n.choose i:ℂ) * iteratedDeriv (i+1) X 0 * iteratedDeriv (n-i) (deriv F ∘ X) 0 =
          (n.choose i:ℂ) * iteratedDeriv (i+1) Y 0 * iteratedDeriv (n-i) (deriv F ∘ Y) 0 by
        rw [sum_congr rfl hh,add_sub_add_left_eq_sub]
      intro i hi
      have hl := mem_range.mp hi
      have h' := ih (n-i) (by omega) hf.deriv (by omega) (fun k hk => he k (by omega))
      rw [he (n-i) (by omega),sub_self,zero_mul] at h'
      rw [he (i+1) (by omega),sub_eq_zero.mp h']

#print axioms chain_at
#print axioms compose
end XXZ.StringsIX.Column
end
