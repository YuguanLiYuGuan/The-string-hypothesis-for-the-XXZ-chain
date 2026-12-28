import ZeroEnds

/-! Real positive amplitude and exponential error at fixed real parameters,
for the path integral itself. This argument needs no trace identity. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Original

def normalizedPaths (b Δ z : ℝ) (n : ℕ) : ℝ :=
  (pathPartition b Δ z n).re / Real.exp ((n:ℝ) * (Real.log (lambda b Δ z) - z/2))

theorem normalized_coe (b Δ z : ℝ) (n : ℕ) :
    (normalizedPaths b Δ z n : ℂ) =
      pathPartition b Δ z n / (Real.exp ((n:ℝ) * (Real.log (lambda b Δ z) - z/2)) : ℂ) := by
  rw [normalizedPaths, Complex.ofReal_div]
  exact congrArg (· / _) (Complex.ext rfl (path_positive b Δ z n).2.symm)

theorem path_amplitude (b Δ z : ℝ) :
    ∃ A C γ : ℝ, 0 < A ∧ 0 < C ∧ 0 < γ ∧ ∀ n : ℕ, 0 < n →
      |normalizedPaths b Δ z n - A| ≤ C * Real.exp (-γ * n) := by
  by_cases hb : b = 0
  · subst b
    refine ⟨1,1,1,one_pos,one_pos,one_pos,?_⟩
    rintro (_ | n) hn
    · contradiction
    rw [normalizedPaths,path_zero_value,Complex.ofReal_re,
      div_self (Real.exp_pos _).ne',sub_self,abs_zero]
    positivity
  obtain ⟨A,hA,C,q,hC,hq,hq',he⟩ := path_asymptotic hb Δ z
  have ht : Tendsto (fun n : ℕ => (normalizedPaths b Δ z n : ℂ)) atTop (𝓝 A) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
    rw [mul_zero] at ht'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    · exact .of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [normalized_coe]
      exact he n hn
  have hr : Tendsto (normalizedPaths b Δ z) atTop (𝓝 A.re) :=
    (Complex.continuous_re.tendsto _).comp ht
  have hc : (A.re : ℂ) = A :=
    tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp hr) ht
  have hp : 0 ≤ A.re := ge_of_tendsto' hr fun n =>
    (div_pos (path_positive b Δ z n).1 (Real.exp_pos _)).le
  refine ⟨A.re,C,-Real.log q,hp.lt_of_ne (fun h => hA (by rw [← hc,← h,Complex.ofReal_zero])),
    hC,neg_pos.mpr (Real.log_neg hq hq'),?_⟩
  intro n hn
  rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sub,normalized_coe,hc,neg_neg,
    mul_comm (Real.log q),Real.exp_nat_mul (Real.log q), Real.exp_log hq]
  exact he n hn

end XXZ.AnnalsGibbs.Original
