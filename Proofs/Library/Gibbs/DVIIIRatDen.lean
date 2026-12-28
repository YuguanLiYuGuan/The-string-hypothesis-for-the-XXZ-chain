import AnnalsGibbs.DVIIIRatV

/-! The small positive angle meets every shifted sine condition. The auxiliary density tends to the binomial weight in the rational basis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (flipD)
variable {m : ℕ} {w : ℂ} {t x : ℝ}

open Line

theorem valid_near (m : ℕ) (ht : |t| < 1) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Valid m false a (a*t) := by
  have hd : 0 < (m:ℝ)+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos Real.pi_pos hd))] with a ha hb
  have hp : 0 < a := ha
  have hm : ((m:ℝ)+1)*a < Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp hb
  have hs (k : ℕ) (hk : 0 < k) (hl : k ≤ m+1) : 0 < Real.sin (k*a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl : (k:ℝ) ≤ m+1) hp.le).trans_lt hm)
  refine ⟨fun k hk hl => (hs k hk hl).ne',?_,?_⟩
  · intro j hj
    simp only [parity,Bool.false_eq_true,ite_false,one_mul,←Nat.cast_succ]
    exact mul_pos (hs _ (by omega) (by omega)) (hs _ (by omega) (by omega))
  intro k hk hl y hy
  have ht' : |a*t| < a := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_lt_of_lt_one_right hp ht
  have he := abs_lt.mp (hy.trans_lt ht')
  have hl' := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ m by exact_mod_cast hl) hp.le
  have hk' := le_mul_of_one_le_left hp.le (show (1:ℝ) ≤ k by exact_mod_cast hk)
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

theorem sin_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a : ℝ => Real.sin (b*a) / a) (𝓝[>] 0) (𝓝 b) := by
  have h : Tendsto (fun a : ℝ => b*a) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous (fun a : ℝ => b*a) := continuous_const.mul continuous_id
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (mul_pos hb (show 0<a from ha)).ne'
  have hh := (Real.tendsto_sin_div_nhdsNE_zero.comp h).mul (tendsto_const_nhds (x:=b))
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  change Real.sin (b*a) / (b*a) * b = _
  have hn : a ≠ 0 := (show 0<a from ha).ne'
  field_simp

theorem ratio_sq (a b : ℝ) : a / b = b*a / b^2 := by
  by_cases e : b = 0
  · simp [e]
  field_simp

theorem den_limit (m : ℕ) (k : ℕ) (hk : k ≤ m) :
    Tendsto (fun a : ℝ => density m false a k) (𝓝[>] 0) (𝓝 (den m k)) := by
  induction k with
  | zero =>
    simp only [density,den,range_zero,prod_empty]
    exact tendsto_const_nhds
  | succ j ih =>
    have hj : 0 < ((j+1:ℕ):ℝ) := by positivity
    have hm : 0 < ((m-j:ℕ):ℝ) := by exact_mod_cast (show 0 < m-j by omega)
    have hr := (sin_limit hm).div (sin_limit hj) hj.ne'
    rw [show den m (j+1) = den m j * (((m-j:ℕ):ℝ)/((j+1:ℕ):ℝ)) by rw [den,prod_range_succ,den]]
    apply ((ih (by omega)).mul hr).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hn := (show 0 < a from ha).ne'
    simp only [density,parity,Bool.false_eq_true,ite_false,one_mul,←Nat.cast_succ]
    congr 1
    simp only [Pi.div_apply, div_div_div_cancel_right₀ hn, Nat.succ_eq_add_one]
    exact ratio_sq _ _

#print axioms valid_near
#print axioms sin_limit
#print axioms ratio_sq
#print axioms den_limit
end XXZ.AnnalsGibbs.Product.Rational
end