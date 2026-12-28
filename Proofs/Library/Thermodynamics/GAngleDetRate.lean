import XXZ.PhaseFourGAngleDetSeries
import XXZ.PhaseFourGAngleDetSubsets

/-! Step 70 determinant §6. The remaining rational input is written
with the actual density integrals on one side of (21). -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

def rationalDetValue (p s : ℕ) :=
  -2*log (sin (π*((p:ℝ)/s))) +
  detIntegral ((p:ℝ)/s) (rationalRow ((p:ℝ)/s) s) + (s:ℝ)/4 * centerEnergy p s

theorem rational_reduced_approx {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) :
    ∃ p s : ℕ → ℕ, Tendsto (fun i => (p i:ℝ)/s i) atTop (𝓝 α) ∧
      ∀ᶠ i in atTop, 0 < p i ∧ 2*p i < s i ∧ Nat.Coprime (p i) (s i) := by
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto α
  let p := fun i => (q i).num.natAbs
  let s := fun i => (q i).den
  have he : ∀ᶠ i in atTop, (q i:ℝ) = (p i:ℝ)/s i := by
    filter_upwards [hq.eventually (lt_mem_nhds hα.1)] with i hi
    have hnum := Rat.num_nonneg.mpr ((Rat.cast_nonneg (K:=ℝ)).mp hi.le)
    rw [Rat.cast_def]
    simp only [p,s,Nat.cast_natAbs,abs_of_nonneg hnum]
  have hb := hq.congr' he
  refine ⟨p,s,hb,?_⟩
  filter_upwards [hb.eventually (Ioo_mem_nhds hα.1 hα.2)] with i hi
  have hs : 0 < (s i:ℝ) := by exact_mod_cast (q i).den_pos
  have hp : 0 < (p i:ℝ) := (div_pos_iff_of_pos_right hs).mp hi.1
  have hl := (div_lt_div_iff₀ hs (by norm_num : (0:ℝ)<2)).mp hi.2
  refine ⟨by exact_mod_cast hp,?_,(q i).reduced⟩
  exact_mod_cast (show 2*(p i:ℝ) < s i by linarith)

theorem detIntegral_G_of_rational {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (h21 : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      rationalRate p s = rationalDetValue p s) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α := by
  obtain ⟨p,s,hb,hq⟩ := rational_reduced_approx hα
  refine detIntegral_identify ⟨hα.1,by linarith [hα.2]⟩ hi hb ?_ ?_
  · filter_upwards [hq] with i h
    exact ⟨h.1,by have := h.2.1; omega,h.2.2⟩
  · filter_upwards [hq] with i h
    exact h21 _ _ h.1 h.2.1 h.2.2

theorem detIntegral_G_of_numerator {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (N : ℕ → ℕ → ℝ → ℝ)
    (hN : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      ∀ z : ℝ, 0 < z → N p s z / sinh (s*z) = sinhSum s (bCoeff p s) z)
    (hI : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      (∫ z in Ioi (0:ℝ), N p s z / sinh (s*z)^3 / z) = rationalDetValue p s) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α := by
  refine detIntegral_G_of_rational hα hi ?_
  intro p s hp hs hr
  have hps : p < s := by omega
  exact (G_rational_integral hp hps).2.trans
    ((G_of_numerator hp hps (hN p s hp hs hr)).2.symm.trans (hI p s hp hs hr))

theorem windowIntegral_G_of_rational {ι : Type*} {l : Filter ι}
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (h21 : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      rationalRate p s = rationalDetValue p s)
    {τ : ι → ℕ → Measure ℝ} (hτ : ∀ i n, τ i n ≤ (ordinaryRow α n).positive)
    (hL : Tendsto (fun i => retainedMass (ordinaryRow α) (τ i)) l (𝓝 1)) :
    Tendsto (fun i => -2*log (sin (π*α)) + windowIntegral α (ordinaryRow α) (τ i))
      l (𝓝 (G α)) := by
  rw [← detIntegral_G_of_rational hα hi h21]
  exact (remove_windows_of_retainedMass ⟨hα.1,by linarith [hα.2]⟩ hi hτ hL).const_add _

end XXZ.Step70.Angles
end

/-! Step 70 determinant (2), (3), (15) and §6. The finite-branch
estimates are explicit hypotheses. At each fixed window a vanishing
fraction of exceptional branches suffices for the convergence of the mean. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

def detOmega (t : ℝ) := t * (1 + log (1/t))

theorem detOmega_continuous : Continuous detOmega := by
  have h : detOmega = fun t => t - t*log t := by
    ext t
    rw [detOmega,one_div,log_inv]
    ring
  rw [h]
  exact continuous_id.sub continuous_mul_log

theorem detOmega_zero : detOmega 0 = 0 := by simp [detOmega]

section Branch
variable {Ω : Type*} [Fintype Ω]

def branchMean (f : Ω → ℝ) := (∑ k, f k)/(Fintype.card Ω:ℝ)
def fraction (E : Finset Ω) := (E.card:ℝ)/(Fintype.card Ω:ℝ)

theorem branchMean_bound [Nonempty Ω] (f : Ω → ℝ) (a : ℝ) {B δ : ℝ}
    (hB : ∀ k, |f k| ≤ B) (hδ : 0 ≤ δ) (E : Finset Ω)
    (hE : ∀ k, k ∉ E → |f k - a| ≤ δ) :
    |branchMean f - a| ≤ δ + (B+|a|)*fraction E := by
  classical
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have he : branchMean f - a = (∑ k, (f k-a))/(Fintype.card Ω:ℝ) := by
    rw [branchMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  have hm (k : Ω) : |f k - a| ≤ δ + if k ∈ E then B+|a| else 0 := by
    split
    · linarith [abs_sub (f k) a,hB k]
    · simpa using hE k ‹_›
  rw [he,abs_div,abs_of_pos hc]
  have hu := (Finset.abs_sum_le_sum_abs (fun k => f k-a) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hm k))
  refine (div_le_div_of_nonneg_right hu hc.le).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_filter,show Finset.univ.filter (· ∈ E) = E by ext k; simp,
    Finset.sum_const,nsmul_eq_mul,fraction]
  field_simp

end Branch

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

theorem branchMean_tendsto_windows (f : ∀ n, Ω n → ℝ)
    {A β : ℕ → ℝ} {a B C : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 0))
    (h2 : ∀ᶠ n in atTop, ∀ k, |f n k| ≤ B)
    (h15 : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ E : ∀ n, Finset (Ω n),
      Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ k, k ∉ E n → |f n k - A i| ≤ C * detOmega (β i) + δ) :
    Tendsto (fun n => branchMean (f n)) atTop (𝓝 a) := by
  have ht : Tendsto (fun i => C * detOmega (β i)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,detOmega_zero,mul_zero] using
      ((detOmega_continuous.tendsto 0).comp hβ).const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/4 := by positivity
  obtain ⟨i,hi,hj⟩ := ((Metric.tendsto_nhds.mp hA (ε/4) hd).and
    (ht.eventually (gt_mem_nhds hd))).exists
  obtain ⟨E,hE,hg⟩ := h15 i (ε/4) hd
  have hu : Tendsto (fun n => (B+|a|)*fraction (E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (B+|a|)
  filter_upwards [h2,hg,hu.eventually (gt_mem_nhds hd)] with n hb hn hu'
  have hv : ∀ k, k ∉ E n → |f n k - a| ≤ 3*(ε/4) := by
    intro k hk
    change C * detOmega (β i) < ε/4 at hj
    rw [Real.dist_eq] at hi
    linarith [abs_sub_le (f n k) (A i) a,hn k hk]
  rw [Real.dist_eq]
  have hf := branchMean_bound (f n) a hb (by positivity : 0 ≤ 3*(ε/4)) (E n) hv
  change (B+|a|)*fraction (E n) < ε/4 at hu'
  linarith

theorem determinant_rate_of_windows {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (h21 : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      rationalRate p s = rationalDetValue p s)
    {τ : ℕ → ℕ → Measure ℝ} (hτ : ∀ i n, τ i n ≤ (ordinaryRow α n).positive)
    (hL : Tendsto (fun i => windowLoss (ordinaryRow α) (τ i)) atTop (𝓝 0))
    (f : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ) {B C : ℝ}
    (h2 : ∀ᶠ n in atTop, ∀ k, |f n k| ≤ B)
    (h3 : Tendsto (fun n => rate n - (-2*log (sin (π*α)) + branchMean (f n)))
      atTop (𝓝 0))
    (h15 : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ E : ∀ n, Finset (Ω n),
      Tendsto (fun n => fraction (E n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ k, k ∉ E n →
        |f n k - windowIntegral α (ordinaryRow α) (τ i)| ≤
          C * detOmega (windowLoss (ordinaryRow α) (τ i)) + δ) :
    Tendsto rate atTop (𝓝 (G α)) := by
  have hw := remove_windows ⟨hα.1,by linarith [hα.2]⟩ hi hτ hL
  have hm := branchMean_tendsto_windows f hw hL h2 h15
  have ht := h3.add (hm.const_add (-2*log (sin (π*α))))
  simpa only [zero_add,sub_add_cancel,detIntegral_G_of_rational hα hi h21] using ht

end XXZ.Step70.Angles
end
