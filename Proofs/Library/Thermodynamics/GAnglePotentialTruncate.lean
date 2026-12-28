import XXZ.PhaseFourGAnglePotentialMetric

/-! Step 70, step70_assignment.md §3. On the cylinder itself,
compare the exact finite potential to the one with the logarithm
cut off at a fixed height. The finite exceptional set is counted
with multiplicities. Weak convergence controls the truncated
potentials uniformly on compact sets. -/
noncomputable section
open Set Metric Real Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Assignment Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

def truncatedU (R : ℝ) (μ : Measure Cylinder) (p : Cylinder) :=
  -(∫ w, truncated R (p-w) ∂μ)/2

def atom (s : Multiset Cylinder) (i : Fin s.toList.length) := s.toList[i.val]

theorem atom_sum (s : Multiset Cylinder) (g : Cylinder → ℝ) :
    (s.map g).sum = ∑ i, g (atom s i) := by
  rw [← Fin.sum_ofFn]
  unfold atom
  rw [List.ofFn_getElem_eq_map]
  change _ = (Multiset.map g (↑s.toList)).sum
  rw [Multiset.coe_toList]

variable {n : ℕ} {R M : ℝ} {s : Multiset Cylinder} {p q : Cylinder}

theorem empirical_integral (g : Cylinder → ℝ) :
    (∫ w, g w ∂(empirical n s:Measure Cylinder)) = (∑ i, g (atom s i))/(n:ℝ) := by
  rw [empirical_eval,smul_eq_mul,atom_sum,div_eq_mul_inv,mul_comm]

theorem finite_truncation (hn : 0 < n) (hr : minRadius n ≤ R) (hR : R ≤ exp (-2))
    {B : Finset (Cylinder × ℝ)}
    (hc : ∀ d ∈ exceptionalDiscs Finset.univ (atom s) n R, ∃ b ∈ B,
      closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2))
    (hp : ∀ b ∈ B, p ∉ closedBall b.1 (5*b.2))
    (hd : ∀ i, minRadius n ≤ dist (atom s i) p) :
    |truncatedU R (empirical n s) p-U (empirical n s) p.1 p.2| ≤ (-1/log R)/2 := by
  have h0 : 0 < minRadius n := exp_pos _
  have h1 : R ≤ 1 := hR.trans (exp_le_one_iff.mpr (by norm_num))
  have h2 (i : Fin s.toList.length) :
      0 ≤ remainder (p-atom s i)-truncated R (p-atom s i) ∧
        remainder (p-atom s i)-truncated R (p-atom s i) ≤ logCut R (dist (atom s i) p) := by
    have hn' : 0 < dist (atom s i) p := h0.trans_le (hd i)
    rw [dist_comm,dist_eq_norm]
    exact truncated_error (h0.trans_le hr) h1 (sub_ne_zero.mpr (dist_pos.mp hn').symm)
  have hv := truncation_uncovered hc (Nat.cast_pos.mpr hn) hr hR hp (fun i _ => hd i)
  have hs : (∑ i, (remainder (p-atom s i)-truncated R (p-atom s i)))/(n:ℝ) ≤ -1/log R :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => (h2 i).2))
      (Nat.cast_nonneg n)).trans hv
  have hh : 0 ≤ (∑ i, (remainder (p-atom s i)-truncated R (p-atom s i)))/(n:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => (h2 i).1)) (Nat.cast_nonneg n)
  rw [Finset.sum_sub_distrib,sub_div] at hs hh
  rw [truncatedU,U,empirical_integral,empirical_integral,Prod.mk.eta,abs_le]
  constructor <;> linarith

theorem truncated_bound (hr : 0 < R) (p : Cylinder) :
    ‖truncated R p‖ ≤ |log (R/4)| + log (max (R/4) 2) := by
  have hp : 0 < R/4 := by positivity
  have h0 := log_le_log hp (le_max_left _ (amplitude p))
  have h1 := log_le_log (hp.trans_le (le_max_left _ (amplitude p)))
    (max_le_max le_rfl (amplitude_le p))
  have h2 : 0 ≤ log (max (R/4) 2) := log_nonneg
    ((show (1:ℝ) ≤ 2 by norm_num).trans (le_max_right _ _))
  rw [truncated,Real.norm_eq_abs,abs_neg,abs_le]
  constructor <;> linarith [neg_le_abs (log (R/4)),abs_nonneg (log (R/4))]

theorem truncated_continuous (hr : 0 < R) (p : Cylinder) :
    Continuous (fun z : Cylinder => truncated R (p-z)) :=
  (truncated_uniform hr).continuous.comp (continuous_const.sub continuous_id)

theorem truncated_integrable (hr : 0 < R) (μ : Measure Cylinder) [IsFiniteMeasure μ]
    (p : Cylinder) : Integrable (fun z : Cylinder => truncated R (p-z)) μ :=
  (integrable_const _).mono' (truncated_continuous hr p).aestronglyMeasurable
    (Eventually.of_forall (fun z => truncated_bound hr (p-z)))

theorem truncated_equicontinuous (hr : 0 < R) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : Cylinder, dist p q < δ →
      ∀ μ : Measure Cylinder, IsFiniteMeasure μ → μ.real univ ≤ M →
        dist (truncatedU R μ p) (truncatedU R μ q) ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (truncated_uniform hr) (ε/M) (div_pos hε hM)
  refine ⟨δ,hδ,?_⟩
  intro p q hpq μ hμ hm
  have he (z : Cylinder) : ‖truncated R (p-z)-truncated R (q-z)‖ ≤ ε/M := by
    rw [← dist_eq_norm]
    exact (hu (by rwa [dist_sub_right])).le
  have hi := norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall he)
  rw [integral_sub (truncated_integrable hr μ p) (truncated_integrable hr μ q)] at hi
  have h1 := hi.trans (mul_le_mul_of_nonneg_left hm (div_pos hε hM).le)
  rw [div_mul_cancel₀ _ hM.ne',Real.norm_eq_abs,abs_le] at h1
  rw [Real.dist_eq,truncatedU,truncatedU,abs_le]
  constructor <;> linarith

theorem truncated_weak {μ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (hw : Tendsto μ atTop (𝓝 ν)) (hr : 0 < R) (p : Cylinder) :
    Tendsto (fun n => truncatedU R (μ n) p) atTop (𝓝 (truncatedU R ν p)) := by
  let T := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Cylinder => truncated R (p-z)) (truncated_continuous hr p)
    (|log (R/4)|+log (max (R/4) 2)) (fun z => truncated_bound hr (p-z))
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw T).neg).div_const 2

theorem truncated_weak_uniform {μ : ℕ → FiniteMeasure Cylinder} {ν : FiniteMeasure Cylinder}
    (hw : Tendsto μ atTop (𝓝 ν)) (hr : 0 < R) (hM : 0 < M)
    (hμ : ∀ᶠ n in atTop, (μ n:Measure Cylinder).real univ ≤ M)
    (hν : (ν:Measure Cylinder).real univ ≤ M)
    {K : Set Cylinder} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => truncatedU R (μ n)) (truncatedU R ν) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := truncated_equicontinuous hr hM (show 0 < ε/4 by positivity)
  obtain ⟨S,_,hf,hsub⟩ := finite_cover_balls_of_compact hK hδ
  have hpt : ∀ᶠ n in atTop, ∀ p ∈ S,
      dist (truncatedU R (μ n) p) (truncatedU R ν p) < ε/4 := by
    refine hf.eventually_all.mpr ?_
    intro p _
    exact Metric.tendsto_nhds.mp (truncated_weak hw hr p) _ (by positivity)
  filter_upwards [hμ,hpt] with n hn h3 p hp
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hsub hp)
  have h4 := hd p q (mem_ball.mp hpq) ν inferInstance hν
  have h5 := hd p q (mem_ball.mp hpq) (μ n) inferInstance hn
  have h6 := h3 q hq
  rw [dist_comm] at h5 h6
  exact (dist_triangle _ (truncatedU R ν q) _).trans_lt
    ((add_le_add h4 (dist_triangle _ (truncatedU R (μ n) q) _)).trans_lt (by linarith))

end XXZ.Step70.Angles.Potential
end
