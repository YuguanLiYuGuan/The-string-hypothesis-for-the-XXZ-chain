import StringsIX.LapLimit
import StringsIX.JoinSobolev

/-! Convergence in measure on disks identifies the source even after
subtracting different normalization constants at different lengths. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 265000

variable {A B : ℕ → ℂ → ℝ} {u v : ℂ → ℝ}

def OnDisks (A : ℕ → ℂ → ℝ) (u : ℂ → ℝ) :=
  ∀ r : ℕ, TendstoInMeasure (window r) A atTop u

theorem OnDisks.comp (h : OnDisks A u) {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) : OnDisks (A ∘ j) u :=
  fun r => (h r).comp hj

/-- Extract both almost everywhere limits on the same disk. The limit
of the differences, which are constants there, must be constant there. -/
theorem difference_limits (ha : OnDisks A u) (hb : OnDisks B v) {c : ℕ → ℝ}
    (hc : ∀ n, ∀ᵐ x ∂volume, A n x = B n x + c n) (r : ℕ) :
    ∃ j : ℕ → ℕ, ∀ᵐ x ∂volume, x ∈ closedBall (0:ℂ) r →
      Tendsto (c ∘ j) atTop (𝓝 (u x - v x)) := by
  obtain ⟨s,hs,ha'⟩ := (ha r).exists_seq_tendsto_ae
  obtain ⟨t,ht,hb'⟩ := ((hb r).comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s ∘ t,?_⟩
  have hu := (ae_restrict_iff' measurableSet_closedBall).mp ha'
  have hv := (ae_restrict_iff' measurableSet_closedBall).mp hb'
  filter_upwards [hu,hv,ae_all_iff.mpr hc] with x hx hy hz hR
  apply (((hx hR).comp ht.tendsto_atTop).sub (hy hR)).congr'
  apply Eventually.of_forall
  intro n
  change A (s (t n)) x - B (s (t n)) x = c (s (t n))
  rw [hz,add_sub_cancel_left]

theorem OnDisks.difference (ha : OnDisks A u) (hb : OnDisks B v) {c : ℕ → ℝ}
    (hc : ∀ n, ∀ᵐ x ∂volume, A n x = B n x + c n) :
    ∃ C : ℝ, ∀ᵐ x ∂volume, u x = v x + C := by
  choose j hj using difference_limits ha hb hc
  have h := ae_all_iff.mpr hj
  obtain ⟨x,hx⟩ := h.exists
  refine ⟨u x - v x,?_⟩
  filter_upwards [h] with y hy
  obtain ⟨r,hr⟩ := exists_nat_gt (max (dist x 0) (dist y 0))
  have he := tendsto_nhds_unique (hx r (mem_closedBall.mpr (le_max_left _ _ |>.trans hr.le)))
    (hy r (mem_closedBall.mpr (le_max_right _ _ |>.trans hr.le)))
  rw [he]
  ring

variable {K : ℂ → Point → ℝ} {H : ℂ → ℂ → Point → ℝ} {R : ℂ → ℂ} {α : ℝ}
    {μ : ℕ → Measure Point} {ρ : FiniteMeasure (OnePoint ℂ)}

theorem sobolev_disks (hw : SobolevLimit K H μ ρ) :
    OnDisks (fun n w => ∫ z, K w z ∂μ n) (limitPotential ρ K) := by
  intro r
  have h₁ := (hw 1 1 le_rfl (by norm_num) r (fun _ => 0) 0 tendsto_const_nhds).2.2.1
  simp only [add_zero] at h₁
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h₁

def Sobolev (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ) :=
  ∀ {μ : ℕ → Measure Point} {ρ : FiniteMeasure (OnePoint ℂ)}
    (hm : ∀ n, IsFiniteMeasure (μ n)),
    Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ρ) → SobolevLimit K H μ ρ

theorem Formula.weak_of_disks (hf : Formula K R α) (hs : Sobolev K H)
    (hi : ∀ n, IsFiniteMeasure (μ n))
    (hm : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (mass ρ)))
    (hc : ∀ n, ∃ c : ℝ, ∀ᵐ w ∂volume, (∫ z, K w z ∂μ n) = B n w + c)
    (hb : OnDisks B (limitPotential ρ K)) :
    Tendsto (fun n => onSphere (μ n) (hi n)) atTop (𝓝 ρ) := by
  choose c he using hc
  apply tendsto_of_subseq_tendsto
  intro i hi'
  obtain ⟨ν,j,hj,hw,hν⟩ := sphere_subsequence (fun n => onSphere (μ (i n)) (hi (i n)))
    (c:=mass ρ) ((hm.comp hi').congr' (Eventually.of_forall fun n => (sphere_mass _).symm))
  have ha := sobolev_disks (hs (μ:=fun n => μ (i (j n))) (fun n => hi _) hw)
  obtain ⟨C,hC⟩ := ha.difference (hb.comp (hi'.comp hj.tendsto_atTop))
    (c:=fun n => c (i (j n))) (fun n => he _)
  have h : ν = ρ := hf.unique hν hC
  exact ⟨j,h ▸ hw⟩

def DiskLimit (K : ℂ → Point → ℝ) (μ : ℕ → Measure Point)
    (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ c : ℕ → ℝ, OnDisks (fun n w => (∫ z, K w z ∂μ n) - c n) (limitPotential ρ K)

/-- Known total mass is enough. From convergence in measure up to
constants, recover weak convergence and hence the Sobolev limits of the
potentials in the fixed normalization, including moving translations. -/
theorem Formula.disks_iff (hf : Formula K R α) (hs : Sobolev K H)
    (hi : ∀ n, IsFiniteMeasure (μ n))
    (hm : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (mass ρ))) :
    DiskLimit K μ ρ ↔ (Tendsto (fun n => onSphere (μ n) (hi n)) atTop (𝓝 ρ) ∧
      SobolevLimit K H μ ρ) := by
  constructor
  · rintro ⟨c,h⟩
    have hw := hf.weak_of_disks (B:=fun n w => (∫ z, K w z ∂μ n) - c n) hs hi hm
      (fun n => ⟨c n,ae_of_all _ fun _ => (sub_add_cancel _ _).symm⟩) h
    exact ⟨hw,hs hi hw⟩
  rintro ⟨_,h⟩
  refine ⟨fun _ => 0,?_⟩
  simpa only [sub_zero] using sobolev_disks h

theorem Formula.normalized_disks (hf : Formula K R α) (hs : Sobolev K H)
    {L M d : ℕ → ℕ} {F : ℕ → ℂ → ℂ} {C : ℕ → ℝ}
    (h : ∀ n, PotentialIdentity (L n) (M n) (d n) (F n) K (μ n))
    (ha : ∀ n w, AnalyticAt ℂ (F n) w) (hn : ∀ n, F n ≠ 0)
    (hm : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 (mass ρ)))
    (hb : OnDisks (fun n w => normalizedLog (L n) (d n) (F n) w + C n)
      (limitPotential ρ K)) :
    Tendsto (fun n => onSphere (μ n) (h n).1) atTop (𝓝 ρ) ∧ SobolevLimit K H μ ρ := by
  have hm' := hm.congr' (Eventually.of_forall fun n => (h n).2.1.symm)
  refine (hf.disks_iff hs (fun n => (h n).1) hm').mp ?_
  obtain ⟨c,hc⟩ := ae_integral_log h ha hn
  refine ⟨fun n => c n - C n,?_⟩
  intro r
  apply (hb r).congr_left
  intro n
  refine Eventually.filter_mono (show ae (window r) ≤ ae volume from ae_restrict_le) ?_
  filter_upwards [hc] with w hw
  simp only [normalizedLog,hw n]
  ring

theorem rational_regular : Sobolev planeKernel planeDifferential :=
  fun hi hw => rational_sobolev hi hw

theorem sine_regular : Sobolev (projectedKernel unwind) (differential unwind) :=
  fun hi hw => sine_sobolev hi hw

theorem hyperbolic_regular : Sobolev (projectedKernel id) (differential id) :=
  fun hi hw => hyperbolic_sobolev hi hw

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.OnDisks.comp
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.difference_limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.OnDisks.difference
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sobolev_disks
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.weak_of_disks
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.disks_iff
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.normalized_disks
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.rational_regular
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sine_regular
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.hyperbolic_regular
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
