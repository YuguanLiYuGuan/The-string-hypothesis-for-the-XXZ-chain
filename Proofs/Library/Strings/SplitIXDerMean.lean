import StringsIX.Large

/-! Absolute mean convergence on compact subsets of an open set. Each
sample has a bound valid throughout the compact set, with its weight
already included. Weights may vanish. This estimate implies both uniform
control of pointwise absolute means and uniform convergence in probability. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open scoped Classical

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Prob.Weights ι}
  {U : Set ℂ} {F G : Sigma ι → ℂ → ℂ}


def InMean (w : Prob.Weights ι) (U : Set ℂ) (F : Sigma ι → ℂ → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
    ∃ a : ι L → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) < ε ∧
      ∀ i z, z ∈ K → w.p L i * ‖F ⟨L,i⟩ z‖ ≤ a i

theorem InMean.congr (hf : InMean w U F)
    (he : ∀ᶠ L in atTop, ∀ i, EqOn (F ⟨L,i⟩) (G ⟨L,i⟩) U) : InMean w U G := by
  intro K hku hk ε hε
  filter_upwards [hf K hku hk ε hε,he] with L h e
  obtain ⟨a,ha,hs,hm⟩ := h
  exact ⟨a,ha,hs,fun i z hz => by rw [← e i (hku hz)]; exact hm i z hz⟩

theorem InMean.add (hf : InMean w U F) (hg : InMean w U G) :
    InMean w U (fun n z => F n z + G n z) := by
  intro K hku hk ε hε
  filter_upwards [hf K hku hk _ (half_pos hε),hg K hku hk _ (half_pos hε)] with L h h'
  obtain ⟨a,ha,hs,hm⟩ := h
  obtain ⟨b,hb,ht,hn⟩ := h'
  refine ⟨fun i => a i + b i,fun i => add_nonneg (ha i) (hb i),?_,fun i z hz => ?_⟩
  · rw [Finset.sum_add_distrib]
    exact (add_lt_add hs ht).trans_eq (add_halves _)
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (w.pos L i)).trans
    ((mul_add _ _ _).trans_le (add_le_add (hm i z hz) (hn i z hz)))

theorem InMean.mul (hf : InMean w U F)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ L in atTop, ∀ i z, z ∈ K → ‖G ⟨L,i⟩ z‖ ≤ C) :
    InMean w U (fun n z => F n z * G n z) := by
  intro K hku hk ε hε
  obtain ⟨C,hC,hb'⟩ := hb K hku hk
  filter_upwards [hf K hku hk _ (div_pos hε hC),hb'] with L h h'
  obtain ⟨a,ha,hs,hm⟩ := h
  refine ⟨fun i => a i*C,fun i => mul_nonneg (ha i) hC.le,?_,fun i z hz => ?_⟩
  · rw [← Finset.sum_mul]
    exact (lt_div_iff₀ hC).mp hs
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (hm i z hz) (h' i z hz) (norm_nonneg _) (ha i)

theorem InMean.mul_const (hf : InMean w U F) (c : ℂ) :
    InMean w U (fun n z => F n z * c) := by
  refine InMean.mul (G := fun _ _ => c) hf (fun _ _ _ => ⟨‖c‖+1,by positivity,?_⟩)
  exact Eventually.of_forall fun _ _ _ _ => le_add_of_nonneg_right zero_le_one

theorem InMean.sub (hf : InMean w U F) (hg : InMean w U G) :
    InMean w U (fun n z => F n z - G n z) := by
  refine (hf.add (hg.mul_const (-1))).congr (Eventually.of_forall fun L i z _ => ?_)
  simp [sub_eq_add_neg]

theorem InMean.of_uniform
    (hf : ∀ K ⊆ U, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ i z, z ∈ K → ‖F ⟨L,i⟩ z‖ ≤ ε) : InMean w U F := by
  intro K hku hk ε hε
  filter_upwards [hf K hku hk _ (half_pos hε),w.total] with L h ht
  refine ⟨fun i => w.p L i * (ε/2),fun i => mul_nonneg (w.pos L i) (half_pos hε).le,?_,
    fun i z hz => mul_le_mul_of_nonneg_left (h i z hz) (w.pos L i)⟩
  rw [← Finset.sum_mul,ht,one_mul]
  exact half_lt_self hε

theorem InMean.absolute (hf : InMean w U F) (hu : IsOpen U) :
    TendstoLocallyUniformlyOn (fun (L : ℕ) z => ∑ i, w.p L i * ‖F ⟨L,i⟩ z‖)
      (fun _ => 0) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  intro K hku hk
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hf K hku hk ε hε] with L h z hz
  obtain ⟨a,ha,hs,hm⟩ := h
  rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg
    (fun i _ => mul_nonneg (w.pos L i) (norm_nonneg _)))]
  exact (Finset.sum_le_sum fun i _ => hm i z hz).trans_lt hs

theorem InMean.large (hf : InMean w U F) (hu : IsOpen U) :
    TendstoLocallyUniformlyOn F (fun _ => 0) (Prob.large w) U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  intro K hku hk
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  rw [Prob.eventually_iff,Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hf K hku hk _ (mul_pos hδ hε)] with L h
  obtain ⟨a,ha,hs,hm⟩ := h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Prob.pos w _ L)]
  apply (mul_lt_mul_iff_left₀ hε).mp
  unfold Prob.fail
  rw [Finset.sum_mul]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hs
  split
  · rw [zero_mul]; exact ha i
  next hi =>
    simp only [mem_ofPred_eq,not_forall,exists_prop,not_lt] at hi
    obtain ⟨z,hz,he⟩ := hi
    rw [dist_comm,dist_eq_norm,sub_zero] at he
    exact (mul_le_mul_of_nonneg_left he (w.pos L i)).trans (hm i z hz)


#print axioms XXZ.StringsIX.SplitIX.InMean.congr
#print axioms XXZ.StringsIX.SplitIX.InMean.add
#print axioms XXZ.StringsIX.SplitIX.InMean.mul
#print axioms XXZ.StringsIX.SplitIX.InMean.mul_const
#print axioms XXZ.StringsIX.SplitIX.InMean.sub
#print axioms XXZ.StringsIX.SplitIX.InMean.of_uniform
#print axioms XXZ.StringsIX.SplitIX.InMean.absolute
#print axioms XXZ.StringsIX.SplitIX.InMean.large
end XXZ.StringsIX.SplitIX
end
