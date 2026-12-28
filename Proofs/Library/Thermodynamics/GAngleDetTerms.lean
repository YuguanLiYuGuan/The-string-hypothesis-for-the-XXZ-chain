import XXZ.PhaseFourGAngleDetData

/-! Step 70 determinant (14)–(15), (19). Expand A as the one-point sum of
the endpoint terms and a double sum of two-point logarithmic integrals.
The endpoint terms inside each pair are independent of the first member
index. Summing that index gives exactly the length of the first row. -/
noncomputable section
open Real MeasureTheory Filter
namespace XXZ.Step70.Angles

def detSingle (α : ℝ) (r : DetRow) : ℝ :=
  2*(r.len:ℝ) * singleIntegral r.density (r.endpoint α)

def detMemberPair (α : ℝ) (r t : DetRow) (i j : ℕ) : ℝ :=
  let K := fun θ => pairIntegral r.density t.density θ (t.member α j)
  (K (r.member α i + 2*(π*α)) + K (r.member α i - 2*(π*α))) / 2 -
    K (r.endpoint α + π*α) - K (r.endpoint α - π*α)

def detPair (α : ℝ) (r t : DetRow) : ℝ :=
  ∑ i ∈ Finset.range r.len, ∑ j ∈ Finset.range t.len, detMemberPair α r t i j

def detIntegral (α : ℝ) (r : ℕ → DetRow) :=
  (∑' n : ℕ, detSingle α (r n)) + ∑' k : ℕ × ℕ, detPair α (r k.1) (r k.2)

def singleControl (C : ℝ) := 2*C * ∫ x, weightedSingle x ∂positiveAxis
def pairControl (C : ℝ) := 3*C^2 * ∫ z, weightedPair z ∂positivePair

variable {r t : DetRow} {C : ℝ}

theorem singleIntegrand_bound (h : r.Bounded C) (θ : ℝ) :
    ∀ᵐ x ∂positiveAxis, ‖r.density x * log (‖detX x θ‖)‖ ≤ (C*r.mass) * weightedSingle x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_mul,weightedSingle]
  exact (mul_le_mul (h.estimate x) (logDetX_bound hx θ) (abs_nonneg _)
    ((abs_nonneg _).trans (h.estimate x))).trans_eq (by ring)

theorem pairIntegrand_bound (h : r.Bounded C) (k : t.Bounded C) (θ ψ : ℝ) :
    ∀ᵐ z ∂positivePair, ‖r.density z.1 * t.density z.2 * logPair θ ψ z.1 z.2‖ ≤
      (C*r.mass*(C*t.mass)) * weightedPair z := by
  filter_upwards [positivePair_ae] with z hz
  have h1 := mul_le_mul (h.estimate z.1) (k.estimate z.2)
    (abs_nonneg _) ((abs_nonneg _).trans (h.estimate z.1))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,weightedPair]
  exact (mul_le_mul h1 (logPair_bound hz.1.le hz.2.1.le hz.2.2 _ _)
    (abs_nonneg _) (le_trans (by positivity) h1)).trans_eq (by ring)

theorem singleIntegrand_integrable (h : r.Bounded C) (θ : ℝ) :
    Integrable (fun x => r.density x * log ‖detX x θ‖) positiveAxis := by
  refine (weightedSingle_integrable.restrict.const_mul (C*r.mass)).mono'
    (h.measurable.mul ?_).aestronglyMeasurable (singleIntegrand_bound h θ)
  unfold detX
  fun_prop

theorem pairIntegrand_integrable (h : r.Bounded C) (k : t.Bounded C) (θ ψ : ℝ) :
    Integrable (fun z => r.density z.1 * t.density z.2 * logPair θ ψ z.1 z.2) positivePair :=
  (weightedPair_positive_integrable.const_mul (C*r.mass*(C*t.mass))).mono'
    (((h.measurable.comp measurable_fst).mul (k.measurable.comp measurable_snd)).mul
      (logPair_measurable θ ψ)).aestronglyMeasurable (pairIntegrand_bound h k θ ψ)

theorem detSingle_bound (h : r.Bounded C) (α : ℝ) :
    |detSingle α r| ≤ singleControl C * r.weight := by
  have h1 := norm_integral_le_of_norm_le (weightedSingle_integrable.restrict.const_mul (C*r.mass))
    (singleIntegrand_bound h (r.endpoint α))
  rw [Real.norm_eq_abs,integral_const_mul] at h1
  rw [detSingle,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r.len:ℝ)),singleIntegral]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(r.len:ℝ))).trans_eq
    (by unfold singleControl DetRow.weight; ring)

theorem pairIntegral_bound (h : r.Bounded C) (k : t.Bounded C) (θ ψ : ℝ) :
    |pairIntegral r.density t.density θ ψ| ≤
      C*r.mass*(C*t.mass) * ∫ z, weightedPair z ∂positivePair := by
  have h1 := norm_integral_le_of_norm_le
    (weightedPair_positive_integrable.const_mul (C*r.mass*(C*t.mass)))
    (pairIntegrand_bound h k θ ψ)
  rw [Real.norm_eq_abs,integral_const_mul] at h1
  exact h1

theorem detMemberPair_bound (h : r.Bounded C) (k : t.Bounded C) (α : ℝ) (i j : ℕ) :
    |detMemberPair α r t i j| ≤ pairControl C * (r.mass*t.mass) := by
  have hb (θ : ℝ) := abs_le.mp (pairIntegral_bound h k θ (t.member α j))
  have h1 := hb (r.member α i + 2*(π*α))
  have h2 := hb (r.member α i - 2*(π*α))
  have h3 := hb (r.endpoint α + π*α)
  have h4 := hb (r.endpoint α - π*α)
  have he : pairControl C * (r.mass*t.mass) =
      3*(C*r.mass*(C*t.mass) * ∫ z, weightedPair z ∂positivePair) := by
    unfold pairControl
    ring
  rw [he,abs_le]
  unfold detMemberPair
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem abs_sum_range_le {f : ℕ → ℝ} {c : ℝ} (n : ℕ) (h : ∀ i, |f i| ≤ c) :
    |∑ i ∈ Finset.range n, f i| ≤ n*c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => h i)).trans_eq (by simp)

theorem detPair_bound (h : r.Bounded C) (k : t.Bounded C) (α : ℝ) :
    |detPair α r t| ≤ pairControl C * (r.weight*t.weight) := by
  have h1 (i : ℕ) := abs_sum_range_le t.len (detMemberPair_bound h k α i)
  exact (abs_sum_range_le r.len h1).trans_eq (by unfold DetRow.weight; ring)

theorem detIntegral_summable {R : ℕ → DetRow} (h : ∀ i, (R i).Bounded C)
    (hs : Summable (fun i => (R i).weight)) (α : ℝ) :
    Summable (fun i => detSingle α (R i)) ∧
    Summable (fun k : ℕ × ℕ => detPair α (R k.1) (R k.2)) := by
  have hn (i : ℕ) := (h i).weight_nonneg
  have hp := hs.mul_of_nonneg hs hn hn
  exact ⟨(hs.mul_left (singleControl C)).of_norm_bounded
    (fun i => by rw [Real.norm_eq_abs]; exact detSingle_bound (h i) α),
    (hp.mul_left (pairControl C)).of_norm_bounded
      (fun k => by rw [Real.norm_eq_abs]; exact detPair_bound (h k.1) (h k.2) α)⟩

end XXZ.Step70.Angles
end

/-! Step 70 determinant §6. Continuity of each fixed term in (15)
at an irrational angle. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {α : ℝ}

theorem ordinary_length_eventually (hi : Irrational α) (n : ℕ) :
    ∀ᶠ β in 𝓝 α, (ordinaryRow β n).len = (ordinaryRow α n).len :=
  rowLength_eventually_same hi n

theorem ordinary_phase_eventually (hi : Irrational α) (n : ℕ) :
    ∀ᶠ β in 𝓝 α, (ordinaryRow β n).phase = (ordinaryRow α n).phase := by
  filter_upwards [state_eventually_same hi n,(state α n).eventually_same hi] with β he h
  simp only [ordinaryRow,he,h.2.2]

theorem ordinary_endpoint_continuous (hi : Irrational α) (n : ℕ) :
    ContinuousAt (fun β => (ordinaryRow β n).endpoint β) α := by
  have hc : ContinuousAt (fun β => (ordinaryRow α n).endpoint β) α := by
    unfold DetRow.endpoint
    fun_prop
  apply hc.congr_of_eventuallyEq
  filter_upwards [ordinary_length_eventually hi n,ordinary_phase_eventually hi n] with β hl hp
  rw [DetRow.endpoint,hl,hp,DetRow.endpoint]

theorem ordinary_member_continuous (hi : Irrational α) (n i : ℕ) :
    ContinuousAt (fun β => (ordinaryRow β n).member β i) α := by
  have hc : ContinuousAt (fun β => (ordinaryRow α n).member β i) α := by
    unfold DetRow.member
    fun_prop
  apply hc.congr_of_eventuallyEq
  filter_upwards [ordinary_length_eventually hi n,ordinary_phase_eventually hi n] with β hl hp
  rw [DetRow.member,hl,hp,DetRow.member]

theorem ordinary_weight_continuous (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) :
    ContinuousAt (fun β => (ordinaryRow β n).weight) α := by
  apply (continuousAt_const (y := (ordinaryRow α n).weight)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hα.1 hα.2,state_eventually_same hi n,
    state_eventually_same hi (n+1)] with β hb he he'
  rw [ordinaryRow_weight,ordinaryRow_weight,rowMass_cancel hb,rowMass_cancel hα,he,he']

theorem ordinary_single_continuous (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n : ℕ) :
    ContinuousAt (fun β => detSingle β (ordinaryRow β n)) α := by
  obtain ⟨M,hM⟩ := rowDensity_uniform hα
  have hc := singleIntegral_continuousAt (ordinary_endpoint_continuous hi n)
    (f:=fun β => (ordinaryRow β n).density)
    (fun β => (state β n).rowDensity_measurable β) (rowDensity_continuousAt hα hi n)
    (M:=M) (hM.mono fun β h => h n)
  apply (hc.const_mul (2*((ordinaryRow α n).len:ℝ))).congr_of_eventuallyEq
  filter_upwards [ordinary_length_eventually hi n] with β he
  simp only [detSingle,he]

theorem ordinary_pair_continuous (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n m : ℕ)
    {θ ψ : ℝ → ℝ} (ht : ContinuousAt θ α) (hp : ContinuousAt ψ α) :
    ContinuousAt (fun β => pairIntegral (ordinaryRow β n).density (ordinaryRow β m).density
      (θ β) (ψ β)) α := by
  obtain ⟨M,hM⟩ := rowDensity_uniform hα
  exact pairIntegral_continuousAt ht hp
    (f:=fun β => (ordinaryRow β n).density) (g:=fun β => (ordinaryRow β m).density)
    (fun β => (state β n).rowDensity_measurable β) (fun β => (state β m).rowDensity_measurable β)
    (rowDensity_continuousAt hα hi n) (rowDensity_continuousAt hα hi m)
    (M:=M) (N:=M) (hM.mono fun β h => h n) (hM.mono fun β h => h m)

theorem ordinary_memberPair_continuous (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (n m i j : ℕ) :
    ContinuousAt (fun β => detMemberPair β (ordinaryRow β n) (ordinaryRow β m) i j) α := by
  have ha : ContinuousAt (fun β => π*β) α := by fun_prop
  have ht := ordinary_member_continuous hi n i
  have hu := ordinary_member_continuous hi m j
  have hv := ordinary_endpoint_continuous hi n
  have h1 := ordinary_pair_continuous hα hi n m (ht.add (ha.const_mul 2)) hu
  have h2 := ordinary_pair_continuous hα hi n m (ht.sub (ha.const_mul 2)) hu
  have h3 := ordinary_pair_continuous hα hi n m (hv.add ha) hu
  have h4 := ordinary_pair_continuous hα hi n m (hv.sub ha) hu
  exact ((((h1.add h2).div_const 2).sub h3).sub h4)

theorem ordinary_detPair_continuous (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (n m : ℕ) :
    ContinuousAt (fun β => detPair β (ordinaryRow β n) (ordinaryRow β m)) α := by
  have hc : ContinuousAt (fun β =>
      ∑ i ∈ Finset.range (ordinaryRow α n).len, ∑ j ∈ Finset.range (ordinaryRow α m).len,
        detMemberPair β (ordinaryRow β n) (ordinaryRow β m) i j) α :=
    tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => ordinary_memberPair_continuous hα hi n m i j
  apply hc.congr_of_eventuallyEq
  filter_upwards [ordinary_length_eventually hi n,ordinary_length_eventually hi m] with β hn hm
  rw [detPair,hn,hm]

end XXZ.Step70.Angles
end
