import XXZ.PhaseFourGAngleDetRestriction

/-! Step 70 determinant §6. One- and two-point terms using any submeasures
of the full positive-axis row measures. No density for the submeasure is required. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

def windowSingle (α : ℝ) (r : DetRow) (ν : Measure ℝ) :=
  2*(r.len:ℝ) * ∫ x, logAt (r.endpoint α) x ∂ν

def windowMemberPair (α : ℝ) (r t : DetRow) (ν η : Measure ℝ) (i j : ℕ) :=
  let K := fun θ => ∫ z, logBetween θ (t.member α j) z ∂(ν.prod η)
  (K (r.member α i + 2*(π*α)) + K (r.member α i - 2*(π*α))) / 2 -
    K (r.endpoint α + π*α) - K (r.endpoint α - π*α)

def windowPair (α : ℝ) (r t : DetRow) (ν η : Measure ℝ) :=
  ∑ i ∈ Finset.range r.len, ∑ j ∈ Finset.range t.len, windowMemberPair α r t ν η i j

def windowIntegral (α : ℝ) (R : ℕ → DetRow) (τ : ℕ → Measure ℝ) :=
  (∑' n : ℕ, windowSingle α (R n) (τ n)) +
    ∑' k : ℕ × ℕ, windowPair α (R k.1) (R k.2) (τ k.1) (τ k.2)

variable {α C : ℝ} {r t : DetRow} {ν η : Measure ℝ}

theorem windowSingle_full (h : r.Bounded C) (α : ℝ) :
    windowSingle α r r.positive = detSingle α r := by
  rw [windowSingle,h.integral_positive]
  rfl

theorem windowPair_full (h : r.Bounded C) (k : t.Bounded C) (α : ℝ) :
    windowPair α r t r.positive t.positive = detPair α r t := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [windowMemberPair,h.integral_prod_positive k,detMemberPair,pairIntegral,logBetween]

theorem windowIntegral_full {R : ℕ → DetRow} (h : ∀ n, (R n).Bounded C) (α : ℝ) :
    windowIntegral α R (fun n => (R n).positive) = detIntegral α R := by
  exact congrArg₂ (· + ·) (tsum_congr (fun n => windowSingle_full (h n) α))
    (tsum_congr (fun k : ℕ × ℕ => windowPair_full (h k.1) (h k.2) α))

theorem windowSingle_bound (h : r.Bounded C) (hν : ν ≤ r.positive) (α : ℝ) :
    |windowSingle α r ν| ≤ singleControl C * r.weight := by
  have h1 := (norm_integral_le_integral_norm (μ:=ν) (logAt (r.endpoint α))).trans
    ((integral_mono_measure hν (Eventually.of_forall fun _ => norm_nonneg _)
      (h.logAt_integrable (r.endpoint α)).norm).trans (h.logAt_norm_le _))
  rw [Real.norm_eq_abs] at h1
  rw [windowSingle,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r.len:ℝ))]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(r.len:ℝ))).trans_eq
    (by unfold singleControl DetRow.weight; ring)

theorem windowMemberPair_bound (h : r.Bounded C) (k : t.Bounded C)
    (hν : ν ≤ r.positive) (hη : η ≤ t.positive) (α : ℝ) (i j : ℕ) :
    |windowMemberPair α r t ν η i j| ≤ pairControl C * (r.mass*t.mass) := by
  let := k.positive_finite
  have hv := Measure.prod_mono hν hη
  have hb (θ : ℝ) :
      |∫ z, logBetween θ (t.member α j) z ∂(ν.prod η)| ≤
      C*r.mass*(C*t.mass) * ∫ z, weightedPair z ∂positivePair := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hv (Eventually.of_forall fun _ => norm_nonneg _)
        (h.logBetween_integrable k _ _).norm).trans (h.logBetween_norm_le k _ _))
  have h1 := abs_le.mp (hb (r.member α i + 2*(π*α)))
  have h2 := abs_le.mp (hb (r.member α i - 2*(π*α)))
  have h3 := abs_le.mp (hb (r.endpoint α + π*α))
  have h4 := abs_le.mp (hb (r.endpoint α - π*α))
  have he : pairControl C * (r.mass*t.mass) =
      3*(C*r.mass*(C*t.mass) * ∫ z, weightedPair z ∂positivePair) := by
    unfold pairControl
    ring
  rw [he,abs_le]
  unfold windowMemberPair
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem windowPair_bound (h : r.Bounded C) (k : t.Bounded C)
    (hν : ν ≤ r.positive) (hη : η ≤ t.positive) (α : ℝ) :
    |windowPair α r t ν η| ≤ pairControl C * (r.weight*t.weight) := by
  have h1 (i : ℕ) := abs_sum_range_le t.len (windowMemberPair_bound h k hν hη α i)
  exact (abs_sum_range_le r.len h1).trans_eq (by unfold DetRow.weight; ring)

variable {ι : Type*} {l : Filter ι} {ρ σ : ι → Measure ℝ}

theorem windowSingle_tendsto (h : r.Bounded C) (hρ : ∀ i, ρ i ≤ r.positive)
    (hlim : Tendsto (fun i => (ρ i).real univ) l (𝓝 (r.positive.real univ))) (α : ℝ) :
    Tendsto (fun i => windowSingle α r (ρ i)) l (𝓝 (detSingle α r)) := by
  let := h.positive_finite
  rw [← windowSingle_full h]
  exact (integral_submeasure_tendsto hρ hlim (h.logAt_integrable (r.endpoint α))).const_mul _

theorem windowPair_tendsto (h : r.Bounded C) (k : t.Bounded C)
    (hρ : ∀ i, ρ i ≤ r.positive) (hσ : ∀ i, σ i ≤ t.positive)
    (hlim : Tendsto (fun i => (ρ i).real univ) l (𝓝 (r.positive.real univ)))
    (klim : Tendsto (fun i => (σ i).real univ) l (𝓝 (t.positive.real univ))) (α : ℝ) :
    Tendsto (fun i => windowPair α r t (ρ i) (σ i)) l (𝓝 (detPair α r t)) := by
  let := h.positive_finite
  let := k.positive_finite
  rw [← windowPair_full h k]
  unfold windowPair
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have H (θ : ℝ) := integral_prod_submeasure_tendsto hρ hσ hlim klim
    (h.logBetween_integrable k θ (t.member α j))
  exact ((((H (r.member α i + 2*(π*α))).add
    (H (r.member α i - 2*(π*α)))).div_const 2).sub
    (H (r.endpoint α + π*α))).sub (H (r.endpoint α - π*α))

end XXZ.Step70.Angles
end

/-! Step 70 determinant §6. Removing the windows only requires the
weighted mass deficit to vanish. The individual windows need not be nested. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles

def rowLoss (r : DetRow) (ν : Measure ℝ) := r.len * (r.positive - ν).real univ
def windowLoss (R : ℕ → DetRow) (τ : ℕ → Measure ℝ) := ∑' n : ℕ, rowLoss (R n) (τ n)

theorem rowLoss_nonneg (r : DetRow) (ν : Measure ℝ) : 0 ≤ rowLoss r ν :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

theorem rowLoss_le {r : DetRow} {C : ℝ} (h : r.Bounded C) (ν : Measure ℝ) :
    rowLoss r ν ≤ r.weight := by
  let := h.positive_finite
  have hl : (r.positive - ν).real univ ≤ r.positive.real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.sub_le univ)
  exact mul_le_mul_of_nonneg_left (hl.trans h.positive_real_le) (Nat.cast_nonneg _)

variable {ι : Type*} {l : Filter ι} {R : ℕ → DetRow} {C : ℝ} {τ : ι → ℕ → Measure ℝ}

theorem windowLoss_summable (h : ∀ n, (R n).Bounded C)
    (hs : Summable (fun n => (R n).weight)) (η : ℕ → Measure ℝ) :
    Summable (fun n => rowLoss (R n) (η n)) :=
  Summable.of_nonneg_of_le (fun _ => rowLoss_nonneg _ _) (fun n => rowLoss_le (h n) _) hs

theorem windowMass_tendsto (h : ∀ n, (R n).Bounded C)
    (hs : Summable (fun n => (R n).weight)) (hl : ∀ n, 0 < (R n).len)
    (hτ : ∀ i n, τ i n ≤ (R n).positive)
    (hL : Tendsto (fun i => windowLoss R (τ i)) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => (τ i n).real univ) l (𝓝 ((R n).positive.real univ)) := by
  let := (h n).positive_finite
  have ht : Tendsto (fun i => ((R n).positive - τ i n).real univ) l (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) hL
    have hu : 1 ≤ ((R n).len:ℝ) := by exact_mod_cast hl n
    have hr : ((R n).positive - τ i n).real univ ≤ rowLoss (R n) (τ i n) :=
      le_mul_of_one_le_left measureReal_nonneg hu
    exact hr.trans ((windowLoss_summable h hs (τ i)).le_tsum n (fun _ _ => rowLoss_nonneg _ _))
  have he := ht.const_sub ((R n).positive.real univ)
  rw [sub_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [submeasure_mass (hτ i n),sub_sub_cancel]

theorem windowIntegral_tendsto (h : ∀ n, (R n).Bounded C)
    (hs : Summable (fun n => (R n).weight)) (hl : ∀ n, 0 < (R n).len)
    (hτ : ∀ i n, τ i n ≤ (R n).positive)
    (hL : Tendsto (fun i => windowLoss R (τ i)) l (𝓝 0)) (α : ℝ) :
    Tendsto (fun i => windowIntegral α R (τ i)) l (𝓝 (detIntegral α R)) := by
  have hm := windowMass_tendsto h hs hl hτ hL
  have ht : Tendsto (fun i => ∑' n : ℕ, windowSingle α (R n) (τ i n)) l
      (𝓝 (∑' n : ℕ, detSingle α (R n))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f:=fun i n => windowSingle α (R n) (τ i n))
      (hs.mul_left (singleControl C)) (fun n =>
        windowSingle_tendsto (h n) (fun i => hτ i n) (hm n) α) ?_
    refine Eventually.of_forall fun i n => ?_
    rw [Real.norm_eq_abs]
    exact windowSingle_bound (h n) (hτ i n) α
  have hn (n : ℕ) := (h n).weight_nonneg
  have hp := (hs.mul_of_nonneg hs hn hn).mul_left (pairControl C)
  have hu : Tendsto (fun i => ∑' k : ℕ × ℕ,
      windowPair α (R k.1) (R k.2) (τ i k.1) (τ i k.2)) l
      (𝓝 (∑' k : ℕ × ℕ, detPair α (R k.1) (R k.2))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f:=fun i (k : ℕ × ℕ) => windowPair α (R k.1) (R k.2) (τ i k.1) (τ i k.2))
      hp (fun k => windowPair_tendsto (h k.1) (h k.2)
        (fun i => hτ i k.1) (fun i => hτ i k.2) (hm k.1) (hm k.2) α) ?_
    refine Eventually.of_forall fun i k => ?_
    rw [Real.norm_eq_abs]
    exact windowPair_bound (h k.1) (h k.2) (hτ i k.1) (hτ i k.2) α
  exact ht.add hu

theorem remove_windows {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hτ : ∀ i n, τ i n ≤ (ordinaryRow α n).positive)
    (hL : Tendsto (fun i => windowLoss (ordinaryRow α) (τ i)) l (𝓝 0)) :
    Tendsto (fun i => windowIntegral α (ordinaryRow α) (τ i)) l
      (𝓝 (detIntegral α (ordinaryRow α))) := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  refine windowIntegral_tendsto (ordinaryRow_bounded hα h0 (by linarith) h2.le)
    (mass_total hα hi).summable ?_ hτ hL α
  intro n
  change 0 < (state α n).rowLength α
  rw [Pair.rowLength]
  split
  · exact (state α n).hu
  · exact (state α n).hv

end XXZ.Step70.Angles
end

/-! Step 70 determinant (14) and §6. On the positive real axis the full
mass of all members is one. The missing mass is exactly β₀ in (15). -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step70.Angles

def retainedMass (R : ℕ → DetRow) (τ : ℕ → Measure ℝ) :=
  ∑' n, (R n).len * (τ n).real univ

theorem ordinary_density_abs (α : ℝ) (n : ℕ) (x : ℝ) :
    (ordinaryRow α n).density |x| = (ordinaryRow α n).density x := by
  simp only [ordinaryRow,Pair.rowDensity]
  split
  · simp [stringDensity,densityKernel]
  split
  · simp [stringDensity,densityKernel]
  · rfl

theorem ordinary_positive_weight {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (ordinaryRow α n).len * (ordinaryRow α n).positive.real univ = rowMass α n / 2 := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  have h := ordinaryRow_bounded hα h0 (by linarith) h2.le n
  have he := integral_comp_abs (f := (ordinaryRow α n).density)
  simp_rw [ordinary_density_abs] at he
  rw [measureReal_def,h.positive_univ,ENNReal.toReal_ofReal (integral_nonneg h.nonnegative),
    ← ordinaryRow_weight,DetRow.weight,DetRow.mass,he]
  unfold positiveAxis
  ring

theorem ordinary_positive_total {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    HasSum (fun n => (ordinaryRow α n).len * (ordinaryRow α n).positive.real univ) 1 := by
  simp_rw [ordinary_positive_weight hα]
  simpa using (mass_total hα hi).div_const 2

theorem windowLoss_eq {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {τ : ℕ → Measure ℝ} (hτ : ∀ n, τ n ≤ (ordinaryRow α n).positive) :
    windowLoss (ordinaryRow α) τ = 1 - retainedMass (ordinaryRow α) τ := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  have h := ordinaryRow_bounded hα h0 (by linarith) h2.le
  have hs := ordinary_positive_total hα hi
  have ht : Summable (fun n => (ordinaryRow α n).len * (τ n).real univ) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      ?_ hs.summable
    intro n
    let := (h n).positive_finite
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (hτ n univ))
      (Nat.cast_nonneg _)
  rw [windowLoss,retainedMass,← hs.tsum_eq,← hs.summable.tsum_sub ht]
  refine tsum_congr fun n => ?_
  let := (h n).positive_finite
  rw [rowLoss,submeasure_mass (hτ n),mul_sub]

theorem remove_windows_of_retainedMass {ι : Type*} {l : Filter ι} {α : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) {τ : ι → ℕ → Measure ℝ}
    (hτ : ∀ i n, τ i n ≤ (ordinaryRow α n).positive)
    (hL : Tendsto (fun i => retainedMass (ordinaryRow α) (τ i)) l (𝓝 1)) :
    Tendsto (fun i => windowIntegral α (ordinaryRow α) (τ i)) l
      (𝓝 (detIntegral α (ordinaryRow α))) := by
  refine remove_windows hα hi hτ ?_
  have h := hL.const_sub 1
  rw [sub_self] at h
  exact h.congr' (Eventually.of_forall fun i => (windowLoss_eq hα hi (hτ i)).symm)

end XXZ.Step70.Angles
end
