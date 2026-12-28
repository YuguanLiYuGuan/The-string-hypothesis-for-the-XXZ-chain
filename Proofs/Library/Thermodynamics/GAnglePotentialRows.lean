import XXZ.PhaseFourGAnglePotentialFold

/-! Step 68, step68_exact.md §3. Reflection of the second member
within its string changes the sum of angles to the difference of angles.
Every full-axis pair integral then occurs with factor one half. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace XXZ.Step70.Angles

def DetRow.Symmetric (r : DetRow) : Prop :=
  AxisDensity r.density ∧ ∃ m : ℤ, r.phase = π*m

variable {r t : DetRow} {α C : ℝ} {p s : ℕ}

theorem ordinaryRow_symmetric (h : (ordinaryRow α p).Bounded C) :
    (ordinaryRow α p).Symmetric := by
  refine ⟨⟨h.integrable,h.measurable,?_,⟨_,h.estimate⟩⟩,?_⟩
  · intro x
    rw [← ordinary_density_abs α p (-x),abs_neg,ordinary_density_abs]
  · simp only [ordinaryRow,Pair.phase]
    split
    · exact ⟨1-((state α p).m:ℤ),by simp⟩
    · exact ⟨1-((state α p).n:ℤ),by simp⟩

theorem rationalRow_symmetric (h : (rationalRow α s p).Bounded C) :
    (rationalRow α s p).Symmetric := by
  simp only [rationalRow] at h ⊢
  by_cases h1 : p < s
  · rw [ite_eq_left h1] at h ⊢
    exact ordinaryRow_symmetric h
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : p = s
  · rw [ite_eq_left h2] at h ⊢
    refine ⟨⟨h.integrable,h.measurable,?_,⟨_,h.estimate⟩⟩,
      ⟨1-((state α s).m:ℤ),?_⟩⟩
    · simp [DetRow.terminal,terminalDensity,densityKernel]
    · simp [DetRow.terminal]
  rw [ite_eq_right h2] at h ⊢
  by_cases h3 : p = s+1
  · rw [ite_eq_left h3] at h ⊢
    refine ⟨⟨h.integrable,h.measurable,?_,⟨_,h.estimate⟩⟩,
      ⟨1-((state α s).n:ℤ),?_⟩⟩
    · simp [DetRow.terminal,terminalDensity,densityKernel]
    · simp [DetRow.terminal]
  · rw [ite_eq_right h3] at h ⊢
    exact ⟨⟨h.integrable,h.measurable,fun _ => rfl,⟨_,h.estimate⟩⟩,⟨0,by simp [DetRow.empty]⟩⟩

theorem positiveSum_periodic (f g : ℝ → ℝ) (c θ : ℝ) (m : ℤ) :
    positiveSum f g c (θ+m*(2*π)) = positiveSum f g c θ := by
  simp only [positiveSum,cylinderLog_periodic]

theorem DetRow.Symmetric.reflect (ht : t.Symmetric) (f : ℝ → ℝ) (α θ : ℝ) :
    (∑ j ∈ Finset.range t.len, positiveSum f t.density 1 (θ+t.member α j)) =
      ∑ j ∈ Finset.range t.len, positiveSum f t.density 1 (θ-t.member α j) := by
  obtain ⟨m,hm⟩ := ht.2
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : θ+t.member α (t.len-1-j) = θ-t.member α j + m*(2*π) := by
    have hj' := Finset.mem_range.mp hj
    rw [DetRow.member,DetRow.member,hm,Nat.cast_sub (show j ≤ t.len-1 by omega),
      Nat.cast_sub (show 1 ≤ t.len by omega),Nat.cast_one]
    ring
  rw [he,positiveSum_periodic]

def axisMembers (α : ℝ) (r t : DetRow) (θ : ℝ) :=
  ∑ j ∈ Finset.range t.len, axisPair r.density t.density 1 (θ-t.member α j)/2

theorem pairIntegral_sum (hr : r.Symmetric) (ht : t.Symmetric) (α θ : ℝ) :
    (∑ j ∈ Finset.range t.len, pairIntegral r.density t.density θ (t.member α j)) =
      axisMembers α r t θ - r.mass*t.weight/4*log 4 := by
  simp only [hr.1.logPair_integral ht.1,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,axisMembers,
    hr.1.axisPair_fold ht.1 (c:=1) le_rfl,ht.reflect r.density α θ]
  unfold DetRow.weight DetRow.mass
  ring

def axisDetSingle (α : ℝ) (r : DetRow) :=
  2*(r.len:ℝ) * axisSingle r.density (r.endpoint α)

def axisDetPair (α : ℝ) (r t : DetRow) :=
  let F := axisMembers α r t
  ∑ i ∈ Finset.range r.len,
    ((F (r.member α i + 2*(π*α)) + F (r.member α i - 2*(π*α)))/2 -
       F (r.endpoint α + π*α) - F (r.endpoint α - π*α))

theorem detSingle_axis (hr : r.Symmetric) (α : ℝ) :
    detSingle α r = axisDetSingle α r - r.weight*log 4 := by
  rw [detSingle,hr.1.logDetX_integral,axisDetSingle,DetRow.weight,DetRow.mass]
  ring

theorem detPair_axis (hr : r.Symmetric) (ht : t.Symmetric) (α : ℝ) :
    detPair α r t = axisDetPair α r t + r.weight*t.weight/4*log 4 := by
  let F := axisMembers α r t
  have h (i : ℕ) :
      (∑ j ∈ Finset.range t.len, detMemberPair α r t i j) =
      ((F (r.member α i + 2*(π*α)) + F (r.member α i - 2*(π*α)))/2 -
       F (r.endpoint α + π*α) - F (r.endpoint α - π*α)) + r.mass*t.weight/4*log 4 := by
    simp only [detMemberPair,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,
      pairIntegral_sum hr ht,F]
    ring
  simp only [detPair,h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,axisDetPair,F]
  unfold DetRow.weight
  ring

theorem centerAxisDensity (hs : 1 < s) : AxisDensity (centerDensity s) := by
  refine ⟨(centerDensity_data hs).1,measurable_const.mul (densityKernel_measurable _),
    ?_,⟨_,centerDensity_bound hs⟩⟩
  simp [centerDensity,densityKernel]

theorem centerEnergy_axis (p : ℕ) (hs : 1 < s) :
    centerEnergy p s = axisPair (centerDensity s) (centerDensity s) s 0 / 2 -
      (2/(s:ℝ)^2)^2 * (s*log 4) := by
  have hf := centerAxisDensity hs
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs.le
  have hp : Integrable (fun z => centerDensity s z.1*centerDensity s z.2) positivePair :=
    hf.integrable.restrict.mul_prod hf.integrable.restrict
  have he : centerIntegrand p s =ᵐ[positivePair] fun z =>
      axisTerm (centerDensity s) (centerDensity s) s 0 z +
      centerDensity s z.1 * centerDensity s z.2 * cylinderLog (s*(z.1+z.2)) 0 -
      centerDensity s z.1 * centerDensity s z.2 * (s*log 4) := by
    filter_upwards [positivePair_ae] with z hz
    rw [centerIntegrand,logCenter_eq_cylinderLog p (by omega) hz.1 hz.2.1 hz.2.2,axisTerm]
    ring
  have hd := hf.diff_integrable hf hs' 0
  have hu := hf.sum_integrable hf hs' 0
  rw [centerEnergy_integral p hs,integral_congr_ae he]
  erw [integral_sub (hd.add hu) (hp.mul_const _),
    integral_add hd hu,integral_mul_const,integral_prod_mul,integral_even_half hf.even,
    (centerDensity_data hs).2.2,hf.axisPair_fold hf hs',positiveDiff,positiveSum]
  ring

end XXZ.Step70.Angles
