import XXZ.PhaseFourGAngleAssignmentCounts

/-! Step 70, step70_assignment.md §§2,4. A bound on the derivative
of the lifted phase gives spacing for the real centers. Count all
phase numbers inside the projections of the exceptional components. -/
noncomputable section
open Real Set Filter
namespace XXZ.Step70.Angles

theorem phase_spaced {ι : Type*} {I : Finset ι} {x : ι → ℝ} {n : ℕ}
    {l M C : ℝ} {f : ℝ → ℝ} (hn : 0 < n)
    (hf : ∀ t ∈ Icc l M, 0 < deriv f t ∧ deriv f t ≤ C)
    (hx : ∀ i ∈ I, x i ∈ Icc l M) (hi : InjOn x (↑I : Set ι))
    (hnum : ∀ i ∈ I, ∃ k : ℤ, (n:ℝ) * f (x i) = k + (1:ℝ)/2) :
    Spaced I (fun _ => ()) x (n*C) := by
  have hd : ∀ t ∈ Icc l M, DifferentiableAt ℝ f t :=
    fun t ht => differentiableAt_of_deriv_ne_zero (hf t ht).1.ne'
  have hmono : StrictMonoOn f (Icc l M) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).1)
  have hb : ∀ t ∈ Icc l M, ‖deriv f t‖ ≤ C := by
    intro t ht
    rw [Real.norm_eq_abs,abs_of_pos (hf t ht).1]
    exact (hf t ht).2
  intro i hI j hJ _ hne
  obtain ⟨k,hk⟩ := hnum i hI
  obtain ⟨m,hm⟩ := hnum j hJ
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hkm : k ≠ m := by
    intro he
    apply hne
    apply hi hI hJ
    apply hmono.injOn (hx i hI) (hx j hJ)
    exact mul_left_cancel₀ hn'.ne' (by rw [hk,hm,he])
  have h1 : (1:ℝ) ≤ |(k:ℝ)-m| := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr hkm)
    exact_mod_cast (show (1:ℤ) ≤ |k-m| by omega)
  have h2 := (convex_Icc l M).norm_image_sub_le_of_norm_deriv_le hd hb (hx j hJ) (hx i hI)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h2
  have h3 : (k:ℝ)-m = n*(f (x i)-f (x j)) := by rw [mul_sub,hk,hm]; ring
  rw [h3,abs_mul,abs_of_pos hn'] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hn'.le)

namespace ComponentTable
variable (t : ComponentTable)

def bad := Finset.univ.filter fun i => (t.data i).exceptional

def Located (K : ℝ) (r : Fin t.size → ℝ) : Prop :=
  ∀ i ∈ t.bad, 0 ≤ r i ∧
    ∃ (a : ℝ) (x : Fin (t.data i).numbers → ℝ),
      Spaced Finset.univ (fun _ => ()) x K ∧ ∀ k, |x k-a| ≤ r i

theorem badNumbers_eq : t.badNumbers = ∑ i ∈ t.bad, (t.data i).numbers := by
  rw [bad,Finset.sum_filter]
  rfl

theorem badNumbers_bound {K : ℝ} {r : Fin t.size → ℝ} (hK : 0 ≤ K) (h : t.Located K r) :
    (t.badNumbers:ℝ) ≤ 2*K*(∑ i ∈ t.bad, r i) + t.bad.card := by
  have hb : ∀ i ∈ t.bad, ((t.data i).numbers:ℝ) ≤ 2*K*r i+1 := by
    intro i hi
    obtain ⟨hr,a,x,hs,hx⟩ := h i hi
    simpa using hs.count (a := a) hK hr (fun j _ => hx j)
  rw [t.badNumbers_eq,Nat.cast_sum]
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const]
  simp

theorem badNumbers_fraction {n : ℕ} {K : ℝ} {r : Fin t.size → ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (h : t.Located (n*K) r) :
    ((t.deleted:ℝ)+t.badNumbers)/n ≤
      (t.deleted:ℝ)/n + 2*K*(∑ i ∈ t.bad, r i) + (t.bad.card:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb := t.badNumbers_bound (K:=n*K) (by positivity) h
  rw [div_le_iff₀ hn',add_mul,add_mul,div_mul_cancel₀ _ hn'.ne',div_mul_cancel₀ _ hn'.ne']
  linarith

end ComponentTable
end XXZ.Step70.Angles

end

/-! Step 70, step70_assignment.md §3. The cost of discs with more
than n/log²(1/r) points. In the formulas below log r is squared, so
log²(1/r) = log² r. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles
namespace Assignment

def radiusCost (r : ℝ) := r * (log r)^2
def minRadius (n : ℝ) := exp (-(log n)^2)

theorem radiusCost_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt radiusCost (log x*(log x+2)) x := by
  have he : log x*(log x+2) =
      1*(log x)^2 + x*((2:ℕ)*(log x)^(2-1:ℕ)*x⁻¹) := by
    norm_num
    field_simp
  rw [he]
  exact (hasDerivAt_id' x).mul ((hasDerivAt_log hx.ne').pow 2)

theorem radiusCost_mono : MonotoneOn radiusCost (Ioc 0 (exp (-2))) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
  · exact fun _ hx => (radiusCost_deriv hx.1).continuousAt.continuousWithinAt
  · exact fun _ hx => (radiusCost_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hp,hu⟩ := (show x ∈ Ioc 0 (exp (-2)) from interior_subset hx)
  have hlog : log x ≤ -2 := (log_le_iff_le_exp hp).mpr hu
  rw [(radiusCost_deriv hp).deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem radiusCost_limit : Tendsto radiusCost (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_inv_nhdsGT_zero
  refine ht.congr fun r => ?_
  change log r⁻¹ ^ 2 / (1*r⁻¹+0) = r * (log r)^2
  rw [one_mul,add_zero,log_inv,even_two.neg_pow,div_inv_eq_mul,mul_comm]

theorem log_four_limit :
    Tendsto (fun n : ℕ => (log (n:ℝ))^4/n) atTop (𝓝 (0:ℝ)) := by
  simpa only [Function.comp_def,one_mul,add_zero] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem minRadius_power_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * minRadius n) atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold minRadius; positivity) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (eventually_ge_atTop ((k:ℝ)+1)),eventually_gt_atTop 0]
    with n hn hp
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  change (k:ℝ)+1 ≤ log n at hn
  change (n:ℝ)^k * minRadius n ≤ (n:ℝ)⁻¹
  have hpow : (n:ℝ)^k = exp (k*log (n:ℝ)) := by rw [exp_nat_mul,exp_log hx]
  rw [minRadius,hpow,← exp_add,show (n:ℝ)⁻¹ = exp (-(log n)) by rw [exp_neg,exp_log hx],exp_le_exp]
  have hnon : 0 ≤ log n := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  nlinarith [mul_le_mul_of_nonneg_right hn hnon]

variable {n r R C : ℝ}

theorem radius_estimate (hr : minRadius n ≤ r)
    (hR : R ≤ exp (-2)) (h : r ≤ R) {m : ℕ} (hm : n < m*(log r)^2) :
    n ≤ (m:ℝ)*(log n)^4 ∧ n*r ≤ m*radiusCost R := by
  have hp := (exp_pos _).trans_le hr
  have h₁ : -(log n)^2 ≤ log r := (le_log_iff_exp_le hp).mpr hr
  have h₂ : log r ≤ -2 := (log_le_iff_le_exp hp).mpr (h.trans hR)
  have h₃ : (log r)^2 ≤ (log n)^4 := by
    have hh := sq_le_sq' (show -((log n)^2) ≤ log r from h₁)
      (show log r ≤ (log n)^2 by linarith [sq_nonneg (log n)])
    nlinarith
  refine ⟨hm.le.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)),?_⟩
  have hc := radiusCost_mono ⟨hp,h.trans hR⟩ ⟨hp.trans_le h,hR⟩ h
  calc
    n*r ≤ m*(log r)^2*r := mul_le_mul_of_nonneg_right hm.le hp.le
    _ = m * radiusCost r := by rw [radiusCost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

theorem disjoint_cost {ι : Type*} {I : Finset ι} {m : ι → ℕ} {ρ : ι → ℝ}
    (hn : 0 < n) (hpos : 0 < R) (hR : R ≤ exp (-2)) (hr : ∀ i ∈ I, minRadius n ≤ ρ i ∧ ρ i ≤ R)
    (hm : ∀ i ∈ I, n < m i * (log (ρ i))^2)
    (hbudget : (∑ i ∈ I, (m i:ℝ)) ≤ C*n) :
    (I.card:ℝ) ≤ C*(log n)^4 ∧ (∑ i ∈ I, ρ i) ≤ C*radiusCost R := by
  have hb i h := radius_estimate (hr i h).1 hR (hr i h).2 (hm i h)
  constructor
  · have hu := Finset.sum_le_sum (s := I) (fun i h => (hb i h).1)
    rw [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at hu
    apply le_of_mul_le_mul_right _ hn
    linarith [hu.trans (mul_le_mul_of_nonneg_right hbudget (show 0 ≤ (log n)^4 by positivity))]
  · have hu := Finset.sum_le_sum (s := I) (fun i h => (hb i h).2)
    rw [← Finset.mul_sum,← Finset.sum_mul] at hu
    have hc : 0 ≤ radiusCost R := by unfold radiusCost; positivity
    apply le_of_mul_le_mul_left _ hn
    linarith [hu.trans (mul_le_mul_of_nonneg_right hbudget hc)]

end Assignment
end XXZ.Step70.Angles

end

/-! Step 70, step70_assignment.md §3. Select disjoint exceptional discs.
Each occurrence of a root has its own index in I, so all counts include
multiplicities. The selection uses Mathlib's Vitali covering theorem. -/
noncomputable section
open Real Set Filter Metric
namespace XXZ.Step70.Angles.Assignment
variable {X ι : Type*} [PseudoMetricSpace X]

def points (I : Finset ι) (x : ι → X) (a : X) (r : ℝ) : Finset ι :=
  I.filter fun i => dist (x i) a ≤ r

def exceptionalDiscs (I : Finset ι) (x : ι → X) (n R : ℝ) : Set (X × ℝ) :=
  {d | minRadius n ≤ d.2 ∧ d.2 ≤ R ∧ n < ((points I x d.1 d.2).card:ℝ)*(log d.2)^2}

variable {I : Finset ι} {x : ι → X} {C n R : ℝ}

theorem disjoint_points {U : Set (X × ℝ)}
    (h : U.PairwiseDisjoint (fun d => closedBall d.1 d.2)) :
    U.PairwiseDisjoint (fun d => points I x d.1 d.2) := by
  intro a ha b hb hne
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact Set.disjoint_left.mp (h ha hb hne) (mem_closedBall.mpr (Finset.mem_filter.mp hi).2)
    (mem_closedBall.mpr (Finset.mem_filter.mp hj).2)

theorem finite_discs (hn : 0 < n) {U : Set (X × ℝ)}
    (hU : U ⊆ exceptionalDiscs I x n R)
    (h : U.PairwiseDisjoint (fun d => closedBall d.1 d.2)) : U.Finite := by
  classical
  let f (d : X × ℝ) := points I x d.1 d.2
  have hm : MapsTo f U (↑I.powerset : Set (Finset ι)) := fun d _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hinj : InjOn f U := by
    intro a ha b hb he
    by_contra hne
    have hd : Disjoint (f a) (f b) := disjoint_points h ha hb hne
    rw [← he] at hd
    have hz : f a = ∅ := disjoint_self.mp hd
    have hf : n < ((f a).card:ℝ)*(log a.2)^2 := (hU ha).2.2
    rw [hz, Finset.card_empty, Nat.cast_zero,zero_mul] at hf
    exact hn.not_gt hf
  exact Set.Finite.of_injOn hm hinj I.powerset.finite_toSet

theorem sum_points_le {U : Finset (X × ℝ)}
    (h : (↑U : Set (X × ℝ)).PairwiseDisjoint (fun d => closedBall d.1 d.2)) :
    ∑ d ∈ U, (points I x d.1 d.2).card ≤ I.card := by
  classical
  rw [← Finset.card_biUnion (disjoint_points (I:=I) (x:=x) h)]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_filter.mp hd).1

theorem select_discs (I : Finset ι) (x : ι → X) (hn : 0 < n)
    (hpos : 0 < R) (hR : R ≤ exp (-2)) (hbudget : (I.card:ℝ) ≤ C*n) :
    ∃ U : Finset (X × ℝ),
      (↑U : Set (X × ℝ)) ⊆ exceptionalDiscs I x n R ∧
      (↑U : Set (X × ℝ)).PairwiseDisjoint (fun d => closedBall d.1 d.2) ∧
      (∀ d ∈ exceptionalDiscs I x n R, ∃ b ∈ U,
        closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2)) ∧
      (U.card:ℝ) ≤ C*(log n)^4 ∧ (∑ d ∈ U, d.2) ≤ C*radiusCost R := by
  classical
  obtain ⟨V,hV,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (exceptionalDiscs I x n R) Prod.fst Prod.snd R (fun _ h => h.2.1) 5 (by norm_num)
  let U := (finite_discs hn hV hd).toFinset
  have he : (↑U : Set (X × ℝ)) = V := by simp [U]
  have hu : (↑U : Set (X × ℝ)) ⊆ exceptionalDiscs I x n R := by rwa [he]
  have hj : (↑U : Set (X × ℝ)).PairwiseDisjoint (fun d => closedBall d.1 d.2) := by
    rw [he]
    exact hd
  refine ⟨U,hu,hj,?_,?_⟩
  · intro d hd'
    obtain ⟨b,hb,h⟩ := hc d hd'
    exact ⟨b,show b ∈ (↑U : Set (X × ℝ)) by rwa [he],h⟩
  · have hb : (∑ d ∈ U, ((points I x d.1 d.2).card:ℝ)) ≤ (I.card:ℝ) := by
      exact_mod_cast (sum_points_le (I:=I) (x:=x) hj)
    exact disjoint_cost (m:=fun d : X × ℝ => (points I x d.1 d.2).card) (ρ:=Prod.snd)
      hn hpos hR (fun _ h => ⟨(hu h).1,(hu h).2.1⟩)
      (fun _ h => (hu h).2.2) (hb.trans hbudget)

theorem count_at_uncovered {U : Finset (X × ℝ)}
    (hc : ∀ d ∈ exceptionalDiscs I x n R, ∃ b ∈ U,
      closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2)) {a : X}
    (ha : ∀ b ∈ U, a ∉ closedBall b.1 (5*b.2))
    (hR : R ≤ exp (-2)) {r : ℝ} (hr : minRadius n ≤ r) (hr' : r ≤ R) :
    ((points I x a r).card:ℝ) ≤ n / (log r)^2 := by
  have hp := (exp_pos _).trans_le hr
  have hl : log r ≤ -2 := (log_le_iff_le_exp hp).mpr (hr'.trans hR)
  rw [le_div_iff₀ (sq_pos_of_ne_zero (by linarith : log r ≠ 0))]
  by_contra! h
  obtain ⟨b,hb,hu⟩ := hc (a,r) ⟨hr,hr',h⟩
  exact ha b hb (hu (mem_closedBall_self hp.le))

end XXZ.Step70.Angles.Assignment

end
