import XXZ.PhaseFourGAngleAssignmentComparison

/-! Step 70, step70_assignment.md §5. Split the hits into those near
one of the finitely many level points and the rest. The first set is
controlled by its interval lengths, the second by H/n spacing. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking

variable {l M n C H r : ℝ}

theorem sparse_card {ι : Type*} {I : Finset ι} {x : ι → ℝ} {E : Finset ℝ}
    (hl : l ≤ M) (hn : 0 < n) (hc : 0 < C) (hH : 0 < H) (hr : 0 < r)
    (hs : Spaced I (fun _ => ()) x (n*C)) (hx : ∀ i ∈ I, x i ∈ Icc l M)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → n * dist (x i) (x j) ≤ H →
      ∃ a ∈ E, |x i-a| < r) :
    (I.card:ℝ)/n ≤ 2*C*r*E.card + 2*(M-l)/H + (E.card+1:ℝ)/n := by
  classical
  let P i := ∃ a ∈ E, |x i-a| < r
  let J a := I.filter fun i => |x i-a| < r
  have hj (a : ℝ) : ((J a).card:ℝ) ≤ 2*(n*C)*r + 1 := by
    have hsub : J a ⊆ I := Finset.filter_subset _ _
    have hpos : 0 ≤ n*C := by positivity
    simpa using (hs.subset hsub).count (a := a) hpos hr.le
      (fun _ hi => (Finset.mem_filter.mp hi).2.le)
  have h1 : ((I.filter P).card:ℝ) ≤ E.card*(2*(n*C)*r + 1) := by
    have hb : I.filter P ⊆ E.biUnion J := by
      intro i hi
      obtain ⟨hI,a,ha,hx⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hI,hx⟩⟩
    have ht := (Finset.card_le_card hb).trans Finset.card_biUnion_le
    have ht' : ((I.filter P).card:ℝ) ≤ ∑ a ∈ E, ((J a).card:ℝ) := by exact_mod_cast ht
    simpa only [Finset.sum_const,nsmul_eq_mul] using ht'.trans (Finset.sum_le_sum (s:=E) fun a _ => hj a)
  let A := I.filter fun i => ¬ P i
  have ha : Spaced A (fun _ => ()) x (n/H) := by
    intro i hi j hj _ hne
    obtain ⟨hi',hnp⟩ := Finset.mem_filter.mp hi
    have hu := lt_of_not_ge (fun hm => hnp (hp i hi' j (Finset.mem_filter.mp hj).1 hne hm))
    rw [div_mul_eq_mul_div,le_div_iff₀ hH,one_mul,← Real.dist_eq]
    exact hu.le
  have hxa (i : ι) (hi : i ∈ A) : |x i-l| ≤ M-l := by
    obtain ⟨h₁,h₂⟩ := hx i (Finset.mem_filter.mp hi).1
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  have h2 : (A.card:ℝ) ≤ 2*(n/H)*(M-l)+1 := by
    simpa using ha.count (by positivity) (sub_nonneg.mpr hl) hxa
  have hsum : (I.card:ℝ) = (I.filter P).card + (A.card:ℝ) := by
    exact_mod_cast (I.card_filter_add_card_filter_not P).symm
  rw [div_le_iff₀ hn,hsum]
  refine (add_le_add h1 h2).trans_eq ?_
  field_simp
  ring

theorem sparse_limit {ι : ℕ → Type*} {I : ∀ i, Finset (ι i)} {x : ∀ i, ι i → ℝ}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hl : l ≤ M) (hc : 0 < C)
    (hs : ∀ᶠ i in atTop, Spaced (I i) (fun _ => ()) (x i) ((m i:ℝ)*C))
    (hx : ∀ᶠ i in atTop, ∀ j ∈ I i, x i j ∈ Icc l M)
    (hp : ∀ H : ℝ, 0 < H → ∃ E : Finset ℝ, ∀ r : ℝ, 0 < r →
      ∀ᶠ i in atTop, ∀ j ∈ I i, ∀ k ∈ I i, j ≠ k →
        (m i:ℝ) * dist (x i j) (x i k) ≤ H → ∃ a ∈ E, |x i j-a| < r) :
    Tendsto (fun i => ((I i).card:ℝ)/m i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  have hM : Tendsto (fun H : ℝ => 2*(M-l)/H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨H,hH,h1⟩ := ((eventually_gt_atTop (0:ℝ)).and (hM.eventually_lt_const hδ)).exists
  obtain ⟨E,hE⟩ := hp H hH
  have ht : Tendsto (fun r : ℝ => 2*C*r*E.card) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (he.const_mul (2*C)).mul_const (E.card:ℝ)
  have hr0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h2⟩ := (hr0.and (ht.eventually_lt_const hδ)).exists
  have hq : Tendsto (fun i => (E.card+1:ℝ)/m i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hE r hr,hs,hx,hq.eventually_lt_const hδ,
    hm.eventually (eventually_gt_atTop 0)] with i hp' hs' hx' h3 hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (sparse_card hl (Nat.cast_pos.mpr hn) hc hH hr hs' hx' hp').trans_lt (by linarith)

end XXZ.Step70.Angles.Booking

end

/-! Step 70, step70_assignment.md §5. Two rows of real centers
numbered by smooth phases. Uniform derivative convergence on a fixed
compact interval implies that pairs closer than 2 n⁻² involve only
o(n) centers of either row. No rate is imposed on that convergence. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking
open Contour.Extension

variable {α l M : ℝ} {j k : ℕ} {ι κ : ℕ → Type*} {F G : ℕ → ℝ → ℝ}
    {m : ℕ → ℕ} {I : ∀ n, Finset (ι n)} {J : ∀ n, Finset (κ n)}
    {x : ∀ n, ι n → ℝ} {y : ∀ n, κ n → ℝ}

theorem nearby_card_limit (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hne : j ≠ k) (hl : 0 < l) (hM : l ≤ M) (hm : Tendsto m atTop atTop)
    (hf : TendstoUniformlyOn (fun n => deriv (F n)) (atRow hα hi j).phaseDensity atTop (Icc l M))
    (hg : TendstoUniformlyOn (fun n => deriv (G n)) (atRow hα hi k).phaseDensity atTop (Icc l M))
    (hin : ∀ᶠ n in atTop, InjOn (x n) (↑(I n) : Set (ι n)))
    (hh : ∀ᶠ n in atTop, ∀ i ∈ I n, Near (F n) (G n) l M (m n) (2/(m n:ℝ)) (x n i)) :
    Tendsto (fun n => ((I n).card:ℝ)/m n) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,hf'⟩ := phaseDerivative_bounds hα hi j hM hf
  refine sparse_limit (x:=x) hm hM hC ?_ ?_ ?_
  · filter_upwards [hf',hin,hh,hm.eventually (eventually_gt_atTop 0)] with n hn hu hv hp
    exact phase_spaced (f:=F n) (l:=l) (M:=M) hp
      (fun t ht => ⟨hc.trans (hn t ht).1,(hn t ht).2⟩)
      (fun _ h => (hv _ h).1) hu (fun _ h => (hv _ h).2.1)
  · filter_upwards [hh] with n hn i h
    exact (hn i h).1
  · intro H _
    obtain ⟨E,hE⟩ := finite_close_set hα hi hne hl hM hm hf hg H
    refine ⟨E,?_⟩
    intro r hr
    filter_upwards [hin,hh,hE r hr] with n hu hv hw i hI s hS hne' hs
    exact hw _ _ (hv i hI) (hv s hS) (fun he => hne' (hu hI hS he)) hs

open Classical in
def hits {A B : Type*} (U : Finset A) (V : Finset B) (a : A → ℝ) (b : B → ℝ) (n : ℕ) :=
  U.filter fun i => ∃ j ∈ V, |a i - b j| ≤ 2/(n:ℝ)^2

theorem hits_card_limit (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hne : j ≠ k) (hl : 0 < l) (hM : l ≤ M) (hm : Tendsto m atTop atTop)
    (hf : TendstoUniformlyOn (fun n => deriv (F n)) (atRow hα hi j).phaseDensity atTop (Icc l M))
    (hg : TendstoUniformlyOn (fun n => deriv (G n)) (atRow hα hi k).phaseDensity atTop (Icc l M))
    (hin : ∀ᶠ n in atTop, InjOn (x n) (↑(I n) : Set (ι n)))
    (hx : ∀ᶠ n in atTop, ∀ i ∈ I n, x n i ∈ Icc l M ∧ Numbered (F n) (m n) (x n i))
    (hy : ∀ᶠ n in atTop, ∀ i ∈ J n, y n i ∈ Icc l M ∧ Numbered (G n) (m n) (y n i)) :
    Tendsto (fun n => ((hits (I n) (J n) (x n) (y n) (m n)).card:ℝ)/m n) atTop (𝓝 0) := by
  classical
  refine nearby_card_limit (x:=x) hα hi hne hl hM hm hf hg ?_ ?_
  · filter_upwards [hin] with n hn
    exact hn.mono (Finset.filter_subset _ _)
  · filter_upwards [hx,hy,hm.eventually (eventually_gt_atTop 0)] with n hx' hy' hn i hI
    obtain ⟨hi',s,hs,hd⟩ := Finset.mem_filter.mp hI
    obtain ⟨h1,h2⟩ := hx' i hi'
    obtain ⟨h3,h4⟩ := hy' s hs
    refine ⟨h1,h2,y n s,h3,h4,?_⟩
    have hm' : 0 < (m n:ℝ) := Nat.cast_pos.mpr hn
    rw [Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left hd hm'.le).trans_eq (by field_simp)

theorem finite_hits_limit {β : Type*} [∀ i, DecidableEq (ι i)]
    {U : β → ∀ i, Finset (ι i)} (s : Finset β)
    (h : ∀ j ∈ s, Tendsto (fun i => ((U j i).card:ℝ)/m i) atTop (𝓝 0)) :
    Tendsto (fun i => ((s.biUnion fun j => U j i).card:ℝ)/m i) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum s h
  simp only [Finset.sum_const_zero] at ht
  refine squeeze_zero (fun _ => by positivity) ?_ ht
  intro i
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=fun j => U j i))

end XXZ.Step70.Angles.Booking

end
