import XXZ.PhaseFourPoleClosest

/-! Step 70 determinant §1, the complete sum over primitive nodes.
The bound at X=0 is unconditional, including its own denominator two. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}
variable {j : ℕ → ℕ} {u : ℕ → ℝ}

def loss (n : ℕ) (x : ℝ) := (∑ p ∈ idx n, term n x p)/W n

theorem sum_zero (hj : Tendsto j atTop atTop)
    (hu : ∀ᶠ i in atTop, u i ∈ Set.Icc (-2:ℝ) 2)
    (h : Tendsto (fun i => (∑ p ∈ close (j i) (u i), term (j i) (u i) p)/W (j i)) atTop (𝓝 0)) :
    Tendsto (fun i => loss (j i) (u i)) atTop (𝓝 0) := by
  have he : Tendsto (fun i => (∑ p ∈ far (j i) (u i), term (j i) (u i) p)/W (j i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (far_zero.comp hj)
    filter_upwards [hu,hj.eventually (eventually_gt_atTop 0)] with i hi hn
    rw [Real.norm_eq_abs]
    exact far_sum hn hi
  rw [← add_zero (0:ℝ)]
  apply (he.add h).congr
  intro i
  rw [← add_div,far,close,sum_sdiff (filter_subset _ _)]
  rfl

theorem free_zero : Tendsto (fun n => loss n 0) atTop (𝓝 0) := by
  refine sum_zero (u:=fun _ => 0) tendsto_id (Eventually.of_forall fun i => ⟨by norm_num,by norm_num⟩) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (⟨2,1⟩ : Index) ∈ idx n :=
    mem_sigma.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by decide⟩
  have h₀ : pt ⟨2,1⟩ = 0 := by simp [pt, Step65.Angle.node]
  have h₁ : (⟨2,1⟩ : Index) ∈ close n 0 := mem_filter.mpr ⟨hp,by
    rw [h₀,sub_zero,abs_zero]
    have : 0<n := by omega
    unfold gap
    positivity⟩
  have hnear : close n 0 = {⟨2,1⟩} := by
    ext p
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp (close_card n 0) p h _ h₁, by rintro rfl;exact h₁⟩
  simp [hnear,term,h₀]

theorem irrational_zero {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a)
    (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 (2*point a)))
    {c : ℝ} (hc : 0 < c) (hs : ∀ᶠ i in atTop, Shift.Avoids (j i) (exp (-(c*j i))) (u i)) :
    Tendsto (fun i => loss (j i) (u i)) atTop (𝓝 0) := by
  have h' : ∀ᶠ i in atTop, u i ∈ Set.Icc (-2:ℝ) 2 := by
    filter_upwards [hs] with i h
    constructor <;> linarith [h.1,h.2.1,exp_pos (-(c*j i))]
  apply sum_zero hj h'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun m : ℕ => c/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hlt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2)))).exists
  have he : Tendsto (fun i => 5*c/√(j i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hj))
  filter_upwards [hj.eventually (eventually_gt_atTop 0),hs,escape (n:=m) hj hu (irr ha hi),
    he.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))] with i hn hi' h1 h2
  rw [Real.dist_eq,sub_zero]
  exact (near_sum hn hc hi' hm h1).trans_lt (by linarith)

end XXZ.Step70.Poles
