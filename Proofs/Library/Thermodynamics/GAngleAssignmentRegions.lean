import XXZ.PhaseFourGAngleAssignmentTruncation

/-! Step 70, step70_assignment.md §§3–4. Distinct components use
disjoint sets of discs. The number of exceptional components is bounded
by the number of enlarged discs. The sum of the projection radii is
bounded by the total diameter of all discs. -/
noncomputable section
open Real Set Filter Metric
namespace XXZ.Step70.Angles.ComponentTable
open Assignment

variable {X ι : Type*} [PseudoMetricSpace X] (t : ComponentTable)
  {I J : Finset ι} {c : ι → X} {ρ : ι → ℝ}
  {D : Fin t.size → Finset ι} {S : Fin t.size → Set X}

theorem bad_card_le
    (hd : (↑t.bad : Set (Fin t.size)).PairwiseDisjoint D)
    (he : ∀ i ∈ t.bad, ∃ j ∈ D i, j ∈ J) :
    t.bad.card ≤ J.card := by
  classical
  let E i := (D i).filter fun j => j ∈ J
  have hE : (↑t.bad : Set (Fin t.size)).PairwiseDisjoint E := by
    intro i hi j hj hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hd hi hj hne)
  calc
    t.bad.card = ∑ _i ∈ t.bad, 1 := by simp
    _ ≤ ∑ i ∈ t.bad, (E i).card := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨j,hj,hJ⟩ := he i hi
      exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hJ⟩⟩
    _ = (t.bad.biUnion E).card := (Finset.card_biUnion hE).symm
    _ ≤ J.card := by
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp h).2

theorem sum_radius_le
    (hd : (↑t.bad : Set (Fin t.size)).PairwiseDisjoint D)
    (hI : ∀ i ∈ t.bad, D i ⊆ I) (hr : ∀ j ∈ I, 0 ≤ ρ j) :
    (∑ i ∈ t.bad, 2 * ∑ j ∈ D i, ρ j) ≤ 2 * ∑ j ∈ I, ρ j := by
  classical
  rw [← Finset.mul_sum,← Finset.sum_biUnion hd]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hr j hj)
  intro j hj
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hj
  exact hI i hi h

theorem located_of_cover (p : X → ℝ) (hp : ∀ x y, |p x-p y| ≤ dist x y)
    (hS : ∀ i ∈ t.bad, IsPreconnected (S i))
    (hc : ∀ i ∈ t.bad, ∀ z ∈ S i, ∃ j ∈ D i, z ∈ closedBall (c j) (ρ j))
    (hr : ∀ i ∈ t.bad, ∀ j ∈ D i, 0 ≤ ρ j) {K : ℝ}
    (hpoints : ∀ i ∈ t.bad, ∃ (y : X) (z : Fin (t.data i).numbers → X),
      y ∈ S i ∧ (∀ k, z k ∈ S i) ∧ Spaced Finset.univ (fun _ => ()) (p ∘ z) K) :
    t.Located K (fun i => 2 * ∑ j ∈ D i, ρ j) := by
  intro i hi
  obtain ⟨y,z,hy,hz,hsep⟩ := hpoints i hi
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg (hr i hi)),p y,p ∘ z,hsep,?_⟩
  intro k
  exact (hp _ _).trans (connected_diameter (hS i hi) (hc i hi) (hr i hi) (hz k) hy)

def coverRadius (C D n R : ℝ) :=
  5 * (C*radiusCost R) + 2*(C*(log n)^4)/n^2 + D*n*minRadius n

def RegionBound (C D K n R : ℝ) :=
  ∃ r : Fin t.size → ℝ, t.Located (n*K) r ∧
    (∑ i ∈ t.bad, r i) ≤ 2 * coverRadius C D n R ∧ (t.bad.card:ℝ) ≤ C*(log n)^4

theorem regionBound_of_cover {C F K n R : ℝ}
    (hd : (↑t.bad : Set (Fin t.size)).PairwiseDisjoint D)
    (hI : ∀ i ∈ t.bad, D i ⊆ I) (he : ∀ i ∈ t.bad, ∃ j ∈ D i, j ∈ J)
    (hr : ∀ j ∈ I, 0 ≤ ρ j)
    (h1 : (∑ j ∈ I, ρ j) ≤ coverRadius C F n R)
    (h2 : (J.card:ℝ) ≤ C*(log n)^4)
    (p : X → ℝ) (hp : ∀ x y, |p x-p y| ≤ dist x y)
    (hS : ∀ i ∈ t.bad, IsPreconnected (S i))
    (hc : ∀ i ∈ t.bad, ∀ z ∈ S i, ∃ j ∈ D i, z ∈ closedBall (c j) (ρ j))
    (hpoints : ∀ i ∈ t.bad, ∃ (y : X) (z : Fin (t.data i).numbers → X),
      y ∈ S i ∧ (∀ k, z k ∈ S i) ∧ Spaced Finset.univ (fun _ => ()) (p ∘ z) (n*K)) :
    t.RegionBound C F K n R := by
  refine ⟨_,t.located_of_cover p hp hS hc (fun i hi j hj => hr j (hI i hi hj)) hpoints,?_,?_⟩
  · exact (t.sum_radius_le hd hI hr).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  · exact (Nat.cast_le.mpr (t.bad_card_le hd he)).trans h2

end XXZ.Step70.Angles.ComponentTable

end

/-! Step 70, step70_assignment.md §§3–5. First let n grow while
the disc cutoff R is fixed, then send R to zero. This order permits
the component estimates to depend on the fixed rectangle. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace XXZ.Step70.Angles
open Assignment

namespace ComponentTable

theorem enlarged_radius_sum {ι κ : Type*} {I : Finset ι} {J : Finset κ} {r : ι → ℝ}
    {C D n R : ℝ} (hi : (I.card:ℝ) ≤ C*(log n)^4) (hj : (J.card:ℝ) ≤ D*n)
    (hr : (∑ i ∈ I, r i) ≤ C*radiusCost R) :
    (∑ i ∈ I, (5*r i + 2/n^2)) + (∑ _j ∈ J, minRadius n) ≤ coverRadius C D n R := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,coverRadius]
  have h1 := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2/n^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hj (show 0 ≤ minRadius n from (exp_pos _).le)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 5))
    h1) h2).trans_eq (by ring)

def coverError (C D K n R : ℝ) :=
  4*K*coverRadius C D n R + C*(log n)^4/n

theorem coverError_limit (C D K R : ℝ) :
    Tendsto (fun n : ℕ => coverError C D K n R) atTop (𝓝 (20*K*C*radiusCost R)) := by
  have h0 : Tendsto (fun n : ℕ => C*(log (n:ℝ))^4/n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using log_four_limit.const_mul C
  have h1 : Tendsto (fun n : ℕ => 2*(C*(log (n:ℝ))^4)/n^2) atTop (𝓝 0) := by
    have h := (h0.const_mul 2).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact h.congr (fun n => by
      change 2*(C*(log (n:ℝ))^4/n)/n = _
      rw [← mul_div_assoc,div_div,sq])
  have h2 : Tendsto (fun n : ℕ => D*(n:ℝ)*minRadius n) atTop (𝓝 0) := by
    simpa only [pow_one,mul_assoc,mul_zero] using (minRadius_power_limit 1).const_mul D
  have h := ((((h1.const_add (5*(C*radiusCost R))).add h2).const_mul (4*K)).add h0)
  rw [show 20*K*C*radiusCost R =
    4*K*(5*(C*radiusCost R)+0+0)+0 by ring]
  exact h

theorem RegionBound.error {t : ComponentTable} {n : ℕ} {C D K R : ℝ}
    (h : t.RegionBound C D K n R) (hK : 0 ≤ K) (hn : 0 < n) :
    ((t.deleted:ℝ) + t.badNumbers) / n ≤ t.deleted/(n:ℝ) + coverError C D K n R := by
  obtain ⟨r,hr,hcost,hcard⟩ := h
  have h1 := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2*K by positivity)
  have h2 := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)
  rw [coverError]
  linarith [t.badNumbers_fraction hn hK hr]

end ComponentTable

def RegionAssignment (ν : ℕ → FiniteMeasure Cylinder) (m : ℕ → ℕ) (l M : ℝ)
    (θ ψ : CircleAngle) (g : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ C D K : ℝ, 0 ≤ K ∧
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∃ t : ComponentTable,
      g i = t.selected ∧
      RectangleBounds (ν i) l M θ r ((t.left:ℝ)/m i) ∧
      RectangleBounds (ν i) l M ψ r ((t.right:ℝ)/m i) ∧
      (t.deleted:ℝ) / m i < δ ∧ t.RegionBound C D K (m i) R

theorem RegionAssignment.components {ν : ℕ → FiniteMeasure Cylinder} {m g : ℕ → ℕ}
    {l M : ℝ} {θ ψ : CircleAngle}
    (h : RegionAssignment ν m l M θ ψ g) (hm : Tendsto m atTop atTop) :
    ComponentAssignment ν m l M θ ψ g := by
  intro δ hd
  have hδ : 0 < δ/2 := by positivity
  filter_upwards [h (δ/2) hδ] with r hr
  obtain ⟨C,D,K,hK,hR⟩ := hr
  have h0 : Tendsto (fun R => 20*K*C*radiusCost R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using radiusCost_limit.const_mul (20*K*C)
  obtain ⟨R,hg,hl⟩ := (hR.and (h0.eventually_lt_const hδ)).exists
  have h1 := (ComponentTable.coverError_limit C D K R).comp hm
  filter_upwards [hg,h1.eventually_lt_const hl,hm.eventually (eventually_gt_atTop 0)] with i hi hε hp
  obtain ⟨t,ht,hx,hy,hu,hv⟩ := hi
  exact ⟨t,ht,hx,hy,(hv.error hK hp).trans_lt (by
    simp only [Function.comp_apply] at hε
    linarith)⟩

end XXZ.Step70.Angles

end
