import XXZ.PhaseFourFusionArea
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Extraction from countably many moving exceptional sets. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace XXZ.Step70.Fusion

theorem extract {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {B : ℕ → ℤ → ℤ → Set α}
    (h : ∀ i j, Tendsto (fun n => μ.real (B n i j)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ θ ∂μ, ∀ i j, ∀ᶠ n in atTop, θ ∉ B (φ n) i j := by
  let I (k : ℕ) := Finset.Icc (-(k:ℤ)) k
  let bad (k n : ℕ) := ⋃ i ∈ I k, ⋃ j ∈ I k, B n i j
  have hu (k : ℕ) : ∃ n ≥ k, μ.real (bad k n) ≤ (1/2:ℝ)^k := by
    have ht : Tendsto (fun n => ∑ i ∈ I k, ∑ j ∈ I k, μ.real (B n i j)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (I k) (fun i _ => tendsto_finsetSum (I k) (fun j _ => h i j))
    obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop k).and
      (ht.eventually (ge_mem_nhds (show (0:ℝ) < (1/2:ℝ)^k by positivity)))).exists
    refine ⟨n,hn,le_trans ?_ hn'⟩
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
    exact fun i _ => measureReal_biUnion_finset_le _ _
  choose φ hφ hm using hu
  have ht : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one
    (by norm_num) (by norm_num)
  have hh : ∀ k, μ (bad k (φ k)) ≤ ENNReal.ofReal ((1/2:ℝ)^k) := by
    intro k
    rw [←ofReal_measureReal (μ:=μ) (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hm k)
  refine ⟨φ,tendsto_atTop_mono hφ tendsto_id,?_⟩
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ht.tsum_ofReal_ne_top
    (tsum_le_tsum hh))] with θ hθ
  intro i j
  filter_upwards [hθ,eventually_ge_atTop i.natAbs,eventually_ge_atTop j.natAbs] with k hk hi hj
  exact fun h => hk (mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩⟩)

lemma Geometry.around {z : ℤ → ℝ} (h : Geometry z) :
    ∃ i j, Allowed z i 0 ∧ Allowed z 0 j ∧ Allowed z i j := by
  classical
  have hl : ∃ n : ℕ, z (-(n:ℤ)) < z 0 := by
    obtain ⟨i,hi,hi'⟩ := h.2.2.1 _ (h.2.1 0)
    exact ⟨i.natAbs,by rwa [show -(i.natAbs:ℤ)=i by omega]⟩
  have hr : ∃ n : ℕ, z (n:ℤ) < z 0 := by
    obtain ⟨j,hj,hj'⟩ := h.2.2.2 _ (h.2.1 0) 0
    exact ⟨j.toNat,by rwa [Int.toNat_of_nonneg hj.le]⟩
  let i := -(Nat.find hl:ℤ)
  let j := (Nat.find hr:ℤ)
  have hi : z i < z 0 := Nat.find_spec hl
  have hj : z j < z 0 := Nat.find_spec hr
  have hi' : i < 0 := by have : i ≠ 0 := fun h => hi.ne (congrArg z h);unfold i at *;omega
  have hj' : 0 < j := by have : j ≠ 0 := fun h => hj.ne (congrArg z h);unfold j at *;omega
  have hm (k) (h1 : i < k) (h2 : k < j) (h3 : k ≠ 0) : z 0 < z k := by
    apply lt_of_le_of_ne _ (h.1.ne h3.symm)
    apply le_of_not_gt
    intro hk
    rcases lt_or_gt_of_ne h3 with h₄|h₄
    · have ht := Nat.find_min' hl (m:=k.natAbs) (by rwa [show -(k.natAbs:ℤ)=k by omega])
      unfold i at h1;omega
    · have ht := Nat.find_min' hr (m:=k.toNat) (by rwa [Int.toNat_of_nonneg h₄.le])
      unfold j at h2;omega
  have ha : Allowed z i j := by
    refine ⟨hi'.trans hj',?_⟩
    intro k h1 h2
    by_cases hk : k=0
    · exact hk.symm ▸ (show z i < z 0 ∧ z j < z 0 from ⟨hi,hj⟩)
    exact ⟨hi.trans (hm k h1 h2 hk),hj.trans (hm k h1 h2 hk)⟩
  exact ⟨i,j,((show Pivot z i 0 j from ⟨hi',hj',hm⟩).children ha).1,
    ((show Pivot z i 0 j from ⟨hi',hj',hm⟩).children ha).2,ha⟩

end XXZ.Step70.Fusion
end
