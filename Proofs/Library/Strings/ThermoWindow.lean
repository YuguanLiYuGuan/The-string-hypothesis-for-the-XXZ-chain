import StringsIX.EnsembleLaw
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max

/-! Choose a shrinking density window by minimizing the sum of its
radius and its tail probability among L+1 fixed radii. -/
noncomputable section
namespace XXZ.StringsIX.Ensemble
open Filter Finset
open scoped Topology
variable {p : ℕ → ℕ → ℝ} {ν : ℝ}

def outside (p : ℕ → ℕ → ℝ) (ν : ℝ) (L : ℕ) (ε : ℝ) :=
  ∑ m ∈ range (L+1), if |(m:ℝ)/L-ν| < ε then 0 else p L m

theorem outside_nonneg (hp : ∀ L m, 0 ≤ p L m) (L : ℕ) (ε : ℝ) :
    0 ≤ outside p ν L ε :=
  sum_nonneg (fun _ _ => by split; exact le_rfl; exact hp _ _)

theorem shrink (hp : ∀ L m, 0 ≤ p L m)
    (h : ∀ ε > 0, Tendsto (fun L => outside p ν L ε) atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun L => outside p ν L (a L)) atTop (𝓝 0) := by
  let c := fun k : ℕ => 1/((k:ℝ)+1)
  let g := fun L k => c k + outside p ν L (c k)
  have ex (L : ℕ) := Finset.exists_min_image (range (L+1)) (g L) (by simp)
  choose i _ hi using ex
  have hc (k : ℕ) : 0 < c k := by unfold c; positivity
  have hv (L : ℕ) := outside_nonneg (ν:=ν) hp L (c (i L))
  have hl : Tendsto (fun L => g L (i L)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (half_pos he))).exists
    change c k < ε/2 at hk
    filter_upwards [eventually_ge_atTop k,(h (c k) (hc k)).eventually
      (gt_mem_nhds (half_pos he))] with L hL hh
    have hpos : 0 ≤ g L (i L) := add_nonneg (hc _).le (hv L)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hpos]
    exact lt_of_le_of_lt (hi L k (by simpa using hL)) ((add_lt_add hk hh).trans_eq (add_halves _))
  refine ⟨fun L => c (i L),?_,?_⟩
  · exact squeeze_zero (fun _ => (hc _).le) (fun L => le_add_of_nonneg_right (hv L)) hl
  · exact squeeze_zero hv (fun _ => le_add_of_nonneg_left (hc _).le) hl

#print axioms shrink
end XXZ.StringsIX.Ensemble
end
