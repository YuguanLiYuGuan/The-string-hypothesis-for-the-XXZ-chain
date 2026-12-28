import AnnalsGibbs.MedianBound
import AnnalsGibbs.MedianTilt

/-! A bounded auxiliary field is chosen independently at each length.
No limit of this field or local central limit theorem is required. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}


def Interior (m : ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L in atTop, ε*L ≤ (m L:ℝ) ∧ (m L:ℝ) ≤ (1-ε)*L

theorem interior_of_limit {m : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (h : Tendsto (fun L => (m L:ℝ) / L) atTop (𝓝 ν)) : Interior m := by
  let ε := min ν (1-ν) / 2
  have hp : 0 < ε := half_pos (lt_min hν (sub_pos.mpr hν'))
  have he : ε < ν := by unfold ε; linarith [min_le_left ν (1-ν)]
  have he' : ν < 1-ε := by unfold ε; linarith [min_le_right ν (1-ν)]
  refine ⟨ε,hp,?_⟩
  filter_upwards [h.eventually (lt_mem_nhds he), h.eventually (gt_mem_nhds he'),
    eventually_gt_atTop 0] with L hl hu hL
  exact ⟨(le_div_iff₀ (by positivity : (0:ℝ) < L)).mp hl.le,
    (div_le_iff₀ (by positivity : (0:ℝ) < L)).mp hu.le⟩

theorem bounded_field (b Δ : ℝ) {m : ℕ → ℕ} (hm : Interior m) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∃ s : ℕ → Set.Icc (-Z) Z, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ L in atTop, δ ≤ mass (m L) (freeExponent b (s L).val Δ L) * ((L:ℝ)+1) := by
  obtain ⟨ε,hε,h⟩ := hm
  obtain ⟨Z,hZ,hz⟩ := median_tilt b Δ ε hε
  have hcont : Continuous (fun x : Set.Icc (-Z) Z => x.val) := continuous_subtype_val
  obtain ⟨C,hC⟩ := compact_size (continuous_const (y:=b)) hcont (continuous_const (y:=Δ))
  let δ := 1 / (4 * cutPrice C ^ 4)
  have hv (L : ℕ) : ∃ z : Set.Icc (-Z) Z,
      (ε*L ≤ (m L:ℝ) ∧ (m L:ℝ) ≤ (1-ε)*L) →
        δ ≤ mass (m L) (freeExponent b z.val Δ L) * ((L:ℝ)+1) := by
    by_cases hs : ε*L ≤ (m L:ℝ) ∧ (m L:ℝ) ≤ (1-ε)*L
    · obtain ⟨z,he⟩ := hz L (m L) hs.1 hs.2
      exact ⟨z, fun _ => median_bound b z.val Δ (hC z) _ he⟩
    · exact ⟨⟨Z, neg_le_self hZ, le_rfl⟩, fun e => (hs e).elim⟩
  choose s hs using hv
  refine ⟨Z,hZ,s,δ,?_,h.mono hs⟩
  unfold δ cutPrice
  positivity

#print axioms interior_of_limit
#print axioms bounded_field

end XXZ.AnnalsGibbs.Gibbs.Bond
end
