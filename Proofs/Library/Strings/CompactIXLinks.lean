import StringsIX.CoreBulk

/-! Put the field on links without changing the Hamiltonian when a
suffix is deleted. In zero-based indexing, link i carries the field
at i+1. Link 0 carries the field at 0 as well. Every prefix of at least
two sites therefore has its full field. Reflection gives the same
convention from the opposite end of the free chain. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {b w z Δ B C γ D δ : ℝ} {H : Product.State} {n d : ℕ}

/-- Open chains of two-dimensional spins with link norms at most one.
The physical input H is the Gibbs exponent. The link matrices are
fixed when the chain is shortened on the right. -/
def LinkChain (B : ℝ) (H : Product.State) : Prop :=
  ∃ (A : ℕ → Physical 2) (Y : ∀ n, ℕ → Physical n),
    (∀ i, IsSelfAdjoint (A i) ∧ ‖A i‖ ≤ 1) ∧
    (∀ i t, Y (i+2+t) i = leftPart false (i+2) t (rightPart false i 2 (A i))) ∧
    (∀ n, 2 ≤ n → H n = (-B) • ∑ i ∈ range (n-1), Y n i)

def freeLink (b w Δ : ℝ) (n i : ℕ) : Physical n :=
  pair b Δ 0 n i (i+1) + field w n (i+1) + if i = 0 then field w n 0 else 0

def freePair (b w Δ : ℝ) (i : ℕ) : Physical 2 :=
  pair b Δ 0 2 0 1 + field w 2 1 + if i = 0 then field w 2 0 else 0

theorem freePair_star (b w Δ : ℝ) (i : ℕ) : IsSelfAdjoint (freePair b w Δ i) := by
  unfold IsSelfAdjoint freePair
  split <;> rw [star_add,star_add,pair_star _ _ _ (by decide),field_star]
  · rw [field_star]
  · rw [star_zero]

theorem freePair_norm (b w Δ : ℝ) (i : ℕ) :
    ‖freePair b w Δ i‖ ≤ pairBound b Δ + 2*|w| := by
  unfold freePair
  rw [two_mul,← add_assoc]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (pair_norm ..) (field_norm ..))) ?_)
  split
  · exact field_norm ..
  · rw [norm_zero]; exact abs_nonneg _

theorem freeLink_place (b w Δ : ℝ) (i t : ℕ) :
    freeLink b w Δ (i+2+t) i =
      leftPart false (i+2) t (rightPart false i 2 (freePair b w Δ i)) := by
  have hp := (pair_translates b Δ).2 i t
  have hf (j : ℕ) (hj : j < 2) :
      leftPart false (i+2) t (rightPart false i 2 (field w 2 j)) =
      field w (i+2+t) (i+j) := by
    simp only [field,Sz,right_real,left_real,map_sub,site_translate i t hj]
  unfold freeLink freePair
  split
  · subst i
    rw [map_add,map_add,map_add,map_add,hf 0 (by decide),hf 1 (by decide),←hp]
  · rw [add_zero,add_zero,map_add,map_add,hf 1 (by decide),←hp]

theorem freeLink_sum (b w Δ : ℝ) (hn : 2 ≤ n) :
    freeExponent b w Δ n = ∑ i ∈ range (n-1), freeLink b w Δ n i := by
  have he : (∑ i ∈ range n, field w n i) =
      (∑ i ∈ range (n-1), field w n (i+1)) + field w n 0 := by
    simpa only [show n-1+1 = n by omega] using sum_range_succ' (field w n) (n-1)
  rw [free_sum,he]
  simp only [freeLink,sum_add_distrib,sum_ite_eq',mem_range,
    ite_eq_left (show 0 < n-1 by omega)]
  abel

set_option maxHeartbeats 220000 in
theorem free_links (hB : 0 < B) (hw : pairBound b Δ + 2*|w| ≤ B) :
    LinkChain B (freeExponent b w Δ) := by
  refine ⟨fun i => (-B)⁻¹ • freePair b w Δ i,fun n i => (-B)⁻¹ • freeLink b w Δ n i,
    fun i => ⟨?_,?_⟩,?_,?_⟩
  · rw [IsSelfAdjoint,star_smul,star_trivial,(freePair_star b w Δ i).star_eq]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,abs_of_pos hB]
    exact (inv_mul_le_iff₀ hB).mpr (by rw [mul_one]; exact (freePair_norm ..).trans hw)
  · intro i t
    rw [right_real,left_real]
    exact congrArg (fun X : Physical (i+2+t) => (-B)⁻¹ • X) (freeLink_place b w Δ i t)
  · intro n hn
    rw [← Finset.smul_sum,smul_inv_smul₀ (neg_ne_zero.mpr hB.ne'),freeLink_sum b w Δ hn]

/-- One inverse temperature for all field values with |w-z| < 1. -/
def linkTemperature (b z Δ : ℝ) := pairBound b Δ + 2*(|z|+1)

theorem linkTemperature_pos (b z Δ : ℝ) : 0 < linkTemperature b z Δ :=
  add_pos_of_nonneg_of_pos (pairBound_nonneg b Δ) (by positivity)

theorem nearby_links (b z Δ : ℝ) :
    ∀ᶠ w in 𝓝 z, LinkChain (linkTemperature b z Δ) (freeExponent b w Δ) := by
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  apply free_links (linkTemperature_pos b z Δ)
  rw [Metric.mem_ball,Real.dist_eq] at hw
  unfold linkTemperature
  linarith [abs_sub_abs_le_abs_sub w z]

#print axioms XXZ.StringsIX.Resonance.Model.freePair_star
#print axioms XXZ.StringsIX.Resonance.Model.freePair_norm
#print axioms XXZ.StringsIX.Resonance.Model.freeLink_place
#print axioms XXZ.StringsIX.Resonance.Model.freeLink_sum
#print axioms XXZ.StringsIX.Resonance.Model.free_links
#print axioms XXZ.StringsIX.Resonance.Model.linkTemperature_pos
#print axioms XXZ.StringsIX.Resonance.Model.nearby_links
end XXZ.StringsIX.Resonance.Model
end
