import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

/-- Alternating differences with the empty set carrying a positive sign. -/
def diff (F : Finset I → ℂ) (A B : Finset I) :=
  ∑ U ∈ A.powerset, (-1:ℂ)^U.card * F (U ∪ B)

theorem diff_empty (F : Finset I → ℂ) (B : Finset I) : diff F ∅ B = F B := by simp [diff]

theorem diff_insert (F : Finset I → ℂ) (hi : i ∉ A) (B : Finset I) :
    diff F (insert i A) B = diff F A B - diff F A (insert i B) := by
  rw [diff,sum_powerset_insert hi,sub_eq_add_neg]
  congr 1
  rw [diff,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun U hU => ?_
  have hh := notMem_mono (mem_powerset.mp hU) hi
  rw [card_insert_of_notMem hh,pow_succ,insert_union,union_insert]
  ring

theorem diff_base (hi : i ∉ A) (F : Finset I → ℂ) (B : Finset I) :
    diff F A (insert i B) = diff F A B - diff F (insert i A) B := by
  rw [diff_insert _ hi,sub_sub_cancel]

/-- The only inputs here are separation of disjoint supports and a
small bound for differences at the empty set. -/
structure Control (N : I → Finset I) (F : Finset I → ℂ) : Prop where
  unit : F ∅ = 1
  degree : ∀ i, (N i).card ≤ 2
  localized : ∀ A B : Finset I, Disjoint A B →
    Disjoint (A.biUnion N) B → F (A ∪ B) = F A * F B
  small : ∀ A, ‖diff F A ∅‖ ≤ (1/16:ℝ)^A.card

theorem Control.factor (hc : Control N F) (h : Disjoint A B)
    (he : Disjoint (A.biUnion N) B) : diff F A B = diff F A ∅ * F B := by
  rw [diff,diff,sum_mul]
  refine sum_congr rfl fun U hU => ?_
  have hs : U ⊆ A := mem_powerset.mp hU
  have hd : Disjoint (U.biUnion N) B := by
    apply he.mono_left
    intro j hj
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨k,hs hk,hj⟩
  rw [union_empty,hc.localized _ _ (h.mono_left hs) hd,mul_assoc]

def boundary (N : I → Finset I) (A B : Finset I) := A.biUnion N ∩ B

def cost (N : I → Finset I) (A B : Finset I) : ℝ :=
  (1/16:ℝ)^A.card * 2^(boundary N A B).card

theorem charge {N : I → Finset I} (hd : ∀ i, (N i).card ≤ 2) (hi : i ∉ A) :
    cost N (insert i A) B ≤ cost N A B / 4 := by
  have hs : boundary N (insert i A) B ⊆ N i ∪ boundary N A B := by
    intro j hj
    simp only [boundary,biUnion_insert,mem_inter,mem_union] at *
    tauto
  have he := (card_le_card hs).trans (card_union_le ..)
  have hx : (boundary N (insert i A) B).card ≤ 2 + (boundary N A B).card :=
    le_trans he (Nat.add_le_add_right (hd i) _)
  unfold cost
  rw [card_insert_of_notMem hi,pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hx)
    (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

theorem near (i : I) (hi : i ∉ B) (hj : i ∈ A.biUnion N) :
    cost N A (insert i B) = 2 * cost N A B := by
  have hb : boundary N A (insert i B) = insert i (boundary N A B) := by
    ext j; simp only [boundary,mem_inter,mem_insert]; grind
  have hq : i ∉ boundary N A B := fun h => hi (mem_inter.mp h).2
  rw [cost,cost,hb,card_insert_of_notMem hq,pow_succ]
  ring

#print axioms charge
end XXZ.StringsIX.FiniteDifference
end
