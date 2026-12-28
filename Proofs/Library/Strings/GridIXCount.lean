import StringsIX.GridIXZeros
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring

/-! Available positions are counted on the half-open interval (a,d].
Each position corresponds to exactly one integer in an explicit interval.
The discrepancy from the scaled phase increment is at most one. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {k j : ℤ} {a d : ℝ}

def positions (P : ℂ → ℂ) (n a d : ℝ) : Set ℝ :=
  {x | x ∈ Ioc a d ∧ ∃ k, Position P n k x}

def label (P : ℂ → ℂ) (n x : ℝ) : ℤ := ⌊n * (P x).re - 1/2⌋

def labels (P : ℂ → ℂ) (n a d : ℝ) : Finset ℤ :=
  Finset.Ioc (label P n a) (label P n d)

theorem Position.label_eq (h : Position P n k x) (hn : 0 < n) :
    label P n x = k := by
  unfold label
  unfold Position at h
  rw [h,level_mul hn,add_sub_cancel_right,Int.floor_intCast]

theorem mem_labels (hn : 0 < n) :
    k ∈ labels P n a d ↔ level n k ∈ Ioc (P a).re (P d).re := by
  simp only [labels,label,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,level,mem_Ioc,
    lt_div_iff₀ hn,div_le_iff₀ hn,mul_comm n,sub_lt_iff_lt_add,le_sub_iff_add_le]

def Slice (U : Set ℂ) (a d : ℝ) := ∀ x ∈ Icc a d, (x:ℂ) ∈ U

variable (h : Bounds P U b M) (hn : 0 < n) (had : a ≤ d) (hi : Slice U a d)
include h hn had hi

theorem Bounds.labelled (hk : k ∈ labels P n a d) :
    ∃ x ∈ Ioc a d, Position P n k x := by
  have hh := (mem_labels hn).mp hk
  obtain ⟨x,hx,hp⟩ := intermediate_value_Icc had (h.real_continuous hi)
    (show level n k ∈ Icc (P a).re (P d).re from ⟨hh.1.le,hh.2⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2⟩,hp⟩
  intro he
  subst x
  exact hh.1.ne hp

theorem Bounds.bijection : BijOn (label P n) (positions P n a d) (labels P n a d) := by
  constructor
  · rintro x ⟨hx,k,px⟩
    have hx' := hi x ⟨hx.1.le,hx.2⟩
    rw [px.label_eq hn]
    refine (mem_labels hn).mpr ?_
    unfold Position at px
    rw [← px]
    refine ⟨h.real_strict (hi _ ⟨le_rfl,had⟩) hx' hx.1,?_⟩
    rcases hx.2.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (h.real_strict hx' (hi _ ⟨had,le_rfl⟩) hlt).le
  constructor
  · rintro x ⟨hx,k,px⟩ y ⟨hy,j,py⟩ he
    rw [px.label_eq hn,py.label_eq hn] at he
    subst j
    have hx' := hi x ⟨hx.1.le,hx.2⟩
    have hy' := hi y ⟨hy.1.le,hy.2⟩
    unfold Position at px py
    rcases lt_trichotomy x y with hl|hl|hl
    · exact ((h.real_strict hx' hy' hl).ne (px.trans py.symm)).elim
    · exact hl
    exact ((h.real_strict hy' hx' hl).ne (py.trans px.symm)).elim
  intro k hk
  obtain ⟨x,hx,px⟩ := h.labelled hn had hi hk
  exact ⟨x,⟨hx,k,px⟩,px.label_eq hn⟩

theorem Bounds.finite : (positions P n a d).Finite :=
  (h.bijection hn had hi).finite_iff_finite.mpr (labels _ _ _ _).finite_toSet

theorem Bounds.card :
    (positions P n a d).ncard = (labels P n a d).card :=
  (h.bijection hn had hi).ncard_eq.trans (ncard_coe_finset _)

theorem Bounds.count :
    ((positions P n a d).ncard:ℝ) = (label P n d:ℝ) - label P n a := by
  have hle : (P a).re ≤ (P d).re := by
    rcases had.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (h.real_strict (hi _ ⟨le_rfl,had⟩) (hi _ ⟨had,le_rfl⟩) hlt).le
  have hl : label P n a ≤ label P n d :=
    Int.floor_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left hle hn.le) _)
  rw [h.card hn had hi,labels]
  exact_mod_cast Int.card_Ioc_of_le _ _ hl

theorem Bounds.discrepancy :
    |((positions P n a d).ncard:ℝ) - n * ((P d).re - (P a).re)| ≤ 1 := by
  rw [h.count hn had hi]
  unfold label
  apply abs_le.mpr
  constructor
  · linarith only [Int.floor_le (n*(P a).re-1/2),Int.lt_floor_add_one (n*(P d).re-1/2)]
  linarith only [Int.floor_le (n*(P d).re-1/2),Int.lt_floor_add_one (n*(P a).re-1/2)]

theorem Bounds.error :
    |((positions P n a d).ncard:ℝ) / n - ((P d).re - (P a).re)| ≤ 1 / n := by
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact h.discrepancy hn had hi

#print axioms XXZ.StringsIX.GridIX.Position.label_eq
#print axioms XXZ.StringsIX.GridIX.mem_labels
#print axioms XXZ.StringsIX.GridIX.Bounds.labelled
#print axioms XXZ.StringsIX.GridIX.Bounds.bijection
#print axioms XXZ.StringsIX.GridIX.Bounds.finite
#print axioms XXZ.StringsIX.GridIX.Bounds.card
#print axioms XXZ.StringsIX.GridIX.Bounds.count
#print axioms XXZ.StringsIX.GridIX.Bounds.discrepancy
#print axioms XXZ.StringsIX.GridIX.Bounds.error
end XXZ.StringsIX.GridIX
end
