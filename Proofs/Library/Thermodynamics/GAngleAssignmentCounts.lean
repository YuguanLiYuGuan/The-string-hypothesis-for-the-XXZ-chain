import XXZ.PhaseFourGAngleLineOccupation

/-! Step 70, step70_assignment.md §§4–5. Count the selected components
after removing the exceptional ones and those lost to later deletions.
The phase numbers bound all differences, including the exceptional ones. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

structure AssignmentComponent where
  left : ℕ
  right : ℕ
  numbers : ℕ
  exceptional : Bool
  selected : Bool

namespace AssignmentComponent

def Valid (c : AssignmentComponent) : Prop :=
  c.right ≤ c.left ∧ c.left ≤ c.right + c.numbers ∧
    (c.exceptional = false → c.numbers ≤ 1) ∧
    (c.selected = true → c.exceptional = false ∧ c.left = c.right+1)


def deleted (c : AssignmentComponent) : Bool :=
  !c.exceptional && !c.selected && decide (c.right < c.left)

theorem selected_le {c : AssignmentComponent} (h : c.Valid) :
    c.right + (if c.selected then 1 else 0) ≤ c.left := by
  split
  · rename_i hs
    exact (h.2.2.2 hs).2.ge
  · exact h.1

theorem left_le {c : AssignmentComponent} (h : c.Valid) :
    c.left ≤ c.right + (if c.selected then 1 else 0) +
      (if c.deleted then 1 else 0) + (if c.exceptional then c.numbers else 0) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  by_cases he : c.exceptional = true
  · rw [ite_eq_left he]
    omega
  have hf : c.exceptional = false := by cases h : c.exceptional <;> simp_all
  specialize h2 hf
  by_cases hs : c.selected = true
  · have ht := (h3 hs).2
    rw [ite_eq_left hs]
    omega
  have hu : c.selected = false := by cases h : c.selected <;> simp_all
  by_cases hz : c.right < c.left
  · have hd : c.deleted = true := by simp [deleted,hf,hu,hz]
    rw [ite_eq_left hd]
    omega
  · omega

end AssignmentComponent


structure ComponentTable where
  size : ℕ
  data : Fin size → AssignmentComponent
  valid : ∀ i, (data i).Valid

namespace ComponentTable
variable (t : ComponentTable)

def left := ∑ i, (t.data i).left
def right := ∑ i, (t.data i).right
def selected : ℕ := ∑ i, if (t.data i).selected then 1 else 0
def deleted : ℕ := ∑ i, if (t.data i).deleted then 1 else 0
def badNumbers := ∑ i, if (t.data i).exceptional then (t.data i).numbers else 0

theorem bounds :
    t.right + t.selected ≤ t.left ∧
    t.left ≤ t.right + t.selected + t.deleted + t.badNumbers := by
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => AssignmentComponent.selected_le (t.valid i))
    rwa [Finset.sum_add_distrib] at h
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => AssignmentComponent.left_le (t.valid i))
    rwa [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h

theorem normalized_difference {n : ℕ} {δ : ℝ}
    (hd : ((t.deleted : ℝ) + t.badNumbers) / n < δ) :
    |(t.selected:ℝ)/n - ((t.left:ℝ)/n - (t.right:ℝ)/n)| < δ := by
  obtain ⟨h1,h2⟩ := t.bounds
  have h1' : (t.right:ℝ) + t.selected ≤ t.left := by exact_mod_cast h1
  have h2' : (t.left:ℝ) ≤ t.right + (t.selected:ℝ) + t.deleted + t.badNumbers := by exact_mod_cast h2
  rw [← sub_div,← sub_div,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
    ← neg_div]
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans_lt hd

end ComponentTable


def ComponentAssignment (ν : ℕ → FiniteMeasure Cylinder) (n : ℕ → ℕ) (l M : ℝ)
    (θ ψ : CircleAngle) (g : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
    ∃ t : ComponentTable, g i = t.selected ∧
      RectangleBounds (ν i) l M θ r ((t.left:ℝ)/n i) ∧
      RectangleBounds (ν i) l M ψ r ((t.right:ℝ)/n i) ∧
      ((t.deleted:ℝ) + t.badNumbers) / n i < δ

theorem ComponentAssignment.rectangles {ν : ℕ → FiniteMeasure Cylinder} {n g : ℕ → ℕ}
    {l M : ℝ} {θ ψ : CircleAngle}
    (h : ComponentAssignment ν n l M θ ψ g) :
    RectangleAssignment ν l M θ ψ (fun i => (g i:ℝ)/n i) := by
  intro δ hd
  filter_upwards [h δ hd] with r hr
  filter_upwards [hr] with i hi
  obtain ⟨t,ht,h1,h2,h3⟩ := hi
  rw [ht]
  exact ⟨_,_,h1,h2,t.normalized_difference h3⟩

end XXZ.Step70.Angles

end

/-! Step 70, step70_assignment.md §4. Use the nonnegative zero count
in (5) on the subintervals of a single contour. The indices b,d
are vertices. Edge j joins vertices j and j+1. -/
noncomputable section
open Set
namespace XXZ.Step70.Angles.Contour

def CountInequality (q : ℕ → ℕ) (H : ℕ → ℝ) (l r : ℕ) : Prop :=
  ∀ b d j, l ≤ b → d ≤ r → b ≤ j → j < d →
    (∀ i, b ≤ i → i < d → i ≠ j → H i < H j) →
    q j + q (j+1) ≤ q b + q d

structure Endpoints (H : ℕ → ℝ) (b e : ℕ) : Prop where
  ordered : b < e
  dominates : ∀ i, b < i → i < e → H i < H b ∧ H i < H e

variable {q : ℕ → ℕ} {H : ℕ → ℝ} {l r b e i : ℕ}

theorem Endpoints.lower (h : Endpoints H b e)
    (hq : CountInequality q H l r) (hb : l ≤ b) (he : e < r)
    (hi : b < i) (hi' : i ≤ e) :
    q (b+1) ≤ q i ∧ q e ≤ q i := by
  have h1 := hq b i b hb (by omega) le_rfl hi
    (fun t _ _ _ => (h.dominates t (by omega) (by omega)).1)
  have h2 := hq i (e+1) e (by omega) (by omega) hi' (by omega)
    (fun t _ _ _ => (h.dominates t (by omega) (by omega)).2)
  omega

theorem Endpoints.neighbors (h : Endpoints H b e)
    (hq : CountInequality q H l r) (hb : l ≤ b) (he : e < r) :
    q (b+1) = q e :=
  le_antisymm (h.lower hq hb he h.ordered le_rfl).1
    (h.lower hq hb he (Nat.lt_succ_self b) h.ordered).2

theorem Endpoints.larger_right (h : Endpoints H b e)
    (hq : CountInequality q H l r) (hb : l ≤ b) (he : e < r)
    (hlt : H b < H e) : q e ≤ q b := by
  have hh := h.ordered
  have hu : ∀ i, b ≤ i → i < e+1 → i ≠ e → H i < H e := by
    intro i hi hi' hin
    rcases hi.eq_or_lt with ha|ha
    · exact ha ▸ hlt
    · exact (h.dominates i ha (by omega)).2
  have hv := hq b (e+1) e hb (by omega) hh.le (by omega) hu
  omega

theorem Endpoints.interior_constant (h : Endpoints H b e)
    (hq : CountInequality q H l r) (hb : l ≤ b) (he : e < r)
    (hd : InjOn H (Ioo b e)) (hi : b < i) (hi' : i ≤ e) : q i = q e := by
  have fill (n a d : ℕ) (ha : b < a) (hd' : d ≤ e) (hn : d ≤ a+n)
      (hA : q a = q e) (hD : q d = q e) (ha' : a ≤ i) (hd'' : i ≤ d) : q i = q e := by
    induction n generalizing a d with
    | zero =>
      have heq : i = a := by omega
      simpa only [heq] using hA
    | succ n ih =>
      by_cases had : a = d
      · have heq : i = a := by omega
        simpa only [heq] using hA
      have hnon : (Finset.Ico a d).Nonempty := ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
      obtain ⟨k,hk,hmax⟩ := (Finset.Ico a d).exists_max_image H hnon
      obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
      have hm : ∀ t, a ≤ t → t < d → t ≠ k → H t < H k := by
        intro t ht ht' hne
        apply lt_of_le_of_ne (hmax t (Finset.mem_Ico.mpr ⟨ht,ht'⟩))
        exact fun heq => hne (hd (show t ∈ Ioo b e from ⟨by omega,by omega⟩)
          (show k ∈ Ioo b e from ⟨by omega,by omega⟩) heq)
      have hc := hq a d k (by omega) (by omega) hk1 hk2 hm
      have hk3 := (h.lower hq hb he (i:=k) (by omega) (by omega)).2
      have hk4 := (h.lower hq hb he (i:=k+1) (by omega) (by omega)).2
      rcases le_or_gt i k with hik|hik
      · exact ih a k ha (by omega) (by omega) hA (by omega) ha' hik
      · exact ih (k+1) d (by omega) hd' (by omega) (by omega) hD hik hd''
  exact fill e (b+1) e (by omega) le_rfl (by omega) (h.neighbors hq hb he) rfl hi hi'

end XXZ.Step70.Angles.Contour

end

/-! Step 70, step70_assignment.md §4. Apply the subinterval result
to J_U, its two extensions, and J_Z to recover the sign of m_U and
the supply of roots at every internal vertex. -/
noncomputable section
open Set
namespace XXZ.Step70.Angles.Contour

/-- The edges of J_U run from b through e inclusive.
The edges of J_Z run from L through R inclusive. -/
structure Geometry (H : ℕ → ℝ) (L b e R : ℕ) : Prop where
  whole : Endpoints H L R
  inner : Endpoints H b e
  left : Endpoints H L b
  right : Endpoints H e R
  leftDistinct : InjOn H (Ioo L b)
  rightDistinct : InjOn H (Ioo e R)
  higher : H e < H R

variable {H : ℕ → ℝ} {q : ℕ → ℕ} {L b e R : ℕ}

theorem Geometry.counts (h : Geometry H L b e R) (hq : CountInequality q H L (R+1)) :
    q b = q (e+1) ∧ q (b+1) = q e ∧ q (e+1) ≤ q e ∧
      ∀ i, b < i → i ≤ e → q e ≤ q i := by
  have h1 := h.left.ordered
  have h2 := h.inner.ordered
  have h3 := h.right.ordered
  have hZ := h.whole.neighbors hq le_rfl (Nat.lt_succ_self _)
  have hL := h.left.interior_constant hq le_rfl (by omega)
    h.leftDistinct (Nat.lt_succ_self L) h1
  have hR := h.right.interior_constant hq (by omega) (by omega)
    h.rightDistinct (Nat.lt_succ_self e) h3
  have hD := h.right.larger_right hq (by omega) (by omega) h.higher
  exact ⟨hL.symm.trans (hZ.trans hR.symm),h.inner.neighbors hq (by omega) (by omega),
    hR.trans_le hD,fun _ hi hi' => (h.inner.lower hq (by omega) (by omega) hi hi').2⟩

/-- The additional zero count is N_U - m_U in (6). -/
theorem Geometry.component_valid (h : Geometry H L b e R)
    (hq : CountInequality q H L (R+1)) {c : AssignmentComponent}
    (hl : c.left = q e) (hr : c.right = q (e+1))
    {zeros : ℕ} (hcount : zeros + q e = c.numbers + q (e+1))
    (he : c.exceptional = false → c.numbers ≤ 1)
    (hs : c.selected = true → c.exceptional = false ∧ q (e+1) < q e) :
    c.Valid := by
  have hd := (h.counts hq).2.2.1
  refine ⟨by omega,by omega,he,?_⟩
  intro hsel
  obtain ⟨hc,hu⟩ := hs hsel
  have hi := he hc
  exact ⟨hc,by omega⟩

theorem Geometry.supply (h : Geometry H L b e R) (hq : CountInequality q H L (R+1))
    (hsel : q (e+1) < q e) {i : ℕ} (hi : b < i) (hi' : i ≤ e) :
    0 < q i :=
  (Nat.zero_le _).trans_lt (hsel.trans_le ((h.counts hq).2.2.2 i hi hi'))

end XXZ.Step70.Angles.Contour

end
