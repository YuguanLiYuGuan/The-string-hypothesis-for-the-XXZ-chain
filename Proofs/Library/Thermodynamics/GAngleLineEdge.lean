import XXZ.PhaseFourGAngleCylinder

/-! Step 70, step70_fusion.md (13). Each string has two end edges.
For irrational angles the larger remainder strictly decreases, so the
right end occurs exactly once and cannot be another left end. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles
namespace Pair

def larger (p : Pair) (α : ℝ) := max (p.a α) (p.b α)
def endEdge (p : Pair) (α : ℝ) := p.phase α + p.rowLength α * (π*α)
def edge (p : Pair) (α : ℝ) (i : ℕ) : AddCircle (2*π) :=
  ((p.phase α + (2*(i:ℝ)-p.rowLength α)*(π*α) : ℝ) : AddCircle (2*π))

variable {p : Pair} {α : ℝ}

theorem larger_advance (h : p.Active α) (hi : Irrational α) :
    (p.advance α).larger α < p.larger α := by
  rcases lt_or_gt_of_ne (p.no_tie hi) with hlt | hlt
  · rw [advance,ite_eq_right (not_lt.mpr hlt.le),ite_eq_left hlt,larger,larger,
      a_right,b_right,max_eq_right hlt.le]
    exact max_lt hlt (sub_lt_self _ h.1.1)
  · rw [advance,ite_eq_left hlt,larger,larger,a_left,b_left,max_eq_left hlt.le]
    exact max_lt (sub_lt_self _ h.2.1) hlt

theorem endEdge_dist (p : Pair) (h : p.Active α) (hi : Irrational α) :
    |p.endEdge α - π| = π * p.larger α := by
  rcases lt_or_gt_of_ne (p.no_tie hi) with hlt | hlt
  · rw [endEdge,p.phase_right hlt,larger,max_eq_right hlt.le,add_sub_cancel_left,
      abs_of_pos (mul_pos pi_pos h.2.1)]
  · rw [endEdge,p.phase_left hlt,larger,max_eq_left hlt.le,sub_right_comm,sub_self,
      zero_sub,abs_neg,abs_of_pos (mul_pos pi_pos h.1.1)]

theorem endEdge_mem (p : Pair) (h : p.Active α) (hi : Irrational α) :
    p.endEdge α ∈ Ioo (0:ℝ) (2*π) := by
  have hm : p.larger α < 1 := max_lt h.1.2 h.2.2
  have ha := abs_lt.mp ((p.endEdge_dist h hi).trans_lt (mul_lt_of_lt_one_right pi_pos hm))
  constructor <;> linarith

theorem edge_last (p : Pair) (α : ℝ) :
    p.edge α (p.rowLength α) = (p.endEdge α : AddCircle (2*π)) := by
  rw [edge,endEdge]
  congr 1
  ring


theorem edge_zero (p : Pair) (α : ℝ) :
    p.edge α 0 = -(p.endEdge α : AddCircle (2*π)) := by
  rw [eq_neg_iff_add_eq_zero,edge,← AddCircle.coe_add,AddCircle.coe_eq_zero_iff]
  unfold phase endEdge
  by_cases h : p.b α < p.a α
  · refine ⟨1 - (p.m:ℤ),?_⟩
    simp only [phase,ite_eq_left h,zsmul_eq_mul]
    push_cast
    ring
  · refine ⟨1 - (p.n:ℤ),?_⟩
    simp only [phase,ite_eq_right h,zsmul_eq_mul]
    push_cast
    ring

theorem angle_plus (p : Pair) (α : ℝ) (i : ℕ) :
    p.angle α i + ((π*α:ℝ) : AddCircle (2*π)) = p.edge α (i+1) := by
  rw [angle,edge,← AddCircle.coe_add]
  congr 1
  push_cast
  ring

theorem angle_minus (p : Pair) (α : ℝ) (i : ℕ) :
    p.angle α i - ((π*α:ℝ) : AddCircle (2*π)) = p.edge α i := by
  rw [angle,edge,← AddCircle.coe_sub]
  congr 1
  ring

end Pair

variable {α : ℝ}

def lineEdge (α : ℝ) (j : ℕ) := ((state α j).endEdge α : AddCircle (2*π))

theorem larger_strictAnti (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    StrictAnti (fun j => (state α j).larger α) :=
  strictAnti_nat_of_succ_lt fun j => Pair.larger_advance (state_active hα j) hi

theorem lineEdge_injective (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) :
    Function.Injective (lineEdge α) := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  have hm (j : ℕ) : (state α j).endEdge α ∈ Ico (0:ℝ) (0+2*π) := by
    rw [zero_add]
    exact Ioo_subset_Ico_self (Pair.endEdge_mem _ (state_active hα _) hi)
  intro j k he
  have hu := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm j) (hm k)).mp he
  apply (larger_strictAnti hα hi).injective
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← Pair.endEdge_dist _ (state_active hα j) hi,← Pair.endEdge_dist _ (state_active hα k) hi,hu]

theorem lineEdge_ne_neg (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j k : ℕ) :
    lineEdge α j ≠ -lineEdge α k := by
  let : Fact (0 < 2*π) := ⟨by positivity⟩
  have hj := Pair.endEdge_mem _ (state_active hα j) hi
  have hk := Pair.endEdge_mem _ (state_active hα k) hi
  have h1 : (state α j).endEdge α ∈ Ico (0:ℝ) (0+2*π) := by
    rw [zero_add]
    exact Ioo_subset_Ico_self hj
  have h2 : 2*π - (state α k).endEdge α ∈ Ico (0:ℝ) (0+2*π) := by
    constructor <;> linarith [hk.1,hk.2]
  intro he
  have hu : (state α j).endEdge α = 2*π - (state α k).endEdge α := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
    exact he
  have hd := Pair.endEdge_dist _ (state_active hα j) hi
  have hb := Pair.endEdge_dist _ (state_active hα k) hi
  have he' : j=k := by
    apply (larger_strictAnti hα hi).injective
    apply mul_left_cancel₀ pi_pos.ne'
    rw [← hd,← hb,show (state α j).endEdge α - π = -((state α k).endEdge α - π) by linarith,abs_neg]
  subst k
  rw [show (state α j).endEdge α - π = 0 by linarith,abs_zero] at hd
  exact (mul_pos pi_pos ((state_active hα j).1.1.trans_le
    (le_max_left _ ((state α j).b α)))).ne hd

end XXZ.Step70.Angles
