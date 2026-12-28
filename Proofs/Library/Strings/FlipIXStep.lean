import StringsIX.FlipIXPeriod

/-! The local alternating identity and its ordered product. The auxiliary
and physical signs at any intermediate cut occur twice and cancel. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

def edge (j : ℕ) (a : Bool) (r : Finset (Fin L)) := colour j a * cut j r

theorem edge_sq (j : ℕ) (a : Bool) (r : Finset (Fin L)) :
    edge j a r * edge j a r = 1 := by
  rw [edge,mul_mul_mul_comm,colour_sq,cut_sq,one_mul]

theorem lower_support {i : Fin L} {r t : Finset (Fin L)}
    (h : lower i r t ≠ 0) : i ∉ t ∧ r = insert i t := by
  by_cases hi : i ∈ t
  · simp [lower,hi] at h
  refine ⟨hi,?_⟩
  by_contra he
  simp [lower,hi,Pi.single_eq_of_ne he] at h

theorem edge_exchange {i : Fin L} {r t : Finset (Fin L)} (h : lower i r t ≠ 0) :
    edge (i.val+1) false r * edge i.val true t = 1 ∧
    edge (i.val+1) true t * edge i.val false r = 1 := by
  obtain ⟨hi,rfl⟩ := lower_support h
  have hf (j : ℕ) (r : Finset (Fin L)) : edge j false r = cut j r := one_mul _
  constructor
  · rw [hf,(cut_add hi).1]
    exact edge_sq _ _ _
  rw [hf,(cut_add hi).2,edge,cut_skip hi,mul_mul_mul_comm,colour_sq,cut_sq,one_mul]

theorem edge_same (i : Fin L) (a : Bool) (r : Finset (Fin L)) :
    edge (i.val+1) a r * edge i.val a r =
      (if a then (-1:ℂ) else 1) * (if i ∈ r then -1 else 1) := by
  rw [edge,edge,mul_mul_mul_comm,cut_step]
  cases a
  · simp [colour]
  simp only [colour_step,ite_true]

theorem Period.site_entry (h : Period z Ω) (i : Fin L) (η u : ℂ)
    (a d : Bool) (r t : Finset (Fin L)) :
    site i z (Ω-η) (-u) a d r t =
      edge (i.val+1) a r * edge i.val d t * site i z η u a d r t := by
  cases a <;> cases d <;>
    simp only [site,Block.full,of_apply,Bool.false_eq_true,ite_false,ite_true,
      Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply,Matrix.diagonal_apply,
      h.crossing,h.reflect_s,h.odd_s]
  · by_cases he : r = t
    · subst t
      by_cases hi : i ∈ r <;> simp [edge_same,hi]
    simp [he]
  · by_cases he : lower i r t = 0
    · simp [he]
    rw [(edge_exchange he).1,one_mul]
  · by_cases he : lower i t r = 0
    · simp [he]
    rw [(edge_exchange he).2,one_mul]
  by_cases he : r = t
  · subst t
    by_cases hi : i ∈ r <;> simp [edge_same,hi]
  simp [he]

theorem site_symmetric (i : Fin L) (z η u : ℂ) (a d : Bool) (r t : Finset (Fin L)) :
    site i z η u a d r t = site i z η u d a t r := by
  by_cases he : r = t
  · subst t
    cases a <;> cases d <;> rfl
  cases a <;> cases d <;> simp [site,Block.full,he,Ne.symm he]

theorem row_empty (z η u : ℂ) (a d : Bool) (r t : Finset (Fin L)) :
    row [] z η u a d r t = if a = d then (if r = t then 1 else 0) else 0 := by
  by_cases h : a = d <;> simp [row,Matrix.one_apply,h]

theorem row_cons (i : Fin L) (l : List (Fin L)) (z η u : ℂ)
    (a d : Bool) (r t : Finset (Fin L)) :
    row (i::l) z η u a d r t =
      ∑ b, ∑ v, site i z η u a b r v * row l z η u b d v t := by
  rw [show row (i::l) z η u = site i z η u * row l z η u by simp [row],
    Matrix.mul_apply,Matrix.sum_apply]
  simp only [Matrix.mul_apply]

theorem row_reverse (l : List (Fin L)) (z η u : ℂ) (a d : Bool)
    (r t : Finset (Fin L)) : row l.reverse z η u a d r t = row l z η u d a t r := by
  induction l generalizing a d r t with
  | nil =>
    simp only [List.reverse_nil,row_empty]
    simp [eq_comm]
  | cons i l ih =>
    rw [row_cons,show row (i::l).reverse z η u =
      row l.reverse z η u * site i z η u by simp [row],
      Matrix.mul_apply,Matrix.sum_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun v _ => ?_
    rw [ih,site_symmetric,mul_comm]

def Descends (l : List (Fin L)) : Prop :=
  ∀ j (hj : j < l.length), (l[j]).val + j + 1 = l.length

theorem descends_range (L : ℕ) : Descends (List.finRange L).reverse := by
  intro j hj
  have hlt : j < L := by simpa using hj
  rw [List.getElem_reverse,List.getElem_finRange]
  simp only [List.length_reverse,List.length_finRange,Fin.val_cast]
  omega

theorem descends_cons {i : Fin L} (h : Descends (i::l)) :
    i.val = l.length ∧ Descends l := by
  constructor
  · have he := h 0 (by simp)
    change i.val + 0 + 1 = l.length + 1 at he
    omega
  intro j hj
  have he := h (j+1) (by simpa using hj)
  simp only [List.getElem_cons_succ,List.length_cons] at he
  omega

theorem cancel (a x y b d : ℂ) (hx : x*x = 1) :
    (a*x*b) * (x*y*d) = a*y*(b*d) := by
  calc
    _ = (x*x)*(a*y*(b*d)) := by ring
    _ = _ := by rw [hx,one_mul]

theorem Period.row_entry (h : Period z Ω) (hl : Descends l) (η u : ℂ)
    (a d : Bool) (r t : Finset (Fin L)) :
    row l z (Ω-η) (-u) a d r t =
      edge l.length a r * edge 0 d t * row l z η u a d r t := by
  induction l generalizing a d r t with
  | nil =>
    by_cases ha : a = d <;> by_cases hr : r = t <;> simp [ha,hr,row_empty,edge_sq]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := descends_cons hl
    rw [row_cons,row_cons,List.length_cons,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [h.site_entry,ih ht,hi]
    exact cancel _ _ _ _ _ (edge_sq _ _ _)

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.edge_sq
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.lower_support
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.edge_exchange
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.edge_same
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.site_entry
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.site_symmetric
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.row_empty
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.row_cons
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.row_reverse
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.descends_range
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.descends_cons
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.cancel
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.row_entry
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
