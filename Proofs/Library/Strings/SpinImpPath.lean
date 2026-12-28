import StringsIX.SpinImpSupport

/-! Differentiate an ordered closed chain at zero.
The last entry of the list represents the first site of the chain.
Each differentiated factor couples only to its predecessor in
the list, including the last-to-first bond after taking the trace. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix

def raw (W : Q.Weights) (j k p q : Bool) :=
  2*W.s W.η * Matrix.trace (dot (fun a => sectionK W a j k) * sectionK W 0 p q)

def outside (x u : Spins R) (i j : Fin R) : ℂ :=
  if ∀ k, k ≠ i → k ≠ j → x k=u k then 1 else 0

theorem same_outside (x u : Spins R) (r l : List (Fin R)) (p i : Fin R)
    (hn : (r.reverse ++ p::i::l).Nodup)
    (hall : ∀ j, j ∈ r.reverse ++ p::i::l) :
    same x u r * same x u l = outside x u i p := by
  classical
  have hn' := List.nodup_append.mp hn
  have hs := (List.nodup_cons.mp hn'.2.1).1
  have hi := (List.nodup_cons.mp (List.nodup_cons.mp hn'.2.1).2).1
  have he (j : Fin R) : j ∈ r++l ↔ j ≠ i ∧ j ≠ p := by
    rw [List.mem_append]
    constructor
    · rintro (h|h)
      · have e := hn'.2.2 j (by simpa using h)
        exact ⟨e i (by simp),e p (by simp)⟩
      exact ⟨fun g => hi (g ▸ h),fun g => hs (List.mem_cons_of_mem i (g ▸ h))⟩
    rintro ⟨hj,hp⟩
    simpa [hj,hp] using hall j
  rw [←same_append,same_iff]
  simp only [outside,he,and_imp]

def walk (f : Fin R → Fin R → ℂ) (p : Fin R) (l : List (Fin R)) :=
  (((p::l).zip l).map (fun z => f z.2 z.1)).sum

theorem walk_cons (f : Fin R → Fin R → ℂ) (p i : Fin R) (l : List (Fin R)) :
    walk f p (i::l) = f i p + walk f i l := rfl

def insertions (W : Q.Weights) (x u : Spins R) (p : Fin R) (l : List (Fin R)) :=
  2*W.s W.η * Matrix.trace (dot (fun a => line W a x u l) * sectionK W 0 (x p) (u p))

theorem dot_empty (W : Q.Weights) (x u : Spins R) :
    dot (fun a => line W a x u []) = 0 := by
  ext b c
  simp [dot,line]

theorem step_insertions (hW : Physical W) (hw : W.s W.η ≠ 0)
    (x u : Spins R) (p i : Fin R) (l : List (Fin R)) :
    insertions W x u p (i::l) = same x u l * raw W (x i) (u i) (x p) (u p) +
      delta (x p) (u p) * insertions W x u i l := by
  have h := (regular_K W (x i) (u i)).dot_mul (regular_line W x u l)
  simp only [insertions,line_cons,raw,h,add_mul,Matrix.trace_add]
  let C := dot (fun a => line W a x u l)
  have e : Matrix.trace (sectionK W 0 (x i) (u i) * C * sectionK W 0 (x p) (u p)) =
      delta (x p) (u p) * Matrix.trace (C * sectionK W 0 (x i) (u i)) := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,contract (ordinary_sing hW hw (x p) (u p)),
      Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm]
    rfl
  rw [e,Matrix.mul_assoc,contract (line_sing hW hw x u l),Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  unfold C
  ring

def entryBond (W : Q.Weights) (x u : Spins R) (i p : Fin R) :=
  outside x u i p * raw W (x i) (u i) (x p) (u p)

theorem path_insertions (hW : Physical W) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (r : List (Fin R)) (p : Fin R) (l : List (Fin R))
    (hn : (r.reverse ++ p::l).Nodup)
    (hall : ∀ j, j ∈ r.reverse ++ p::l) :
    same x u r * insertions W x u p l = walk (entryBond W x u) p l := by
  induction l generalizing p r with
  | nil => simp [walk,insertions,dot_empty]
  | cons i l ih =>
    have he : (p::r).reverse ++ i::l = r.reverse ++ p::i::l := by simp
    have h := ih (p::r) i (by rwa [he]) (by rwa [he])
    rw [walk_cons,step_insertions hW hw,mul_add,←mul_assoc,same_outside x u r l p i hn hall,←h]
    change _ = outside x u i p * raw W (x i) (u i) (x p) (u p) +
      (delta (x p) (u p) * same x u r) * _
    ring

theorem cycle_insertions (hW : Physical W) (hw : W.s W.η ≠ 0) (x u : Spins R)
    (i p : Fin R) (l : List (Fin R))
    (h : (List.finRange R).reverse = i::(l++[p])) :
    ordinaryJ W x u = walk (entryBond W x u) p (i::(l++[p])) := by
  have hn : (i::(l++[p])).Nodup := by rw [←h];simp [List.nodup_finRange]
  have hall : ∀ j, j ∈ i::(l++[p]) := by rw [←h];simp
  have ha := path_insertions hW hw x u [] i (l++[p]) hn hall
  have he : (p::i::l).Nodup :=
    List.nodup_append_comm.mp (show ((i::l)++[p]).Nodup from hn)
  have hh (j : Fin R) : j ∈ p::i::l := by
    simpa [or_comm,or_assoc,or_left_comm] using hall j
  have e := same_outside x u [] l p i he hh
  rw [show same x u [] = 1 by rfl,one_mul] at e
  rw [ordinaryJ,Matrix.of_apply,h,walk_cons,←ha,show same x u []=1 by rfl,one_mul]
  simp only [line_cons,(regular_K W (x i) (u i)).mark_mul (regular_line W x u (l++[p])),
    final_factor hW hw,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,entryBond,e,insertions,raw]
  rw [Matrix.trace_mul_comm (sectionK W 0 (x i) (u i))]
  ring

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.same_outside
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.step_insertions
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.path_insertions
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.cycle_insertions
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
