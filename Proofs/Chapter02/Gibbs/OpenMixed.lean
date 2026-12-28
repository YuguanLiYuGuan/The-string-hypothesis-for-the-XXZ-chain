import AnnalsGibbs.OpenRows

/-! The auxiliary space of the second monodromy and the physical spin
are interchanged in the three-spin Yang–Baxter identity. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

open BetheFusion

private theorem flipR (η u : ℂ) (a b c d : Bool) :
    R η u a b c d = R η u b a d c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [R]

set_option maxHeartbeats 1200000 in
theorem local_mixed (n : Fin L) (η u v : ℂ) :
    left (S n η u) * rmat L η (u+v) * right (S n η v) =
      right (S n η v) * rmat L η (u+v) * left (S n η u) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  rw [LRL,RLR]
  apply test
  intro w s
  let f : Amplitude := fun i y j => if i = c then if j = d then w (put n y s) else 0 else 0
  have h := congrFun (congrFun (congrFun (yangBaxter (u+v) v η f) a) (bit n s)) b
  have hp (x y : Bool) : put n y (put n x s) = put n y s := by
    cases x <;> cases y <;> simp [put]
  have hb (x : Bool) : bit n (put n x s) = x := by cases x <;> simp [put,bit]
  simp only [add_sub_cancel_right,R_first,R_second,R_physical,f,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel] at h
  simp only [sum_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul,← mulVec_mulVec,
    Finset.sum_apply,site_act,hp,hb]
  simp only [Finset.mul_sum] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rw [flipR η v j y,mul_left_comm]
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun y _ => ?_
    rw [flipR η v,mul_left_comm]

theorem one_left : left (1 : Row L) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  by_cases h : b = d <;> simp [left,Matrix.one_apply,h]

theorem one_right : right (1 : Row L) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  by_cases h : a = c <;> simp [right,Matrix.one_apply,h]

def back (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) := T l.reverse η (-θ) u

theorem back_cons (i : Fin L) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    back (i::l) η θ u = back l η θ u * S i η (u+θ i) := by
  simp [back,T,U,Block.row_full,S,show (Block.ends L 1 1).full (sinh η) = 1 from
    T_nil η θ u]

private theorem move {X Y Z W V : Pair L}
    (h : Y * Z * W = W * Z * Y) (k : X * Z * V = V * Z * X)
    (hX : Commute X W) (hY : Commute Y V) :
    (X * Y) * Z * (W * V) = (W * V) * Z * (X * Y) := by
  calc
    _ = X * (Y * Z * W) * V := by simp only [mul_assoc]
    _ = (X * W) * Z * (Y * V) := by rw [h]; simp only [mul_assoc]
    _ = W * (X * Z * V) * Y := by rw [hX.eq,hY.eq]; simp only [mul_assoc]
    _ = _ := by rw [k]; simp only [mul_assoc]

theorem mixed {l : List (Fin L)} (hl : l.Nodup) (η : ℂ) (θ : Fin L → ℂ) (u v : ℂ) :
    left (back l η θ u) * rmat L η (u+v) * right (T l η θ v) =
      right (T l η θ v) * rmat L η (u+v) * left (back l η θ u) := by
  induction l with
  | nil => simp [back,T_nil,one_left,one_right]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [back_cons,T_cons,left_map,right_map]
    have ht := local_mixed i η (u+θ i) (v-θ i)
    rw [show u+θ i+(v-θ i) = u+v by ring] at ht
    exact move ht (ih hn)
      (lifts _ _ (disjoint (by simpa using hi : i ∉ l.reverse) η (-θ) u (v-θ i)))
      (lifts _ _ fun a b c d => (disjoint hi η θ v (u+θ i) c d a b).symm)

#print axioms mixed

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
