import AnnalsGibbs.OpenMixed

/-! Dressing the diagonal solution by two monodromies with opposite
shifts. The parameter q is the boundary ratio -2g₋ / sinh η. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

def b (q u : ℂ) := cosh u + q * sinh u

def K (L : ℕ) (η q u : ℂ) := (Block.ends L (b q u) (b q (-u))).full (sinh η)

def mono (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :=
  Block.row η (fun j => u - θ j)
    (Block.join (sinh η) (Block.ends L (b q u) (b q (-u)))
      (Block.row η (fun j => u + θ j) (Block.ends L 1 1) l.reverse)) l

def monodromy (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :=
  (mono l η θ q u).full (sinh η)

theorem factor (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :
    monodromy l η θ q u = T l η θ u * K L η q u * back l η θ u := by
  simp [monodromy,mono,T,U,back,Block.row_full,Block.full_join,K,mul_assoc,
    show (Block.ends L 1 1).full (sinh η) = 1 from T_nil η θ u]

theorem boundary_scalar (q u v : ℂ) :
    sinh (u-v) * (b q u * b q v) + sinh (u+v) * (b q (-u) * b q v) =
    sinh (u+v) * (b q (-v) * b q u) + sinh (u-v) * (b q (-v) * b q (-u)) := by
  simp only [b,sinh_neg,cosh_neg,sinh_add,sinh_sub]
  ring

def RE (η u v : ℂ) (P Q : Row L) :=
    rmat L η (u-v) * (left P * rmat L η (u+v) * right Q) =
      right Q * rmat L η (u+v) * left P * rmat L η (u-v)

set_option maxHeartbeats 2000000 in
theorem boundary (L : ℕ) (η q u v : ℂ) : RE η u v (K L η q u) (K L η q v) := by
  unfold RE
  ext ⟨a,b'⟩ ⟨c,d⟩ : 1
  have hk (u : ℂ) (a b' : Bool) :
      K L η q u a b' = if a = b' then (if a then b q (-u) else b q u) • (1 : Op L) else 0 := by
    cases a <;> cases b' <;> simp [K,Block.full,Block.ends]
  rw [rmat_mul,mul_rmat]
  simp only [LRL,RLR,hk,ite_mul,mul_ite,mul_zero,zero_mul,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero,
    Finset.sum_ite_irrel,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul]
  cases a <;> cases b' <;> cases c <;> cases d <;>
    simp only [Fintype.sum_bool,R,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
      and_true,true_and,and_false,false_and,ite_false,ite_true,zero_mul,mul_zero,
      zero_smul,add_zero,zero_add,← add_smul]
  all_goals
    apply congrArg (fun w : ℂ => w • (1 : Op L))
    first | ring1 | linear_combination sinh η * boundary_scalar q u v |
      linear_combination -sinh η * boundary_scalar q u v

theorem commute_K (η q u : ℂ) (P : Row L) (i j k m : Bool) :
    Commute (K L η q u i j) (P k m) := by
  cases i <;> cases j <;> simp [K,Block.full,Block.ends,Commute,SemiconjBy,
    smul_mul_assoc,mul_smul_comm]

theorem mixed_rev {l : List (Fin L)} (hl : l.Nodup) (η : ℂ) (θ : Fin L → ℂ) (u v : ℂ) :
    left (T l η θ u) * rmat L η (u+v) * right (back l η θ v) =
      right (back l η θ v) * rmat L η (u+v) * left (T l η θ u) := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  have h := congrArg (fun X : Pair L => X (b,a) (d,c)) (mixed hl η θ v u).symm
  rw [add_comm v u,LRL,RLR] at h
  rw [LRL,RLR]
  simp only [show ∀ i j, R η (u+v) i b c j = R η (u+v) b i j c from fun i j => by
    cases i <;> cases j <;> cases b <;> cases c <;> simp [R],
    show ∀ i j, R η (u+v) a j i d = R η (u+v) j a d i from fun i j => by
      cases i <;> cases j <;> cases a <;> cases d <;> simp [R]]
  exact h

private theorem dress {M : Type} [Monoid M] {x y a b k m p q : M}
    (f : x * (a * b) = b * a * x) (g : x * (p * q) = q * p * x)
    (h : x * (k * y * m) = m * y * k * x)
    (i : p * y * b = b * y * p) (j : a * y * q = q * y * a)
    (s : Commute k b) (t : Commute p m) (r : Commute a m) (z : Commute k q) :
    x * (a * k * p * y * (b * m * q)) = b * m * q * y * (a * k * p) * x := by
  calc
    _ = x * (a * k * (p * y * b) * m * q) := by simp only [mul_assoc]
    _ = x * (a * (k * b) * y * (p * m) * q) := by rw [i]; simp only [mul_assoc]
    _ = x * (a * b) * (k * y * m) * (p * q) := by rw [s.eq,t.eq]; simp only [mul_assoc]
    _ = b * a * (x * (k * y * m)) * (p * q) := by rw [f]; simp only [mul_assoc]
    _ = b * (a * m) * y * k * (x * (p * q)) := by rw [h]; simp only [mul_assoc]
    _ = b * m * a * y * (k * q) * p * x := by rw [g,r.eq]; simp only [mul_assoc]
    _ = b * m * (a * y * q) * k * p * x := by rw [z.eq]; simp only [mul_assoc]
    _ = _ := by rw [j]; simp only [mul_assoc]

theorem reflection {l : List (Fin L)} (hl : l.Nodup) (η : ℂ) (θ : Fin L → ℂ) (q u v : ℂ) :
    RE η u v (monodromy l η θ q u) (monodromy l η θ q v) := by
  unfold RE
  simp only [factor,left_map,right_map]
  exact dress (lift_RTT _ _ _ _ (chain_RTT hl η θ u v))
    (lift_RTT _ _ _ _ (chain_RTT (List.nodup_reverse.mpr hl) η (-θ) u v)) (boundary L η q u v)
    (mixed hl η θ u v) (mixed_rev hl η θ u v)
    (lifts _ _ (commute_K _ _ _ _)) (lifts _ _ fun a b c d => (commute_K _ _ _ _ c d a b).symm)
    (lifts _ _ fun a b c d => (commute_K _ _ _ _ c d a b).symm) (lifts _ _ (commute_K _ _ _ _))

#print axioms factor
#print axioms reflection

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
