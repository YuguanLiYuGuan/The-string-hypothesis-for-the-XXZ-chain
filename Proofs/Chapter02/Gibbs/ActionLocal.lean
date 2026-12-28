import AnnalsGibbs.GenericResult
import XXZ.BetheReflectionEquation

/-! In the full spin space, the local coefficient has a two-term sum
over the input spin. We use the three-spin identity of BetheFusion. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

abbrev Word (L : ℕ) := Finset (Fin L)
abbrev Row (L : ℕ) := Matrix Bool Bool (Op L)

def R (η u : ℂ) (a b c d : Bool) : ℂ :=
  if a = c ∧ b = d then (if a = b then sinh (u+η) else sinh u)
  else if a = d ∧ b = c then sinh η else 0

def S (i : Fin L) (η u : ℂ) := (Block.site i η u).full (sinh η)

def put (i : Fin L) (x : Bool) (s : Word L) := if x then insert i s else s.erase i
def bit (i : Fin L) (s : Word L) := decide (i ∈ s)

theorem lower_act (i : Fin L) (w : Word L → ℂ) (s : Word L) :
    (lower i *ᵥ w) s = if i ∈ s then w (s.erase i) else 0 := by
  rw [mulVec,dotProduct,Finset.sum_eq_single (s.erase i)]
  · by_cases hi : i ∈ s
    · simp [lower,Pi.single_apply,hi]
    · have he : s ≠ insert i s := by
        intro h
        exact hi (h.symm ▸ Finset.mem_insert_self _ _)
      simp [lower,Pi.single_apply,hi,he]
  · intro t _ ht
    by_cases hi : i ∈ t
    · simp [lower,hi]
    have he : s ≠ insert i t := by
      intro h
      simp [h,Finset.erase_insert hi] at ht
    simp [lower,hi,Pi.single_apply,he]
  · simp

theorem site_act (i : Fin L) (η u : ℂ) (a b : Bool) (w : Word L → ℂ) (s : Word L) :
    (S i η u a b *ᵥ w) s = ∑ y, R η u a (bit i s) b y * w (put i y s) := by
  have ht : ((lower i)ᵀ *ᵥ w) s = if i ∈ s then 0 else w (insert i s) := by
    by_cases hi : i ∈ s <;> simp [mulVec,dotProduct,lower,hi,Pi.single_apply]
  cases a <;> cases b <;> by_cases h : i ∈ s <;>
    simp [S,Block.full,Block.site,mulVec_diagonal,R,bit,put,h,smul_mulVec,ht,
      lower_act,Finset.insert_eq_of_mem,Finset.erase_eq_of_notMem]

theorem test {M N : Op L} (h : ∀ (w : Word L → ℂ) s, (M *ᵥ w) s = (N *ᵥ w) s) :
    M = N := by
  ext s t
  simpa [mulVec_single_one] using h (Pi.single t 1) s

theorem distant {i j : Fin L} (h : i ≠ j) (η u v : ℂ) (a b c d : Bool) :
    Commute (S i η u a b) (S j η v c d) := by
  have hp (x y : Bool) (s : Word L) : put j y (put i x s) = put i x (put j y s) := by
    ext k
    cases x <;> cases y <;> by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp_all [put]
  have hb {i j : Fin L} (h : i ≠ j) (x : Bool) (s : Word L) :
      bit j (put i x s) = bit j s := by cases x <;> simp [put,bit,h.symm]
  apply test
  intro w s
  simp only [← mulVec_mulVec,site_act,hb h,hb h.symm,Finset.mul_sum,hp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def U (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :=
  Block.row η (fun j => u - θ j) (Block.ends L 1 1) l

def transfer (M : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (z u : ℂ) :
    Matrix (Sector L M) (Sector L M) ℂ :=
  ((U l η θ u).A + z • (U l η θ u).D).submatrix Subtype.val Subtype.val

def RTT (η u : ℂ) (P Q : Row L) : Prop :=
  ∀ a b c d, (∑ i, ∑ j, R η u a b i j • (P i c * Q j d)) =
    ∑ i, ∑ j, R η u i j c d • (Q b j * P a i)

open BetheFusion

theorem R_apply (η u : ℂ) (a b : Bool) (w : Bool → Bool → ℂ) :
    (∑ i, ∑ j, R η u a b i j * w i j) =
    if a = b then sinh (u+η) * w a b else sinh u * w a b + sinh η * w b a := by
  cases a <;> cases b <;> simp [R,add_comm]

theorem R_first (η u : ℂ) (w : Amplitude) (a b x : Bool) :
    first (sinh (u+η)) (sinh u) (sinh η) w a b x =
    ∑ i, ∑ j, R η u a b i j * w i j x := (R_apply η u a b (fun i j => w i j x)).symm
theorem R_second (η u : ℂ) (w : Amplitude) (a b x : Bool) :
    second (sinh (u+η)) (sinh u) (sinh η) w a b x =
    ∑ i, ∑ j, R η u a x i j * w i b j := (R_apply η u a x (fun i j => w i b j)).symm
theorem R_physical (η u : ℂ) (w : Amplitude) (a b x : Bool) :
    physical (sinh (u+η)) (sinh u) (sinh η) w a b x =
    ∑ i, ∑ j, R η u b x i j * w a i j := (R_apply η u b x (w a)).symm

set_option maxHeartbeats 800000 in
theorem local_RTT (n : Fin L) (η u v : ℂ) : RTT η (u-v) (S n η u) (S n η v) := by
  intro a b c d
  apply test
  intro w s
  let f : Amplitude := fun i j y => if i = c then if j = d then w (put n y s) else 0 else 0
  have h := congrFun (congrFun (congrFun (yangBaxter u v η f) a) b) (bit n s)
  have hp (x y : Bool) : put n y (put n x s) = put n y s := by
    cases x <;> cases y <;> simp [put]
  have hb (x : Bool) : bit n (put n x s) = x := by cases x <;> simp [put,bit]
  simp only [R_first,R_second,R_physical,f,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_ite_irrel] at h
  simp only [sum_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul,← mulVec_mulVec,
    Finset.sum_apply,site_act,hp,hb]
  rw [h,Finset.sum_comm (f := fun i j =>
    R η (u-v) i j c d * ∑ z, R η v b (bit n s) j z * ∑ y, R η u a z i y * w (put n y s))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

#print axioms lower_act
#print axioms site_act
#print axioms distant
#print axioms local_RTT
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
