import AnnalsGibbs.ActionExchange

/-! Moving a diagonal entry through an arbitrary number of B factors.
Each replacement j in the induction step has two contributions. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

variable {I : Type} [DecidableEq I] {η : ℂ}

theorem scalar_exchange {u a b : ℂ} (ha : sinh (u-a) ≠ 0) (hb : sinh (u-b) ≠ 0)
    (hab : sinh (a-b) ≠ 0) (e : ℂ) :
    F e (u-a) * G e (u-b) + G e (u-a) * G e (a-b) = G e (u-b) * F e (b-a) := by
  simp only [F,G,show b-a = -(a-b) by ring,show -(a-b)-e = -(a-b+e) by ring,
    sinh_neg]
  field_simp
  rw [show u-b = (u-a)+(a-b) by ring,sinh_add,sinh_sub,sinh_add]
  ring

variable {B M : ℂ → Op L} (hc : ∀ x y, Commute (B x) (B y)) (v : I → ℂ)

def create (hc : ∀ x y, Commute (B x) (B y)) (v : I → ℂ) (s : Finset I) :=
  s.noncommProd (fun i => B (v i)) (fun _ _ _ _ _ => hc _ _)

theorem create_ins {i : I} {s : Finset I} (hi : i ∉ s) :
    create hc v (insert i s) = B (v i) * create hc v s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

def coeff (η : ℂ) (v : I → ℂ) (s : Finset I) (u : ℂ) := ∏ i ∈ s, F η (u - v i)

theorem coeff_ins {i : I} {s : Finset I} (hi : i ∉ s) (u : ℂ) :
    coeff η v (insert i s) u = F η (u-v i) * coeff η v s u :=
  Finset.prod_insert hi

set_option maxHeartbeats 1000000 in
theorem off_shell
    (law : ∀ x y, sinh (x-y) ≠ 0 → M x * B y =
      F η (x-y) • (B y * M x) + G η (x-y) • (B x * M y))
    (hv : ∀ i j, i ≠ j → sinh (v i - v j) ≠ 0)
    (s : Finset I) (u : ℂ) (hu : ∀ i ∈ s, sinh (u-v i) ≠ 0) :
    M u * create hc v s = coeff η v s u • (create hc v s * M u) +
    ∑ j ∈ s, (G η (u-v j) * coeff η v (s.erase j) (v j)) •
      (B u * (create hc v (s.erase j) * M (v j))) := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have hz : create hc v ∅ = 1 := rfl
    simp [hz,coeff]
  | @insert i s hi ih =>
    have hu' (j) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    have hi' (j) (hj : j ∈ s) := hv i j (fun h => hi (h.symm ▸ hj))
    have hui := hu i (Finset.mem_insert_self _ _)
    rw [create_ins hc v hi,← mul_assoc,law u (v i) hui,add_mul,smul_mul_assoc,
      smul_mul_assoc,mul_assoc,mul_assoc,ih u hu',ih (v i) hi',coeff_ins v hi,
      Finset.sum_insert hi,Finset.erase_insert hi]
    simp only [mul_add,smul_add,mul_smul_comm,smul_smul,Finset.mul_sum,Finset.smul_sum,
      mul_assoc]
    rw [add_add_add_comm,add_assoc]
    congr 1
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    have hn : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hij,coeff_ins v hn,create_ins hc v hn,
      ← mul_assoc (B (v i)) (B u),(hc (v i) u).eq,mul_assoc,← add_smul]
    simp only [← mul_assoc,← add_mul,scalar_exchange hui (hu' j hj) (hi' j hj)]

#print axioms scalar_exchange
#print axioms create_ins
#print axioms off_shell
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
