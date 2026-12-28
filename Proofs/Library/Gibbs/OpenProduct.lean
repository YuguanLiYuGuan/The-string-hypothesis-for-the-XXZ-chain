import AnnalsGibbs.OpenLaw

/-! Moving the diagonal entries through a finite product. The choice
of which root to replace is independent of the auxiliary index. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

variable {η u a v : ℂ}

theorem Regular.diff (h : Regular η u a) (i j : Bool) :
    sinh (z η u i - z η a j) ≠ 0 := by
  cases i <;> cases j
  · exact h.x
  · change sinh (u-(-a-η)) ≠ 0
    rw [show u-(-a-η) = u+a+η by ring]
    exact h.y
  · change sinh (-u-η-a) ≠ 0
    rw [show -u-η-a = -(u+a+η) by ring,sinh_neg]
    exact neg_ne_zero.mpr h.y
  · change sinh (-u-η-(-a-η)) ≠ 0
    rw [show -u-η-(-a-η) = -(u-a) by ring,sinh_neg]
    exact neg_ne_zero.mpr h.x

theorem scalar_z (ha : Regular η u a) (hv : Regular η u v) (hva : Regular η v a)
    (i j : Bool) :
    f η (z η u i) a * g η (z η u i) (z η v j) +
      ∑ k, g η (z η u i) (z η a k) * g η (z η a k) (z η v j) =
      g η (z η u i) (z η v j) * f η (z η v j) a := by
  have h (x : ℂ) : x - z η a true = x+a+η := by simp [z]; ring
  exact scalar (ha.diff i false) (by rw [← h]; exact ha.diff i true) ha.tv
    (hva.diff j false) (by rw [← h]; exact hva.diff j true) (hv.diff i j)

variable {I : Type} [DecidableEq I] (U : ℂ → Row L) (p : I → ℂ)
  (hc : ∀ i j, Commute (B (U (p i))) (B (U (p j))))

def create (hc : ∀ i j, Commute (B (U (p i))) (B (U (p j)))) (s : Finset I) :=
  s.noncommProd (fun i => B (U (p i))) (fun i _ j _ _ => hc i j)

theorem create_ins {i : I} {s : Finset I} (hi : i ∉ s) :
    create U p hc (insert i s) = B (U (p i)) * create U p hc s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

def coeff (η : ℂ) (p : I → ℂ) (s : Finset I) (x : ℂ) := ∏ i ∈ s, f η x (p i)

theorem coeff_ins {i : I} {s : Finset I} (hi : i ∉ s) (x : ℂ) :
    coeff η p (insert i s) x = f η x (p i) * coeff η p s x := Finset.prod_insert hi

set_option maxHeartbeats 1600000 in
theorem off_shell (h : ∀ x y, RE η x y (U x) (U y))
    (hp : ∀ i j, i ≠ j → Regular η (p i) (p j))
    (s : Finset I) (u : ℂ) (hu : ∀ i ∈ s, Regular η u (p i)) (d : Bool) :
    M η u (U u) d * create U p hc s =
      coeff η p s (z η u d) • (create U p hc s * M η u (U u) d) +
      ∑ j ∈ s, ∑ k, (g η (z η u d) (z η (p j) k) * coeff η p (s.erase j) (z η (p j) k)) •
        (B (U u) * (create U p hc (s.erase j) * M η (p j) (U (p j)) k)) := by
  induction s using Finset.induction_on generalizing u d with
  | empty =>
    have hz : create U p hc ∅ = 1 := rfl
    simp [hz,coeff]
  | @insert i s hi ih =>
    have hu' (j) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    have hi' (j) (hj : j ∈ s) := hp i j (fun e => hi (e.symm ▸ hj))
    have hui := hu i (Finset.mem_insert_self _ _)
    have hB := raw_BB (h u (p i)) hui.plus hui.sum
    rw [create_ins U p hc hi,← mul_assoc,law (h u (p i)) (h (p i) u) hui,add_mul,
      coeff_ins p hi,Finset.sum_insert hi,Finset.erase_insert hi]
    simp only [Finset.sum_mul,smul_mul_assoc,mul_assoc,ih u hu',ih (p i) hi',
      mul_add,smul_add,mul_smul_comm,smul_smul,Finset.mul_sum,Finset.smul_sum,
      Finset.sum_add_distrib]
    rw [add_add_add_comm,add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := s),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    have hn : i ∉ s.erase j := fun e => hi (Finset.mem_of_mem_erase e)
    rw [Finset.erase_insert_of_ne hij,Finset.sum_comm (f := fun k m =>
      (g η (z η u d) (z η (p i) k) *
        (g η (z η (p i) k) (z η (p j) m) * coeff η p (s.erase j) (z η (p j) m))) •
        (B (U u) * (B (U (p i)) * (create U p hc (s.erase j) * M η (p j) (U (p j)) m)))),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_ins p hn,create_ins U p hc hn,
      ← mul_assoc (B (U (p i))) (B (U u)),hB.symm.eq,mul_assoc,mul_assoc,
      ← Finset.sum_smul,← add_smul]
    simp only [← mul_assoc,← Finset.sum_mul,← add_mul,scalar_z hui (hu' j hj) (hp j i hij.symm)]

#print axioms off_shell

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
