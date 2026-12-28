import AnnalsGibbs.ActionProduct
import AnnalsGibbs.ActionVacuum

/-! The two replacements at j have the same spin vector. Their sum
is zero by the periodic Bethe equation at j. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

variable {I : Type} [DecidableEq I] [Fintype I] {η : ℂ}
  {B M : ℂ → Op L} (hc : ∀ x y, Commute (B x) (B y)) (v : I → ℂ)

theorem act (a : ℂ → ℂ) (h : ∀ u, M u *ᵥ vac L = a u • vac L)
    (law : ∀ x y, sinh (x-y) ≠ 0 → M x * B y =
      F η (x-y) • (B y * M x) + G η (x-y) • (B x * M y))
    (hv : ∀ i j, i ≠ j → sinh (v i - v j) ≠ 0)
    (u : ℂ) (hu : ∀ i, sinh (u-v i) ≠ 0) :
    M u *ᵥ (create hc v Finset.univ *ᵥ vac L) =
      (coeff η v Finset.univ u * a u) • (create hc v Finset.univ *ᵥ vac L) +
      ∑ j, (G η (u-v j) * coeff η v (Finset.univ.erase j) (v j) * a (v j)) •
        (B u *ᵥ (create hc v (Finset.univ.erase j) *ᵥ vac L)) := by
  rw [mulVec_mulVec,off_shell hc v law hv _ u (fun i _ => hu i)]
  simp only [add_mulVec,smul_mulVec,sum_mulVec,← mulVec_mulVec,h,mulVec_smul,smul_smul]

theorem cancel {a d z : ℂ} (j : I) (u : ℂ)
    (h : a * (∏ i ∈ Finset.univ.erase j, sinh (v j - v i - η)) =
      z * d * (∏ i ∈ Finset.univ.erase j, sinh (v j - v i + η))) :
    G η (u-v j) * coeff η v (Finset.univ.erase j) (v j) * a +
      z * (G (-η) (u-v j) * coeff (-η) v (Finset.univ.erase j) (v j) * d) = 0 := by
  simp only [G,coeff,F,sub_neg_eq_add,sinh_neg,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv]
  linear_combination sinh η * (sinh (u - v j))⁻¹ *
    (∏ i ∈ Finset.univ.erase j, sinh (v j - v i))⁻¹ * h

omit [DecidableEq I] in
theorem clear_coeff {a d z : ℂ} (u : ℂ) (hu : ∀ i, sinh (u-v i) ≠ 0) :
    (∏ i, sinh (u-v i)) * (coeff η v Finset.univ u * a +
      z * (coeff (-η) v Finset.univ u * d)) =
    a * (∏ i, sinh (u-v i-η)) + z * d * (∏ i, sinh (u-v i+η)) := by
  have hn : (∏ i, sinh (u-v i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  simp only [coeff,F,sub_neg_eq_add,Finset.prod_div_distrib]
  field_simp

variable {l : List (Fin L)}

set_option maxHeartbeats 1000000 in
theorem full (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (θ : Fin L → ℂ) (z : ℂ)
    (hv : ∀ i j, i ≠ j → sinh (v i - v j) ≠ 0)
    (hb : ∀ i, (∏ j, sinh (v i + η - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j - η)) =
      z * (∏ j, sinh (v i - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j + η)))
    (u : ℂ) (hu : ∀ i, sinh (u - v i) ≠ 0) :
    let w := create (BB hl he θ) v Finset.univ *ᵥ vac L
    (∏ i, sinh (u - v i)) • (((U l η θ u).A + z • (U l η θ u).D) *ᵥ w) =
      ((∏ j, sinh (u + η - θ j)) * (∏ i, sinh (u - v i - η)) +
       z * (∏ j, sinh (u - θ j)) * (∏ i, sinh (u - v i + η))) • w := by
  let a := fun x => ∏ j, sinh (x + η - θ j)
  let d := fun x => ∏ j, sinh (x - θ j)
  have ha := act (M := fun x => (U l η θ x).A) (η := η) (BB hl he θ) v a
    (fun x => (vacuum hl hall η θ x).1) (fun _ _ => AB hl he θ) hv u hu
  have hd := act (M := fun x => (U l η θ x).D) (η := -η) (BB hl he θ) v d
    (fun x => (vacuum hl hall η θ x).2) (fun _ _ => DB hl he θ) hv u hu
  dsimp only
  rw [add_mulVec,smul_mulVec,ha,hd,smul_add z,Finset.smul_sum,add_add_add_comm,
    ← Finset.sum_add_distrib,Finset.sum_eq_zero,add_zero,smul_smul z,← add_smul,smul_smul,
    clear_coeff v u hu]
  · intro i _
    rw [smul_smul,← add_smul,cancel v i u (hb i),zero_smul]

theorem create_list :
    create hc v Finset.univ = (Finset.univ.toList.map fun i => B (v i)).prod := by
  have h := Finset.noncommProd_toFinset Finset.univ.toList (fun i => B (v i))
    (fun _ _ _ _ _ => hc _ _) (Finset.nodup_toList _)
  simpa only [create,Finset.toList_toFinset] using! h

set_option maxHeartbeats 1000000 in
theorem periodic {M : ℕ} (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (θ : Fin L → ℂ) (z : ℂ) (s : Sector L M) (v : s.val → ℂ)
    (hv : ∀ i j, i ≠ j → sinh (v i - v j) ≠ 0)
    (hb : ∀ i, (∏ j, sinh (v i + η - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j - η)) =
      z * (∏ j, sinh (v i - θ j)) * (∏ j ∈ Finset.univ.erase i, sinh (v i - v j + η)))
    (u : ℂ) (hu : ∀ i, sinh (u - v i) ≠ 0) :
    let w := vector s (fun i => (U l η θ (v i)).B)
    (∏ i, sinh (u - v i)) • (transfer M l η θ z u *ᵥ w) =
      ((∏ j, sinh (u + η - θ j)) * (∏ i, sinh (u - v i - η)) +
       z * (∏ j, sinh (u - θ j)) * (∏ i, sinh (u - v i + η))) • w := by
  have hh := full v hl hall he θ z hv hb u hu
  rw [create_list] at hh
  let y := (Finset.univ.toList.map fun i => (U l η θ (v i)).B).prod *ᵥ vac L
  funext t
  rw [Pi.smul_apply]
  change _ • (transfer M l η θ z u *ᵥ fun r => y r.val) t = _
  rw [restrict]
  exact congrFun hh t.val

#print axioms act
#print axioms cancel
#print axioms clear_coeff
#print axioms full
#print axioms create_list
#print axioms periodic
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
