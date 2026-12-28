import AnnalsGibbs.OpenCancel

/-! Action of the double-row transfer matrix with two independent
diagonal boundary weights. The arguments here are uᵢ = vᵢ - η/2. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

variable {I : Type} [DecidableEq I] [Fintype I] {l : List (Fin L)} {η : ℂ}
  (hl : l.Nodup) (hall : ∀ i, i ∈ l) (θ : Fin L → ℂ) (p q : ℂ) (v : I → ℂ)

def tau (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :=
  b p (u+η) • A (monodromy l η θ q u) + b p (-u-η) • D (monodromy l η θ q u)

theorem tau_eq (l : List (Fin L)) (u : ℂ) (hr : r η u ≠ 0) :
    t η u • tau l η θ p q u =
    r η u • (b p u • M η u (monodromy l η θ q u) false -
      b p (-u-η) • M η u (monodromy l η θ q u) true) := by
  simp only [tau,M,ite_true,Bool.false_eq_true,ite_false,smul_sub,
    smul_comm (r η u) (b p (-u-η)),neg_smul,smul_neg,smul_inv_smul₀ hr,E]
  have k := congrArg (fun x : ℂ => x • A (monodromy l η θ q u)) (upper_b η p u)
  linear_combination (norm := module) k

def numerator (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ) (v : I → ℂ) (u : ℂ) :=
  r η u * ends p q u * bulk θ (u+η) * poly η v Finset.univ (u-η) +
  sinh (u+u) * ends p q (-u-η) * bulk θ u * poly η v Finset.univ (u+η)

def Bethe (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ) (v : I → ℂ) :=
  ∀ i, ends p q (v i) * bulk θ (v i+η) * poly η v (Finset.univ.erase i) (v i-η) =
    ends p q (-v i-η) * bulk θ (v i) * poly η v (Finset.univ.erase i) (v i+η)

include hl hall in
theorem act (hc : ∀ i j, Commute (B (monodromy l η θ q (v i))) (B (monodromy l η θ q (v j))))
    (hv : ∀ i j, i ≠ j → Regular η (v i) (v j)) (u : ℂ) (hu : ∀ i, Regular η u (v i))
    (d : Bool) :
    let U := monodromy l η θ q
    M η u (U u) d *ᵥ (create U v hc Finset.univ *ᵥ vac L) =
      (coeff η v Finset.univ (z η u d) * value η θ q u d) • (create U v hc Finset.univ *ᵥ vac L) +
      ∑ j, ∑ k, (g η (z η u d) (z η (v j) k) *
        coeff η v (Finset.univ.erase j) (z η (v j) k) * value η θ q (v j) k) •
        (B (U u) *ᵥ (create U v hc (Finset.univ.erase j) *ᵥ vac L)) := by
  dsimp only
  rw [mulVec_mulVec,off_shell _ v hc (reflection hl η θ q) hv _ u (fun i _ => hu i)]
  simp only [add_mulVec,smul_mulVec,sum_mulVec,← mulVec_mulVec,on_vac hl hall,mulVec_smul,
    smul_smul]

theorem main_term (u : ℂ) (hr : r η u ≠ 0) (hu : ∀ i, Regular η u (v i)) :
    poly η v Finset.univ u * (r η u *
      (b p u * (coeff η v Finset.univ (z η u false) * value η θ q u false) -
       b p (-u-η) * (coeff η v Finset.univ (z η u true) * value η θ q u true))) =
      numerator η θ p q v u := by
  have h0 : poly η v Finset.univ u ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hu j).x (hu j).y
  simp only [z,ite_true,Bool.false_eq_true,ite_false,value,coeff_ref]
  rw [coeff_eq]
  simp only [div_eq_mul_inv,numerator,ends]
  linear_combination
    (r η u * b p u * b q u * bulk θ (u+η) * poly η v Finset.univ (u-η) +
      sinh (u+u) * b p (-u-η) * b q (-u-η) * bulk θ u * poly η v Finset.univ (u+η)) *
      mul_inv_cancel₀ h0 +
    sinh (u+u) * b p (-u-η) * b q (-u-η) * bulk θ u * poly η v Finset.univ (u+η) *
      poly η v Finset.univ u * (poly η v Finset.univ u)⁻¹ * mul_inv_cancel₀ hr

set_option maxHeartbeats 1200000 in
include hl hall in
theorem full (hv : ∀ i j, i ≠ j → Regular η (v i) (v j)) (hb : Bethe η θ p q v)
    (u : ℂ) (hr : r η u ≠ 0) (hu : ∀ i, Regular η u (v i)) :
    let ψ := (Finset.univ.toList.map fun i => B (monodromy l η θ q (v i))).prod *ᵥ vac L
    (poly η v Finset.univ u * t η u) • (tau l η θ p q u *ᵥ ψ) =
      numerator η θ p q v u • ψ := by
  let U := monodromy l η θ q
  have hc (i j : I) : Commute (B (U (v i))) (B (U (v j))) := by
    by_cases e : i = j
    · rw [e]
    exact raw_BB (reflection hl η θ q _ _) (hv i j e).plus (hv i j e).sum
  have he : create U v hc Finset.univ = (Finset.univ.toList.map fun i => B (U (v i))).prod := by
    have k := Finset.noncommProd_toFinset Finset.univ.toList (fun i => B (U (v i)))
      (fun i _ j _ _ => hc i j) (Finset.nodup_toList _)
    simpa only [create,Finset.toList_toFinset] using! k
  dsimp only
  change _ • (_ *ᵥ ((Finset.univ.toList.map fun i => B (U (v i))).prod *ᵥ vac L)) = _
  unfold U at he
  rw [← he, mul_smul,← smul_mulVec,tau_eq θ p q l u hr,smul_mulVec,sub_mulVec,
    smul_mulVec,smul_mulVec,act hl hall θ q v hc hv u hu,act hl hall θ q v hc hv u hu,
    smul_add,smul_add,Finset.smul_sum,Finset.smul_sum,add_sub_add_comm,
    ← Finset.sum_sub_distrib,Finset.sum_eq_zero,add_zero,smul_smul (b p u),
    smul_smul (b p (-u-η)),← sub_smul,smul_smul,smul_smul,mul_assoc,main_term θ p q v u hr hu]
  intro j _
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  simp only [smul_smul,← sub_smul,← Finset.sum_smul,← mul_assoc,← sub_mul,
    show z η u false = u from rfl,show z η u true = -u-η from rfl,weighted_pair p (hu j)]
  simp only [mul_assoc,← Finset.mul_sum]
  have k := cancel v θ p q _ _ (hu j).rv (hb j)
  simp only [mul_assoc] at k
  simp only [k,mul_zero,zero_smul]

#print axioms act
#print axioms full

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
