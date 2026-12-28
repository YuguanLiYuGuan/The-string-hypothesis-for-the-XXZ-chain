import AnnalsGibbs.OpenContinuous
import AnnalsGibbs.FactorProduct

/-! In the open Bethe equations the second boundary factor is evaluated
at -(vᵢ+η/2). The argument of the same boundary factor in the transfer
eigenvalue formula is -u-η. The polynomial is monic in sinh²(w/2). -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L M : ℕ}

def equation (M : ℕ) (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ) : Equation (Fin (M+1)) :=
  ⟨η,0,fun u => r η u * ends p q u * bulk θ (u+η),
    fun u => sinh (u+u) * ends p q (-u-η) * bulk θ u,
    fun w j => (sinh (w/2)^2)^j.val⟩

/-- Multiply the transfer matrix by the same factor used to clear the
two scalar denominators in the open TQ equation. -/
def cleared (M : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :=
  t η u • transfer M l η θ p q u

theorem reflected_sides {Z : Type} {P : Chain Z L} (hs : P.reflected = true)
    (p q : Z → ℂ) (s : Sector L M) (z : Params Z s) :
    (∀ i, P.side s z i (fun y => ends (p y.1) (q y.1) y.2) 1 =
      P.side s z i (fun y => ends (p y.1) (q y.1) (-y.2)) (-1)) ↔
    Bethe (P.η z.1) (P.θ z.1) (p z.1) (q z.1) (P.argument s z) := by
  have e (j) : P.argument s z j = P.v s j z - P.η z.1/2 := rfl
  simp only [Bethe,Chain.side,hs,ite_true,one_mul,neg_one_mul,neg_div,
    ← sub_eq_add_neg,sub_neg_eq_add,bulk,pair_eq,e,sub_add_cancel,
    show ∀ a b : ℂ, a-b/2+b = a+b/2 by intros; ring,
    show ∀ a b : ℂ, -(a-b/2)-b = -(a+b/2) by intros; ring,
    show ∀ a b : ℂ, a-b/2-b+b/2 = a-b by intros; ring,
    show ∀ a b : ℂ, a+b/2+b/2 = a+b by intros; ring]

/-- Homogenize with Y, evaluate at (1,0) to fix the leading coefficient,
and set Y=1 to recover the polynomial, including the case M=0. -/
theorem reflected_product {I : Type} [Fintype I] (hM : Fintype.card I = M) (v : I → ℂ) :
    ∃ c : Fin (M+1) → ℂ, c (Fin.last M) = 1 ∧ ∀ x : ℂ,
      (∑ j : Fin (M+1), x^j.val * c j) = ∏ i, (x - sinh (v i)^2) := by
  obtain ⟨c,hc⟩ := homogeneous_product hM (fun _ => 1) (fun i => -(sinh (v i)^2))
  refine ⟨c,?_,?_⟩
  · have h := hc 1 0
    rw [Fin.sum_univ_castSucc] at h
    have hn (j : Fin M) : M-j.castSucc.val ≠ 0 := (Nat.sub_pos_of_lt j.isLt).ne'
    simpa only [one_pow,zero_pow (hn _),one_mul,zero_mul,Finset.sum_const_zero,
      Fin.val_last,tsub_self,pow_zero,zero_add,add_zero,Finset.prod_const_one] using h
  intro x
  simpa only [one_pow,mul_one,one_mul,sub_eq_add_neg] using hc x 1

theorem equation_product {I : Type} [Fintype I] (hM : Fintype.card I = M)
    (v : I → ℂ) (η : ℂ) (θ : Fin L → ℂ) (p q : ℂ) :
    ∃ c : Fin (M+1) → ℂ, c (Fin.last M) = 1 ∧ ∀ u : ℂ,
      (equation M η θ p q).eval c (2*u+η) = poly η v Finset.univ u := by
  classical
  obtain ⟨c,hc,h⟩ := reflected_product hM (fun i => v i + η/2)
  refine ⟨c,hc,fun u => ?_⟩
  rw [pair_eq]
  change (∑ j : Fin (M+1), (sinh ((2*u+η)/2)^2)^j.val * c j) = _
  rw [show (2*u+η)/2 = u+η/2 by ring]
  exact h _

#print axioms reflected_sides
#print axioms reflected_product
#print axioms equation_product
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
