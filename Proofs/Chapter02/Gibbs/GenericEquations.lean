import AnnalsGibbs.GenericFactors

/-! Restore the missing site factor and combine the two scattering
factors in the reflected case. Each equality is an identity, with
no regularity or division hypotheses. -/
noncomputable section
open Complex
namespace XXZ.AnnalsGibbs.Q.Generic.Chain

variable {X : Type} {L M : ℕ}

theorem pair (u v : ℂ) : sinh (u - v) * sinh (u + v) = sinh u ^ 2 - sinh v ^ 2 := by
  rw [sinh_sub,sinh_add,mul_comm (_ - _) (_ + _),← sq_sub_sq,mul_pow,mul_pow,
    show cosh u ^ 2 = sinh u ^ 2 + 1 by linear_combination cosh_sq_sub_sinh_sq u,
    show cosh v ^ 2 = sinh v ^ 2 + 1 by linear_combination cosh_sq_sub_sinh_sq v]
  ring

variable (P : Chain X L) (s : Sector L M) (p : Params X s) (i : s.val)

def side (b : X × ℂ → ℂ) (r : ℂ) :=
  let w := P.v s i p + r * P.η p.1 / 2
  let u := P.v s i p - r * P.η p.1
  b (p.1,P.v s i p - r * P.η p.1 / 2) *
    (∏ j, (sinh (w - P.θ p.1 j) * (if P.reflected then sinh (w + P.θ p.1 j) else 1))) *
    ∏ j ∈ Finset.univ.erase i,
      if P.reflected then sinh u ^ 2 - sinh (P.v s j p) ^ 2 else sinh (u - P.v s j p)

private theorem regroup (a b c d e f : ℂ) :
    a * (b * c * (d * e)) * f = a * (f * b * d) * (c * e) := by ring

private theorem regroup_single (a b c f : ℂ) :
    a * (b * c) * f = a * (f * b) * c := by ring

theorem restore (b : X × ℂ → ℂ) (r : ℂ) :
    P.coeff s b r i p * sinh (p.2 i + r * P.η p.1 / 2) = P.side s p i b r := by
  let w := P.v s i p + r * P.η p.1 / 2
  have hs : (∏ j, sinh (w - P.θ p.1 j)) = sinh (p.2 i + r * P.η p.1 / 2) *
      ∏ j ∈ Finset.univ.erase i.val, sinh (w - P.θ p.1 j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => sinh (w - P.θ p.1 j))
      (Finset.mem_univ i.val), show w - P.θ p.1 i.val = p.2 i + r * P.η p.1 / 2 by
        unfold w v; ring]
  dsimp only [w] at hs
  by_cases hr : P.reflected = true
  · simp only [side,coeff,products,hr,ite_true,← pair,Finset.prod_mul_distrib]
    rw [hs]
    exact regroup _ _ _ _ _ _
  · simp only [side,coeff,products,hr,Bool.false_eq_true,ite_false,mul_one]
    rw [hs]
    exact regroup_single _ _ _ _

theorem cancellation (a d : X × ℂ → ℂ) :
    (P.equations a d s).res p i = 0 ↔ P.side s p i a 1 = P.side s p i d (-1) := by
  rw [← restore,← restore]
  rw [System.res,sub_eq_zero]
  simp only [equations,one_mul,neg_one_mul,neg_div,sub_eq_add_neg]

theorem bethe_equations (a d : X × ℂ → ℂ) :
    (P.equations a d s).res p = 0 ↔ ∀ i, P.side s p i a 1 = P.side s p i d (-1) := by
  rw [funext_iff]
  exact forall_congr' fun i => cancellation P s p i a d

#print axioms pair
#print axioms restore
#print axioms cancellation
#print axioms bethe_equations
end XXZ.AnnalsGibbs.Q.Generic.Chain
