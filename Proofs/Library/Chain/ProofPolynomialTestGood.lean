import ProofPolynomialTest

/-! Every possible drop of degree is tested in the same coordinates.
The inverse power in changes is represented by exp (−η) to a natural power. -/
noncomputable section
namespace XXZ.Annals55.Coordinate
open Complex Separate RegularLimit
set_option autoImplicit false
variable {X σ : Type} {Z : X → σ → ℂ} {η a b : X → ℂ}

private theorem changes_cut (he : Mode Z η) (ha : Poly Z a) (hb : Poly Z b) (k : ℕ) :
    Cut Z (fun x => changes (a x) (b x) (exp (η x)) k) := by
  have hc := (ha.add hb).not_equal ((ha.mul (he.1.natPow (2*k))).add
    (hb.mul (he.2.natPow (2*k))))
  simpa only [changes,div_eq_mul_inv,exp_neg,inv_pow] using hc

private theorem degree_cut (M : ℕ) (he : Mode Z η) (ha : Poly Z a) (hb : Poly Z b) :
    Cut Z (fun x => ∀ k : ℕ, 1 ≤ k → k ≤ M → changes (a x) (b x) (exp (η x)) k) := by
  have hc : Cut Z (fun x => ∀ k : Fin (M+1), 1 ≤ k.val →
      changes (a x) (b x) (exp (η x)) k.val) := by
    apply Cut.all
    intro k
    exact Cut.only_if _ fun _ => changes_cut he ha hb k.val
  refine hc.iff ?_
  intro x
  exact ⟨fun h k hk hm => h ⟨k,Nat.lt_succ_of_le hm⟩ hk,
    fun h k hk => h k.val hk (Nat.le_of_lt_succ k.isLt)⟩

private theorem boundary_cut_poly (ha : Poly Z a) (hb : Poly Z b) :
    Poly Z (fun x => boundaryCoeff (a x) (b x)) := by
  have hc := Poly.const Z 1
  simpa only [boundaryCoeff,div_eq_mul_inv] using
    ((hc.add ha).mul (hc.add hb)).mul (Poly.const Z (4:ℂ)⁻¹)

theorem periodic_good_cut (L M : ℕ) {z : X → ℂ} (he : Mode Z η) (hz : Poly Z z) :
    Cut Z (fun x => PerGood L M (η x) (z x)) :=
  degree_cut M he (he.1.natPow (L-M)) (hz.mul (he.1.natPow M))

theorem open_good_cut (L M : ℕ) {p q : X → ℂ} (he : Mode Z η) (hp : Poly Z p) (hq : Poly Z q) :
    Cut Z (fun x => OpGood L M (η x) (p x) (q x)) :=
  degree_cut M he ((boundary_cut_poly hp hq).mul (he.1.natPow (2*(L-M))))
    ((boundary_cut_poly hp.neg hq.neg).mul (he.1.natPow (2*M)))

#print axioms periodic_good_cut
#print axioms open_good_cut
end XXZ.Annals55.Coordinate
end
