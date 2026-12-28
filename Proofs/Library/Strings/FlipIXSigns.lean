import AnnalsGibbs.ThermalEnergy
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! The even sites in the paper are indexed by odd natural numbers in Bond.E.
The diagonal change of basis is the tensor product of σᶻ there and I elsewhere. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

def colour (i : ℕ) (a : Bool) : ℂ := if a then (-1:ℂ)^i else 1

theorem colour_sq (i : ℕ) (a : Bool) : colour i a * colour i a = 1 := by
  cases a
  · simp [colour]
  · simp only [colour, ite_true, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem colour_star (i : ℕ) (a : Bool) : star (colour i a) = colour i a := by
  cases a <;> simp [colour]

def sign (x : Bits n) : ℂ := ∏ i, colour i.val (x i)

theorem sign_sq (x : Bits n) : sign x * sign x = 1 := by
  simp only [sign, ← prod_mul_distrib, colour_sq, prod_const_one]

theorem sign_star (x : Bits n) : star (sign x) = sign x := by
  simp only [sign, star_prod, colour_star]

def V (n : ℕ) : Physical n := diagonal sign

theorem V_self (n : ℕ) : star (V n) = V n := by
  change (diagonal sign : Physical n)ᴴ = _
  ext x y
  by_cases h : x = y
  · subst y
    simp [V, sign_star]
  simp [V, h, Ne.symm h]

theorem V_sq (n : ℕ) : V n * V n = 1 := by
  rw [V,diagonal_mul_diagonal]
  ext x y
  simp [diagonal_apply,sign_sq,Matrix.one_apply]

theorem V_unitary (n : ℕ) : V n ∈ unitary (Physical n) :=
  ⟨by rw [V_self,V_sq], by rw [V_self,V_sq]⟩

def alternating (n : ℕ) : Physical n ≃ₐ[ℝ] Physical n :=
  (Unitary.conjStarAlgAut ℝ (Physical n) ⟨V n,V_unitary n⟩).toAlgEquiv

theorem alternating_apply (X : Physical n) : alternating n X = V n * X * V n := by
  change V n * X * star (V n) = _
  rw [V_self]

theorem alternating_entry (X : Physical n) (x y : Bits n) :
    alternating n X x y = sign x * X x y * sign y := by
  rw [alternating_apply,V,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem alternating_complex (c : ℂ) (X : Physical n) :
    alternating n (c • X) = c • alternating n X := by
  rw [alternating_apply,alternating_apply,mul_smul_comm,smul_mul_assoc]

theorem alternating_trace (X : Physical n) : (alternating n X).trace = X.trace := by
  rw [alternating_apply,Matrix.trace_mul_comm,← mul_assoc,V_sq,Matrix.one_mul]

theorem alternating_twice (X : Physical n) : alternating n (alternating n X) = X := by
  rw [alternating_apply,alternating_apply,← mul_assoc,← mul_assoc,V_sq,Matrix.one_mul,
    mul_assoc,V_sq,Matrix.mul_one]

theorem alternating_tensor (n : ℕ) :
    V n = tensor (fun i : Fin n => diagonal (colour i.val)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [V,sign,tensor]
  rw [V,Matrix.diagonal_apply_ne _ h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  symm
  simp only [tensor,of_apply]
  apply prod_eq_zero (mem_univ i)
  exact Matrix.diagonal_apply_ne _ hi

theorem colour_unit (i : ℕ) (a b x y : Bool) :
    colour i x * Matrix.single a b (1:ℂ) x y * colour i y =
      (colour i a * colour i b) * Matrix.single a b (1:ℂ) x y := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = b
    · subst y; simp
    simp [Ne.symm hy]
  simp [Ne.symm hx]

theorem colour_identity (i : ℕ) (x y : Bool) :
    colour i x * (1:Two) x y * colour i y = (1:Two) x y := by
  by_cases h : x = y
  · subst y; simp [colour_sq]
  simp [h]

theorem alternating_E (hi : i < n) (a b : Bool) :
    alternating n (E n i a b) = (colour i a * colour i b) • E n i a b := by
  ext x y
  simp only [alternating_entry,Matrix.smul_apply,smul_eq_mul,sign,E,tensor,of_apply,
    ← prod_mul_distrib]
  let f : Fin n → ℂ := fun k => if k.val = i then colour i a * colour i b else 1
  have hf : ∏ k, f k = colour i a * colour i b := by
    rw [prod_eq_single (⟨i,hi⟩:Fin n)]
    · simp [f]
    · intro j _ hj
      simp [f,show j.val ≠ i from fun e => hj (Fin.ext e)]
    · simp
  rw [← hf,← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases h : k.val = i
  · simp only [f,h,ite_true,colour_unit]
  simp only [f,h,ite_false,one_mul,colour_identity]

theorem alternating_Sz (hi : i < n) : alternating n (Sz n i) = Sz n i := by
  rw [Sz,map_smul,map_sub,alternating_E hi,alternating_E hi,
    colour_sq,colour_sq,one_smul,one_smul]

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.colour_sq
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.colour_star
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.sign_sq
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.sign_star
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.V_self
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.V_sq
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.V_unitary
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_entry
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_complex
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_trace
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_twice
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_tensor
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.colour_unit
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.colour_identity
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_E
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_Sz
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
