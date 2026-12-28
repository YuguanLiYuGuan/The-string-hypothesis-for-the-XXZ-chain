import AnnalsGibbs.OpEqGibbs
import AnnalsGibbs.ThermalEnergy

/-! The physical coordinate map and the product rule at the regular point.
All derivatives are taken in the variable t with u = sinh(η) t. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
variable {L : ℕ}
set_option maxHeartbeats 1400000

abbrev Aux (L : ℕ) := Matrix Bool Bool (Product.Physical L)

def coord (A : Row L) : Aux L := Matrix.of fun i j => spinMatrix (A i j)

theorem spin_one : spinMatrix (1 : Op L) = 1 :=
  Matrix.submatrix_one_equiv _

theorem spin_mul (A B : Op L) : spinMatrix (A*B) = spinMatrix A * spinMatrix B :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem spin_add (A B : Op L) : spinMatrix (A+B) = spinMatrix A + spinMatrix B := rfl
theorem spin_smul (c : ℂ) (A : Op L) : spinMatrix (c • A) = c • spinMatrix A := rfl

theorem coord_one : coord (1 : Row L) = 1 := by
  ext i j : 1
  by_cases h : i = j
  · simp [coord,Matrix.one_apply,h,spin_one]
  · simp [coord,Matrix.one_apply,h]; rfl

theorem coord_mul (A B : Row L) : coord (A*B) = coord A * coord B := by
  ext i j : 1
  simp only [coord,of_apply,Matrix.mul_apply,Fintype.sum_bool,spin_add,spin_mul]

def Jet (f : ℂ → Aux L) (v w : Aux L) : Prop :=
  f 0 = v ∧ ∀ a b, HasDerivAt (fun t => f t a b) (w a b) (0:ℂ)

theorem Jet.product {f g : ℂ → Aux L} {a b c d : Aux L}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t * g t) (a*c) (b*c+a*d) := by
  refine ⟨by simp only [hf.1,hg.1], fun x y => ?_⟩
  have key := ((hf.2 x true).mul (hg.2 true y)).add ((hf.2 x false).mul (hg.2 false y))
  simp only [hf.1,hg.1] at key
  simp only [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_bool]
  rw [add_add_add_comm]
  exact key

def diagAux (A : Product.Physical L) : Aux L := Matrix.diagonal fun _ => A

def flow (l : List (Fin L)) (η q t : ℂ) : Aux L :=
  ((sinh η)⁻¹ ^ (2*l.length)) •
    coord (Open.monodromy l η 0 q (sinh η * t))

def gate (i : Fin L) (η t : ℂ) : Aux L :=
  (sinh η)⁻¹ • coord (S i η (sinh η * t))

theorem flow_cons (i : Fin L) (l : List (Fin L)) (η q t : ℂ) :
    flow (i::l) η q t = gate i η t * flow l η q t * gate i η t := by
  have eq : Open.monodromy (i::l) η 0 q (sinh η * t) =
      S i η (sinh η*t) * Open.monodromy l η 0 q (sinh η*t) * S i η (sinh η*t) := by
    simp only [Open.factor,T_cons,Open.back_cons,Pi.zero_apply,sub_zero,add_zero,mul_assoc]
  simp only [flow,gate,eq,coord_mul,List.length_cons,smul_mul_assoc,mul_smul_comm,
    smul_smul,Nat.mul_add,Nat.mul_one,pow_add]
  congr 1
  ring

def sign (a : Bool) : ℂ := if a then -1 else 1

theorem flow_nil (η q t : ℂ) (a b : Bool) :
    flow ([] : List (Fin L)) η q t a b =
    if a=b then Open.b q (sign a * (sinh η*t)) • (1 : Product.Physical L) else 0 := by
  cases a <;> cases b <;>
    simp [flow,Open.factor,T_nil,Open.back,Open.K,coord,Block.ends,Block.full,sign,
      spin_smul,spin_one] <;> rfl

theorem flow_start (η q : ℂ) : Jet (flow ([] : List (Fin L)) η q) 1
    (Matrix.diagonal fun a => (q * (sign a * sinh η)) • (1 : Product.Physical L)) := by
  constructor
  · ext a b : 1
    simp [flow_nil,Open.b,Matrix.one_apply]
  intro a b
  simp only [flow_nil,Matrix.diagonal_apply]
  by_cases h : a=b
  · simp only [h,ite_true,Open.b]
    have ht := ((hasDerivAt_id' (0:ℂ)).const_mul (sinh η)).const_mul (sign b)
    simpa using (ht.ccosh.add (ht.csinh.const_mul q)).smul_const (1 : Product.Physical L)
  · simp only [h,ite_false]
    exact hasDerivAt_const _ _

theorem ofReal_action (x : ℝ) (A : Product.Physical L) : x • A = (x:ℂ) • A := by
  ext i j
  simp [Complex.real_smul]

#print axioms spin_one
#print axioms spin_mul
#print axioms spin_add
#print axioms spin_smul
#print axioms coord_one
#print axioms coord_mul
#print axioms Jet.product
#print axioms flow_cons
#print axioms flow_nil
#print axioms flow_start
#print axioms ofReal_action
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
