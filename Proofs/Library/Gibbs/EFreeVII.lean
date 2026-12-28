import AnnalsGibbs.ESwapVII

/-! The two diagonal entries of the last conjugation at cosh η = 0.
The inner chain has no action at the new site. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def fresh (i : Fin L) (X : Aux L) := ∀ a b, Away (X a b) i.val

theorem fresh.mul {i : Fin L} {A B : Aux L} (h : fresh i A) (k : fresh i B) :
    fresh i (A*B) := by
  intro a b x y
  rw [Matrix.mul_apply,Fintype.sum_bool]
  exact ((h a true x y).mul_left (k true b x y)).add_left
    ((h a false x y).mul_left (k false b x y))

theorem flow_fresh (l : List (Fin L)) (i : Fin L) (hi : i ∉ l) (η q t : ℂ) :
    fresh i (flow l η q t) := by
  induction l with
  | nil =>
    intro a b x y
    rw [flow_nil]
    split
    · exact (Commute.one_left _).smul_left _
    · exact Commute.zero_left _
  | cons j l ih =>
    have hji : j.val ≠ i.val := fun v => hi (by simp [Fin.ext v])
    have g : fresh i (gate j η t) := by
      intro a b x y
      change Commute ((sinh η)⁻¹ • spinMatrix (S j η (sinh η*t) a b)) _
      rw [spin_S]
      apply Commute.smul_left
      split
      · exact ((E_commute hji _ _ _ _).smul_left _).add_left
          ((E_commute hji _ _ _ _).smul_left _)
      · exact (E_commute hji _ _ _ _).smul_left _
    rw [flow_cons]
    exact (g.mul (ih fun m => hi (List.mem_cons_of_mem j m))).mul g

def zSite (i : Fin L) : PS L := E L i.val false false - E L i.val true true

def smallGate (i : Fin L) (C s : ℂ) : Aux L := Matrix.of fun a b =>
  if a=b then C • E L i.val a a + s • E L i.val (!a) (!a) else E L i.val b a


def middle (i : Fin L) (C : ℂ) (X : Aux L) : PS L :=
  X false false * E L i.val false false + X true true * E L i.val true true +
    C • (X false true * E L i.val false true + X true false * E L i.val true false)

theorem small_diag (i : Fin L) (C s : ℂ) (X : Aux L) (h : fresh i X)
    (hs : C^2 = 1 - s^2) (a : Bool) :
    (smallGate i C s * X * smallGate i C s) a a =
      middle i C X + (s^2 * (-sign a)) • (X a a * zSite i) := by
  have ex (x y c d : Bool) : E L i.val c d * X x y = X x y * E L i.val c d :=
    (h x y c d).eq.symm
  cases a <;>
    simp only [Matrix.mul_apply,Fintype.sum_bool,smallGate,of_apply,ite_true,Bool.not_false,
      Bool.not_true,Bool.true_eq_false,Bool.false_eq_true,ite_false,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,ex,mul_assoc,E_mul,E_zero i _ false true _ (by decide),
      E_zero i _ true false _ (by decide),mul_zero,smul_zero,zero_add,add_zero,
      smul_smul,← sq C,hs,middle,zSite,sign,mul_sub] <;> module

def regular (i : Fin L) (C s r : ℂ) (X : Aux L) : PS L :=
  middle i C X + s • (((-s-2*r*C)/2) • (X false false * zSite i) -
                      ((-s+2*r*C)/2) • (X true true * zSite i))

theorem contract (i : Fin L) (C s r : ℂ) (X : Aux L) (h : fresh i X)
    (hs : C^2 = 1 - s^2) :
    (-s-2*r*C) • (smallGate i C s * X * smallGate i C s) false false +
    (-s+2*r*C) • (smallGate i C s * X * smallGate i C s) true true =
      (-2*s) • regular i C s r X := by
  rw [small_diag i C s X h hs,small_diag i C s X h hs]
  simp only [sign,Bool.false_eq_true,ite_false,ite_true,regular]
  module

#print axioms fresh.mul
#print axioms flow_fresh
#print axioms small_diag
#print axioms contract
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
