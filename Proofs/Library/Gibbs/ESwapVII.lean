import AnnalsGibbs.EJetVII
import AnnalsGibbs.ESpinVII

/-! Interchange of the auxiliary spin and a site. The derivative
of the normalized local matrix is diagonal in the auxiliary index. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def flipSite (i : Fin L) : Aux L := Matrix.of fun a b => E L i.val b a
def first (i : Fin L) (z : ℂ) : Aux L := Matrix.diagonal fun a =>
  z • E L i.val a a + E L i.val (!a) (!a)
def edge (i : Fin L) (z : ℂ) : Aux L :=
  Matrix.of fun a b => if a=b then z • E L i.val a a else E L i.val b a

theorem gate_jet (i : Fin L) {η : ℂ} (hc : sinh η ≠ 0) :
    Jet (gate i η) (flipSite i) (first i (cosh η)) := by
  constructor
  · ext a b : 1
    by_cases h : a = b <;>
      simp [gate,coord,flipSite,spin_S,h,smul_smul,hc]
  intro a b
  change HasDerivAt (fun t => (sinh η)⁻¹ • spinMatrix (S i η (sinh η*t) a b)) _ _
  simp only [spin_S,first,diagonal_apply]
  by_cases h : a=b
  · subst b
    simp only [ite_true]
    have ht := (hasDerivAt_id' (0:ℂ)).const_mul (sinh η)
    have e := ((((ht.add_const η).csinh.smul_const (E L i.val a a)).add
      (ht.csinh.smul_const (E L i.val (!a) (!a)))).const_smul (sinh η)⁻¹)
    convert! e using 1
    simp [smul_add,smul_smul,← mul_assoc,mul_right_comm (sinh η)⁻¹ _ (sinh η),hc]
  · simp only [h,ite_false]
    exact hasDerivAt_const _ _

theorem flip_flip (i : Fin L) : flipSite i * flipSite i = 1 := by
  ext a b : 1
  by_cases h : a=b
  · subst b
    simp [Matrix.mul_apply,flipSite,E_mul,add_comm (E L i.val true true),E_diag i]
  · simp [Matrix.mul_apply,flipSite,h,E_zero i _ _ _ _ h]

theorem flip_first (i : Fin L) (z : ℂ) :
    flipSite i * first i z = edge i z := by
  ext a b : 1
  cases a <;> cases b <;> simp [flipSite,first,edge,Matrix.mul_add,
    E_mul,E_zero i _ false true _ (by decide),E_zero i _ true false _ (by decide)]

theorem first_flip (i : Fin L) (z : ℂ) :
    first i z * flipSite i = edge i z := by
  ext a b : 1
  cases a <;> cases b <;> simp [flipSite,first,edge,Matrix.add_mul,
    E_mul,E_zero i _ false true _ (by decide),E_zero i _ true false _ (by decide)]

def atSite (i : Fin L) (M : Aux L) : PS L :=
  ∑ a, ∑ b, M a b * E L i.val a b

theorem move (i : Fin L) {M : Aux L} (h : ∀ a b, Away (M a b) i.val) :
    flipSite i * M * flipSite i = diagAux (atSite i M) := by
  ext x y : 1
  simp only [Matrix.mul_apply,flipSite,of_apply,Finset.sum_mul,diagAux,diagonal_apply]
  rw [Finset.sum_comm]
  by_cases e : x=y
  · subst y
    simp only [ite_true,atSite]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← (h a b a x).eq,mul_assoc,E_mul]
  · simp only [e,ite_false]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [← (h a b a x).eq,mul_assoc,E_zero i _ _ _ _ e,mul_zero]

theorem flow_step (i : Fin L) {l : List (Fin L)} {η q : ℂ} (hc : sinh η ≠ 0)
    {M : Aux L} (h : Jet (flow l η q) 1 M) (ha : ∀ a b, Away (M a b) i.val) :
    Jet (flow (i::l) η q) 1
      ((2:ℂ) • edge i (cosh η) + diagAux (atSite i M)) := by
  have e := ((gate_jet i hc).product h).product (gate_jet i hc)
  simp only [mul_one,flip_flip,add_mul,first_flip,flip_first,move i ha] at e
  rw [show flow (i::l) η q = _ from funext (flow_cons i l η q)]
  rw [two_smul,add_right_comm]
  exact e

#print axioms gate_jet
#print axioms flip_flip
#print axioms flip_first
#print axioms first_flip
#print axioms move
#print axioms flow_step
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
