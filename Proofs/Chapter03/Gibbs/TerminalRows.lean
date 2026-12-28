import AnnalsGibbs.Endpoints
import AnnalsGibbs.NormScalarPass

/-! Proposition 3.2. The two endpoint rows of the projection and of the
local L-matrix. The two values of e select the first and last columns
of the table used in Endpoints.J₀. We use Spin.L_apply and Spin.coeff_of_le
from PhaseFourSiteStripCross and PhaseFourSiteStripProjection.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset Complex
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 850000

variable {M : ℕ}

def edge (s : ℕ) (e : Bool) : Fin (s+1) := if e then Fin.last s else 0

def adjacent (M : ℕ) (e : Bool) : Fin (M+2+1) :=
  if e then (Fin.last (M+1)).castSucc else (0 : Fin (M+2)).succ

def source (e : Bool) (i : Fin (M+1)) : Fin (M+2) × Fin (M+2) :=
  (if e then i.succ else i.castSucc, edge (M+1) e)

def read (e : Bool) (G : Before (M+1)) (i : Fin (M+1)) := G (source e i)

theorem read_eq (G : Before (M+1)) :
    (read false G,read true G) = Endpoints.J₀ (fun i j => G (i,j)) := rfl

theorem projection_edge (η : ℂ) (G : Before (M+1)) (e : Bool) (i : Fin (M+1)) :
    projection (M+1) η G (i,edge (M+2) e) = p η (M+2) * read e G i := by
  cases e
  · simp only [projection,LinearMap.coe_mk,AddHom.coe_mk,edge,Bool.false_eq_true,
      ite_false,Fin.val_zero,Nat.sub_zero,p_zero,zero_mul,add_zero]
    rw [coeff_of_le _ (by omega) (by omega)]
    rfl
  simp only [projection,LinearMap.coe_mk,AddHom.coe_mk,edge,ite_true,Fin.val_last,
    Nat.sub_self,p_zero,zero_mul,zero_add]
  rw [coeff_of_le _ (by omega) (by omega)]
  rfl

/-- The diagonal entry at the selected endpoint, before the root of
unity specialization. -/
def factor (M : ℕ) (η v : ℂ) (e b : Bool) : ℂ :=
  if e=b then S η v (M+2) else sinh v

theorem edge_row (M : ℕ) (η v : ℂ) (e c b : Bool) (f : Fin (M+2+1) → ℂ) :
    (∑ l, L (M+2) η v (edge (M+2) e,c) (l,b) * f l) =
      (if c=b then factor M η v e b * f (edge (M+2) e) else 0) +
      (if c=(!e) ∧ b=e then p η (M+2) * f (adjacent M e) else 0) := by
  let F := fun q : State (M+2) => if q.2=b then f q.1 else 0
  have h := L_apply η v F (edge (M+2) e,c)
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type] at h
  simp only [F,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at h
  rw [h]
  cases e <;> cases c <;> cases b <;>
    simp [edge,depth,opposite,adjacent,factor,p_zero,S]
  exact Or.inl rfl

/-- After extracting [M+2], the remaining interior contribution is
exactly one entry of the projected input. -/
def term (η v : ℂ) (G : Before (M+1)) (e c b : Bool) (k : Fin (M+1)) :=
  (if c=b then factor M η v e b * read e G k else 0) +
  (if c=(!e) ∧ b=e then projection (M+1) η G (k,adjacent M e) else 0)

theorem edge_row_projection (η v : ℂ) (G : Before (M+1)) (e c b : Bool) (k : Fin (M+1)) :
    (∑ l, L (M+2) η v (edge (M+2) e,c) (l,b) * projection (M+1) η G (k,l)) =
      p η (M+2) * term η v G e c b k := by
  rw [edge_row M η v e c b (fun l => projection (M+1) η G (k,l)),projection_edge,term]
  split_ifs <;> ring

#print axioms read_eq
#print axioms projection_edge
#print axioms edge_row
#print axioms edge_row_projection
end XXZ.AnnalsGibbs.Terminal
end
