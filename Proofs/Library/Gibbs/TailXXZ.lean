import AnnalsGibbs.TailSite
import AnnalsGibbs.TailApprox
import AnnalsGibbs.BondLocal

/-! Truncate the free-end XXZ chain to interactions close to the block.
The term with index i contains the field at i and the bond to i+1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000

variable (b z Δ : ℝ)
def meeting (x d : ℕ) := Icc ((x:ℤ)-1) (x+d-1:ℤ)

def inside (r : Bool) (l d k R : ℕ) :=
  cutAt (indices (l+d+k)) (meeting (offset r l k) d) (term b z Δ (l+d+k) 0) (R+1)

def approxBlock (r : Bool) (l d k R : ℕ) :=
  replacement r l d k (inside b z Δ r l d k R)

def controlSize (d : ℕ) := 4*((d:ℝ)+1)*size b z Δ

theorem meeting_card (x d : ℕ) : (meeting x d).card = d+1 := by
  rw [meeting,Int.card_Icc]
  omega

theorem unit_mem (r : Bool) (l d k : ℕ) (i j : Bits d) :
    unitBlock r l d k i j ∈ supported (indices (l+d+k)) (meeting (offset r l k) d)
      (term b z Δ (l+d+k) 0) 1 := by
  intro p hp hn
  have hm : p ∉ meeting (offset r l k) d := fun h =>
    hn (mem_filter.mpr ⟨hp,p,h,by simp⟩)
  rw [meeting, mem_Icc] at hm
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  unfold term
  apply masked_comm
  · exact unitBlock_away _ _ _ _ _ _ (by omega)
  · exact unitBlock_away _ _ _ _ _ _ (by omega)

theorem approxBlock_bound (r : Bool) (l d k R : ℕ) :
    let C := controlSize b z Δ d
    let Z := approxBlock b z Δ r l d k R
    ‖Z‖ ≤ 1 + 2^d*(localSize C * localSize C) ∧
    ‖replacement r l d k (freeExponent b z Δ (l+d+k)) - Z‖ ≤ errorSize C d R := by
  have h : 4 * ((meeting (offset r l k) d).card:ℝ) * size b z Δ ≤ controlSize b z Δ d := by
    simp [meeting_card, controlSize]
  simp only [freeExponent, sum_term]
  exact replacement_approx (size_nonneg b z Δ) h (fun i _ => term_norm b z Δ _ 0 i)
    (fun _ hi _ hj => term_commute b z Δ 0 hi hj) r (unit_mem b z Δ r l d k) R

theorem inside_away (r : Bool) (l d k R : ℕ) {p : ℕ}
    (hp : p+R+1 < offset r l k ∨ offset r l k+d+R < p) :
    Away (inside b z Δ r l d k R) p := by
  intro a e
  apply Commute.sum_left
  intro i hi
  obtain ⟨hi,j,hj,h⟩ := mem_filter.mp hi
  rw [meeting,mem_Icc] at hj
  rw [abs_lt] at h
  obtain ⟨q,_,rfl⟩ := mem_image.mp hi
  unfold term
  exact masked_away b z Δ 0 (by omega) (by omega) a e

theorem away_adjoint {n p : ℕ} {A : Physical n} (h : Away A p) : Away Aᴴ p := by
  intro a e
  have he := congrArg star (h e a).eq
  rw [star_mul,star_mul,E_star,Matrix.star_eq_conjTranspose] at he
  exact he.symm

theorem approxBlock_away (r : Bool) (l d k R : ℕ) {p : ℕ}
    (hp : p+R+1 < offset r l k ∨ offset r l k+d+R < p) :
    Away (approxBlock b z Δ r l d k R) p := by
  intro a e
  unfold approxBlock replacement
  refine (Commute.one_left _).sub_left (Commute.smul_left ?_ _)
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  have hf : Away (conjugate (inside b z Δ r l d k R) (unitBlock r l d k i j) (2:ℝ)⁻¹) p := by
    intro c f
    have ha := inside_away b z Δ r l d k R hp c f
    have hu := unitBlock_away r l d k i j (p:=p) (by omega) c f
    exact ((ha.neg_left.smul_left (2:ℝ)⁻¹).exp_left.mul_left hu).mul_left
      (ha.smul_left (2:ℝ)⁻¹).exp_left
  exact (hf a e).mul_left (away_adjoint hf a e)

#print axioms meeting_card
#print axioms unit_mem
#print axioms approxBlock_bound
#print axioms inside_away
#print axioms away_adjoint
#print axioms approxBlock_away
end XXZ.AnnalsGibbs.Gibbs.Bond
end
