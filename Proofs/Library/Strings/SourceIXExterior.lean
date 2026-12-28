import StringsIX.SourceIXSymmetric

/-! On the antisymmetric quotient the last pair contributes the quantum determinant of the variable highest weight site. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Matrix
variable (e v : ℂ) (m k : ℕ)

def wedge (e v : ℂ) (m k j : ℕ) (b : Bool) :=
  blockEntry c e v (m+1) k j * baseStep c e v (m+1) true b -
  blockEntry c e v (m+1) (k+1) j * baseStep c e v (m+1) false b

theorem wedge_eq (hk : k ≤ m) (j : ℕ) (b : Bool) :
    wedge c e v m k j b =
      - (blockEntry c e v m k j * diff c e (v+m*c.eta 0) false b) -
        if j=0 then 0 else blockEntry c e v m k (j-1) * diff c e (v+m*c.eta 0) true b := by
  have hf := output c e v m k hk false j
  have ht := output c e v m k hk true j
  simp only [Bool.toNat_false,Nat.add_zero] at hf
  rw [Bool.toNat_true] at ht
  rw [wedge,hf,ht,baseStep,baseStep,
    show v+((m+1:ℕ):ℂ)*c.eta 0 = v+m*c.eta 0+c.eta 0 by push_cast;ring]
  unfold diff
  split <;> simp only [Matrix.mul_sub,Matrix.add_mul,Matrix.zero_mul,Matrix.mul_assoc] <;> abel

theorem wedge_single (hk : k ≤ m) (j : ℕ) (f : Bool → ℕ → Fin c.s → ℂ) :
    wedge c e v m k j true *ᵥ f true j + wedge c e v m k j false *ᵥ f false j =
    detWeight c e (v+m*c.eta 0) • (blockEntry c e v m k j *ᵥ f true j) -
      if j=0 then 0 else detWeight c e (v+m*c.eta 0) •
        (blockEntry c e v m k (j-1) *ᵥ f false j) := by
  simp only [wedge_eq c e v m k hk,antisymmetric]
  by_cases hj : j = 0 <;> simp [hj,Matrix.neg_mulVec, Matrix.smul_mulVec,sub_eq_add_neg]

#print axioms wedge_eq
#print axioms wedge_single
end XXZ.StringsIX.Highest.Join
end
