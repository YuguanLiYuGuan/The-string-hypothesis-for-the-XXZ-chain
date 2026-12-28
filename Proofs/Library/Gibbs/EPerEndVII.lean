import AnnalsGibbs.EPerJetVII

/-! The action of the twisted shift at the end of the list fixes the
position and the sign of the twisted bond. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def trZ (z : ℂ) (A : Aux L) := A false false + z • A true true

def lastAct (i : Fin L) (A : Aux L) : Prop :=
  ∀ a b x y, E L i.val a b * A x y = if b=y then A x a else 0

theorem last_act (i : Fin L) (l : List (Fin L)) (hi : i ∉ l) :
    lastAct i (shift (l ++ [i])) := by
  induction l with
  | nil =>
    intro a b x y
    simp only [List.nil_append,shift_cons,shift_nil,mul_one,flipSite,of_apply]
    by_cases h : b=y
    · subst y; simp [E_mul]
    · rw [E_zero i _ _ _ _ h,ite_eq_right h]
  | cons j l ih =>
    intro a b x y
    have hij : i.val ≠ j.val := fun e => hi (by simp [Fin.ext e])
    specialize ih (fun m => hi (List.mem_cons_of_mem _ m))
    rw [List.cons_append,shift_cons,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    simp only [flipSite,of_apply,← mul_assoc]
    simp only [(E_commute hij a b _ _).eq,mul_assoc (E L j.val _ _) (E L i.val a b),ih a b]
    by_cases e : b=y <;> simp [e]

theorem apply_shift {i : Fin L} {A : Aux L} (ha : lastAct i A) (z : ℂ) (a b : Bool) :
    E L i.val a b * trZ z A = (if b then z else (1:ℂ)) • A b a := by
  cases b <;> simp [trZ,mul_add,ha a]

theorem shift_inj (i : Fin L) (l : List (Fin L)) (hi : i ∉ l) {z : ℂ} (hz : z ≠ 0)
    (w : Step33.WallCount.Bits L → ℂ)
    (hw : trZ z (shift (l ++ [i])) *ᵥ w = 0) : w = 0 := by
  have e (a b : Bool) : shift (l ++ [i]) b a *ᵥ w = 0 := by
    have d := congrArg (fun X : PS L => X *ᵥ w) (apply_shift (last_act i l hi) z a b)
    simp only [← mulVec_mulVec,hw,mulVec_zero,smul_mulVec] at d
    cases b <;> simpa [hz] using d.symm
  obtain ⟨B,hB⟩ := shift_left (l ++ [i])
  have t := congrArg (fun Y : Aux L => Y false false *ᵥ w) hB
  simpa [Matrix.mul_apply,Fintype.sum_bool,add_mulVec,← mulVec_mulVec,e] using t.symm

theorem trace_front (i j : Fin L) {A : Aux L} (h : lastAct j A)
    (l : List (Fin L)) (Δ φ : ℝ) :
    trZ (twist φ) (front i l Δ * A) =
    (inside Δ 0 i l + ((Δ:ℂ) • (1 : PS L) + pair 1 Δ φ L i.val j.val)) * trZ (twist φ) A := by
  have he : star (phase φ) = twist φ := by
    simp [phase,twist,← exp_conj,mul_comm]
  have ht : phase φ * twist φ = 1 := by
    rw [phase,twist,← exp_add,show (φ:ℂ)*I + -I * φ = 0 by ring,exp_zero]
  have bond : (Δ:ℂ) • (1 : PS L) + pair 1 Δ φ L i.val j.val =
      (Δ:ℂ) • (E L i.val false false * E L j.val false false +
        E L i.val true true * E L j.val true true) +
      twist φ • (E L i.val false true * E L j.val true false) +
      phase φ • (E L i.val true false * E L j.val false true) := by
    rw [parallel,pair,he,one_smul]
    simp only [ofReal_action,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_one]
    module
  rw [bond,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    add_mul,mul_assoc,mul_assoc,mul_assoc,mul_assoc,apply_shift h,apply_shift h,apply_shift h,
    apply_shift h]
  simp only [trZ,front,edge,diagAux,Matrix.mul_apply,Fintype.sum_bool,Matrix.add_apply,of_apply,
    diagonal_apply,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,zero_mul,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_smul,ht,smul_add]
  module

#print axioms last_act
#print axioms apply_shift
#print axioms shift_inj
#print axioms trace_front
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
