import AnnalsGibbs.EPerEndVII
import AnnalsGibbs.ESumVII
/-! Trace of the derivative of the twisted monodromy. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount Filter
open scoped Topology

def chain (L : ℕ) := (List.finRange L).reverse
def tper (L : ℕ) (η : ℂ) (φ : ℝ) (t : ℂ) := trZ (twist φ) (mon (chain L) η t)

theorem tper_eq (L : ℕ) (η : ℂ) (φ : ℝ) (t : ℂ) :
    tper L η φ t = (sinh η)⁻¹ ^ L • spinMatrix
      ((U (chain L) η 0 (sinh η*t)).A + twist φ • (U (chain L) η 0 (sinh η*t)).D) := by
  have le : (chain L).length = L := by simp [chain]
  rw [tper,trZ,mon,le,spin_add,spin_smul,smul_add,smul_comm ((sinh η)⁻¹ ^ L) (twist φ)]
  rfl

theorem at_end (h : 2 ≤ L) :
    ∃ j : Fin L, j.val = 0 ∧ ∃ l, j ∉ l ∧ chain L = l ++ [j] := by
  cases L with
  | zero => omega
  | succ L =>
    refine ⟨0,rfl,((List.finRange L).map Fin.succ).reverse,?_,?_⟩
    · simp
    · simp [chain,List.finRange_succ]

theorem at_front (h : 2 ≤ L) :
    ∃ i : Fin L, i.val = L-1 ∧ ∃ l, chain L = i::l := by
  cases L with
  | zero => omega
  | succ L =>
    refine ⟨Fin.last L,rfl,(List.map Fin.castSucc (List.finRange L)).reverse,?_⟩
    rw [chain,List.finRange_succ_last,List.reverse_append]
    rfl

theorem period_end (h : 2 ≤ L) (Δ φ : ℝ) {i j : Fin L} {l : List (Fin L)}
    (hi : i.val = L-1) (hj : j.val = 0) (hl : chain L = i::l) :
    inside Δ 0 i l + ((Δ:ℂ) • (1 : PS L) + pair 1 Δ φ L i.val j.val) =
    ((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L := by
  have out (b : Bool) (x : ℝ) := exponent_eq 1 0 0 0 1 0 Δ x b one_ne_zero L
  have e := out false 0
  have f := out true φ
  simp only [div_one,neg_smul,one_smul,zero_smul,add_zero] at e f
  have k := sum_descending h Δ 0 0 i l hl
  rw [reduced,sub_eq_add_neg _ (dimensionless _ _ _ _ _ _ _ _),← e,exponent,Gibbs.Bond.boundary,ite_eq_left h] at k
  simp only [Bool.false_eq_true,ite_false,fieldZ,ofReal_zero,mul_zero,zero_smul,sub_zero,
    field,neg_zero,add_zero] at k
  rw [hi,hj,k,reduced,sub_eq_add_neg _ (dimensionless _ _ _ _ _ _ _ _),← f,exponent,Gibbs.Bond.boundary,ite_eq_left h]
  simp only [ite_true]
  module

theorem close_jet (h : 2 ≤ L) {Δ : ℝ} (φ : ℝ) (F : List (Fin L) → ℂ → Aux L)
    (hf : ∀ i l, (i::l).Nodup → Jet (F (i::l)) (shift (i::l)) (front i l Δ * shift (i::l))) :
    HasDerivAt ((fun t => trZ (twist φ) (F (chain L) t))) ((((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L) *
        (fun t => trZ (twist φ) (F (chain L) t)) 0) 0 ∧
    ∀ w, ((fun t => trZ (twist φ) (F (chain L) t)) 0) *ᵥ w = 0 → w = 0 := by
  obtain ⟨i,hi,l,hl⟩ := at_front h
  obtain ⟨j,hj,k,hk,e⟩ := at_end h
  have act : lastAct j (shift (chain L)) := by rw [e]; exact last_act j k hk
  have a : Jet (F (chain L)) (shift (chain L))
      (front i l Δ * shift (chain L)) := by
    rw [hl]
    exact hf i l (by rw [← hl];exact List.nodup_reverse.mpr (List.nodup_finRange L))
  constructor
  · have d := (a.2 false false).add ((a.2 true true).const_smul (twist φ))
    have t := trace_front i j act l Δ φ
    rw [period_end h Δ φ hi hj hl] at t
    rw [show (fun t => trZ (twist φ) (F (chain L) t)) 0 = trZ (twist φ) (shift (chain L)) by simp only [a.1],← t]
    exact d
  · change ∀ w, (trZ (twist φ) (F (chain L) 0)) *ᵥ w = 0 → w = 0
    rw [a.1,e]
    exact shift_inj j k hk (Complex.exp_ne_zero _)

theorem periodic_jet (h : 2 ≤ L) {η : ℂ} (hc : sinh η ≠ 0) {Δ : ℝ} (hz : cosh η = Δ)
    (φ : ℝ) :
    HasDerivAt (tper L η φ) ((((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L) *
        tper L η φ 0) 0 ∧
    ∀ w, (tper L η φ 0) *ᵥ w = 0 → w = 0 := by
  exact close_jet h φ (fun l => mon l η) (mon_jet hc hz)

#print axioms close_jet
#print axioms periodic_jet

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
