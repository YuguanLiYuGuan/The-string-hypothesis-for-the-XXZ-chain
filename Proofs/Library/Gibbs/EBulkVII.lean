import AnnalsGibbs.ESwapVII
import AnnalsGibbs.EDefsVII

/-! The auxiliary interaction becomes the next bond. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

theorem parallel (i j : Fin L) :
    E L i.val false false * E L j.val false false +
    E L i.val true true * E L j.val true true =
      (1/2:ℂ) • (1 : PS L) + (2:ℂ) • (Sz L i.val * Sz L j.val) := by
  have k := congrArg₂ (· * ·) (E_diag i) (E_diag j)
  rw [one_mul,add_mul,mul_add,mul_add] at k
  simp only [Sz,ofReal_action,ofReal_div,ofReal_ofNat,ofReal_one,smul_mul_assoc,
    mul_smul_comm,sub_mul,mul_sub]
  linear_combination (norm := module) (1/2:ℂ) • k

theorem atSite_edge (i j : Fin L) (Δ : ℝ) :
    atSite j (edge i Δ) = link Δ L i.val j.val := by
  simp only [atSite,edge,Fintype.sum_bool,of_apply,Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false,smul_mul_assoc,link,pair,phase,ofReal_zero,zero_mul,exp_zero,star_one,
    one_smul,ofReal_action,ofReal_mul,ofReal_div,ofReal_ofNat,ofReal_one]
  linear_combination (norm := module) (Δ:ℂ) • parallel i j

theorem atSite_step (i j : Fin L) (Δ : ℝ) (H : PS L) :
    atSite j ((2:ℂ) • edge i Δ + diagAux ((2:ℂ) • H)) =
      (2:ℂ) • (link Δ L i.val j.val + H) := by
  rw [← atSite_edge i j Δ]
  simp only [atSite,diagAux,Matrix.add_apply,Matrix.smul_apply,diagonal_apply,
    Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,add_mul,
    smul_mul_assoc,zero_mul]
  have e := congrArg (H * ·) (E_diag j)
  rw [mul_add,mul_one] at e
  linear_combination (norm := module) (2:ℂ) • e

theorem inside_away (Δ g : ℝ) (i k : Fin L) (l : List (Fin L))
    (h : k ∉ i::l) : Away (inside Δ g i l) k.val := by
  induction l generalizing i with
  | nil =>
    have hi : i.val ≠ k.val := fun v => h (by simp [Fin.ext v])
    rw [inside_nil]
    exact fun a b => ((Sz_away hi a b).smul_left _).neg_left
  | cons j l ih =>
    have hi : i.val ≠ k.val := fun v => h (by simp [Fin.ext v])
    have hj : j.val ≠ k.val := fun v => h (by simp [Fin.ext v])
    have ht := ih j (fun m => h (List.mem_cons_of_mem i m))
    rw [inside_cons]
    exact fun a b => (((Commute.one_left _).smul_left _).add_left
      (pair_away hj hi 1 Δ 0 a b)).add_left (ht a b)

theorem flow_jet {η : ℂ} (hc : sinh η ≠ 0) {Δ : ℝ} (hz : cosh η = Δ)
    {g : ℝ} {q : ℂ} (hq : q * sinh η = -(2*(g:ℂ)))
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    Jet (flow (i::l) η q) 1 ((2:ℂ) • edge i Δ + diagAux ((2:ℂ) • inside Δ g i l)) := by
  induction l generalizing i with
  | nil =>
    have move0 := flow_step i hc (flow_start (L:=L) η q) (by
      intro a b
      rw [diagonal_apply]
      split
      · exact fun _ _ => (Commute.one_left _).smul_left _
      · exact fun _ _ => Commute.zero_left _)
    rw [hz] at move0
    suffices h : (2:ℂ) • inside Δ g i [] =
        atSite i (Matrix.diagonal fun a => (q * (sign a * sinh η)) • (1 : PS L)) by
      rw [h]; exact move0
    simp only [inside_nil,fieldZ,Sz,ofReal_action,ofReal_div,ofReal_one,ofReal_ofNat,atSite,
      Fintype.sum_bool,diagonal_apply,sign,Bool.false_eq_true,Bool.true_eq_false,ite_true,
      ite_false,zero_mul,neg_mul,one_mul,smul_mul_assoc,mul_neg,hq]
    module
  | cons j l ih =>
    obtain ⟨hi,hj⟩ := List.nodup_cons.mp hl
    have hji : j.val ≠ i.val := fun v => hi (by simp [Fin.ext v])
    have m := flow_step i hc (ih j hj) (by
      intro a b x y
      simp only [Matrix.add_apply,Matrix.smul_apply,edge,of_apply,diagAux,diagonal_apply]
      apply Commute.add_left
      · apply Commute.smul_left
        split
        · exact (E_commute hji _ _ _ _).smul_left _
        · exact E_commute hji _ _ _ _
      · split
        · exact (inside_away Δ g j i l hi x y).smul_left _
        · exact Commute.zero_left _)
    rw [hz,atSite_step] at m
    exact m

#print axioms parallel
#print axioms atSite_edge
#print axioms atSite_step
#print axioms inside_away
#print axioms flow_jet
end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
