import AnnalsGibbs.EBulkVII
import AnnalsGibbs.EFreeVII

/-! The derivative of the periodic monodromy, before taking the
twisted trace. The product of the interchanges stays on the right. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

def mon (l : List (Fin L)) (η t : ℂ) : Aux L :=
  (sinh η)⁻¹ ^ l.length • coord (T l η 0 (sinh η*t))

theorem mon_cons (i : Fin L) (l : List (Fin L)) (η t : ℂ) :
    mon (i::l) η t = gate i η t * mon l η t := by
  simp only [mon,gate,T_cons,Pi.zero_apply,sub_zero,List.length_cons,coord_mul,
    smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ]

def shift (l : List (Fin L)) : Aux L :=
  l.foldr (fun i p => flipSite i * p) 1

theorem shift_nil : shift ([] : List (Fin L)) = 1 := rfl
theorem shift_cons (i : Fin L) (l : List (Fin L)) :
    shift (i::l) = flipSite i * shift l := rfl

theorem shift_left (l : List (Fin L)) : ∃ N : Aux L, N * shift l = 1 := by
  induction l with
  | nil => exact ⟨1,one_mul _⟩
  | cons i l ih =>
    obtain ⟨N,h⟩ := ih
    exact ⟨N * flipSite i,by rw [shift_cons,mul_assoc,← mul_assoc (flipSite i),flip_flip,one_mul,h]⟩

theorem transport (i : Fin L) {M : Aux L} (h : fresh i M) :
    flipSite i * M = diagAux (atSite i M) * flipSite i := by
  rw [← move i h,mul_assoc,flip_flip,mul_one]

def front (i : Fin L) (l : List (Fin L)) (Δ : ℝ) :=
  edge i Δ + diagAux (inside Δ 0 i l)

theorem shift_gate (i : Fin L) (z : ℂ) :
    edge i z * flipSite i = first i z := by
  rw [← first_flip,mul_assoc,flip_flip,mul_one]

theorem ordered_jet {Δ : ℝ} (F : List (Fin L) → ℂ → Aux L) (G : Fin L → ℂ → Aux L)
    (hn : F [] = fun _ => 1)
    (step : ∀ i l t, F (i::l) t = G i t * F l t)
    (hg : ∀ i, Jet (G i) (flipSite i) (first i Δ))
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    Jet (F (i::l)) (shift (i::l)) (front i l Δ * shift (i::l)) := by
  have mg : F (i::l) = fun t => G i t * F l t := funext (step i l)
  rw [mg,shift_cons]
  clear mg
  induction l generalizing i with
  | nil =>
    rw [shift_nil,mul_one]
    rw [hn,show (fun t => G i t * (1:Aux L)) = G i by simp,
      front,inside_nil,fieldZ,ofReal_zero,mul_zero,zero_smul,neg_zero,
      show diagAux (0:PS L) = 0 by ext a b : 1; simp [diagAux],add_zero,shift_gate]
    exact hg i
  | cons j l ih =>
    obtain ⟨hi,hj⟩ := List.nodup_cons.mp hl
    have hji : j.val ≠ i.val := fun v => hi (by simp [Fin.ext v])
    have hf : fresh i (front j l Δ) := by
      intro a b x y
      simp only [front,Matrix.add_apply,edge,of_apply,diagAux,diagonal_apply]
      apply Commute.add_left
      · split
        · exact (E_commute hji _ _ _ _).smul_left _
        · exact E_commute hji _ _ _ _
      · split
        · exact inside_away Δ 0 j i l hi x y
        · exact Commute.zero_left _
    have key : atSite i (front j l Δ) = inside Δ 0 i (j::l) := by
      have h := atSite_step j i Δ (inside Δ 0 j l)
      rw [two_smul,two_smul,two_smul] at h
      have d (X : PS L) : diagAux (X+X) = diagAux X + diagAux X := by
        ext a b : 1
        by_cases h : a=b <;> simp [diagAux,h]
      rw [d,add_add_add_comm] at h
      have e (X : Aux L) : atSite i (X+X) = atSite i X + atSite i X := by
        simp only [atSite,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
      rw [e] at h
      apply_fun (fun X => (1/2:ℂ) • X) at h
      rw [front,inside_cons]
      linear_combination (norm := module) h
    have u := ih j hj
    rw [← show F (j::l) = _ from funext (step j l),← shift_cons] at u
    have v := (hg i).product u
    rw [← mul_assoc (flipSite i) (front j l Δ),transport i hf,key] at v
    rw [front,add_mul,← mul_assoc,shift_gate,← mul_assoc (diagAux _)]
    exact v

theorem mon_jet {η : ℂ} (hc : sinh η ≠ 0) {Δ : ℝ} (hz : cosh η = Δ)
    (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    Jet (mon (i::l) η) (shift (i::l)) (front i l Δ * shift (i::l)) := by
  apply ordered_jet (fun m => mon m η) (fun i => gate i η) _ (fun i m => mon_cons i m η) _ i l hl
  · funext t
    simp [mon,T_nil,coord_one]
  · intro j
    rw [← hz]
    exact gate_jet j hc

#print axioms ordered_jet
#print axioms mon_jet

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
