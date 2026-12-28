import Trajectory

/-! The pointwise equality of weights before integration over event times. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass
variable {n : ℕ} (x : Bits (n+1)) (B : ℕ → Record)

def siteFactor (b Δ z : ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (leftWeight b z (recordSite x B 0)) (fun j =>
    rate b Δ z (recordSite x B j.castSucc) (recordSite x B j.succ))

def incomingCost : Fin (n+1) → ℝ :=
  Fin.cases 0 (fun j => interaction (recordSite x B j.castSucc) (recordSite x B j.succ))

theorem cost_sum :
    ∑ i, incomingCost x B i = ∑ i, wallCost x B i := by
  have h (j : Fin n) : wallCost x B j.castSucc =
      interaction (recordSite x B j.castSucc) (recordSite x B j.succ) := by
    rw [wallCost,dite_eq_left (show j.castSucc.val+1 < n+1 from Nat.succ_lt_succ j.isLt)]
    rfl
  have he : wallCost x B (Fin.last n) = 0 := by simp [wallCost]
  rw [Fin.sum_univ_succ (incomingCost x B), Fin.sum_univ_castSucc (wallCost x B)]
  simp only [incomingCost,Fin.cases_zero,Fin.cases_succ,he,h,zero_add,add_zero]

theorem siteFactor_eq (b Δ z : ℝ) (h₀ : B 0 = empty)
    (ha : ∀ i, legal (recordSite x B i)) (i : Fin (n+1)) :
    siteFactor x B b Δ z i = b ^ (B (i.val+1)).events.length *
      Real.exp (z * occupation x i - b * Δ * incomingCost x B i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : (recordSite x B 0).1 = empty := h₀
    rw [siteFactor, Fin.cases_zero,leftWeight,ite_eq_left ⟨h,ha _⟩]
    simp [incomingCost,occupation,recordSite]
  · rw [siteFactor,Fin.cases_succ,rate,ite_eq_left ⟨ha _,ha _⟩]
    simp [incomingCost,occupation,recordSite]
    exact Or.inl rfl

theorem right_of_traj (h : B (n+1) = empty) (ha : ∀ i, legal (recordSite x B i)) :
    rightWeight (recordSite x B (Fin.last n)) = 1 := by
  apply indicator_of_mem
  exact ⟨ha _,h⟩

theorem siteFactor_prod (b Δ z : ℝ) {w : List (HopEvent (n+1))}
    (hw : HopChain x x w) (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (he : ∀ i ≤ n+1, bondEvents w i = (B i).events)
    (h₀ : B 0 = empty) (hr : B (n+1) = empty)
    (ha : ∀ i, legal (recordSite x B i)) :
    Real.exp (-z * ((n+1:ℕ):ℝ) / 2) *
      (∏ i, siteFactor x B b Δ z i) * rightWeight (recordSite x B (Fin.last n)) =
    b ^ w.length * Real.exp (∫ t in Icc (0:ℝ) 1, diagonalEnergy b z Δ (track x w t)) := by
  have hlen : ∑ i : Fin (n+1), (B (i.val+1)).events.length = w.length := by
    convert length_bondEvents_sum w using 1
    exact Finset.sum_congr rfl fun i _ => by rw [he _ i.isLt]
  simp_rw [right_of_traj x B hr ha, mul_one, siteFactor_eq x B b Δ z h₀ ha]
  rw [diagonal_on_trajectory b z Δ hw ho B he,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hlen,← Real.exp_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,cost_sum,mul_left_comm,← Real.exp_add]
  congr 2
  ring

end XXZ.AnnalsGibbs.Original
