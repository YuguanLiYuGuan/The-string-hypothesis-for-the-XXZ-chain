import XXZ.PhaseFourDetOrbitMaximum
import XXZ.PhaseFourDetOrbitMinors

/-! Step 65 orbit §2. A polynomial λ whose roots are in the unit disk
sends the disk of radius two onto a set containing the unit circle.
Apply the maximum modulus principle to get coefficient bounds. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N : ℕ} {z : ℂ} {L P : ℂ[X]} {A t : ℝ}

structure Disc (L : ℂ[X]) (s : ℕ) : Prop where
  monic : L.Monic
  degree : L.natDegree = s
  roots : ∀ u, L.eval u = 0 → ‖u‖ ≤ 1

theorem upper_product (u : Multiset ℂ) (z : ℂ) (h : ∀ w ∈ u, ‖w‖ ≤ 1) :
    ‖(u.map (z-·)).prod‖ ≤ (‖z‖+1)^u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons w u ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    apply mul_le_mul ((norm_sub_le _ _).trans (by gcongr; exact h w (by simp)))
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))) (norm_nonneg _) (by positivity)

theorem lower_product (u : Multiset ℂ) (z : ℂ) (h : ∀ w ∈ u, ‖w‖ ≤ 1)
    (hz : 1 ≤ ‖z‖) : (‖z‖-1)^u.card ≤ ‖(u.map (z-·)).prod‖ := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons w u ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    have hw : ‖z‖-1 ≤ ‖z-w‖ := (sub_le_sub_left (h w (by simp)) _).trans
      (norm_sub_norm_le _ _)
    exact mul_le_mul hw (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))
      (pow_nonneg (sub_nonneg.mpr hz) _) (norm_nonneg _)

theorem Disc.on_roots (h : Disc L s) : ∀ w ∈ L.roots, ‖w‖ ≤ 1 :=
  fun w hw => h.roots w ((mem_roots h.monic.ne_zero).mp hw)

theorem Disc.upper (h : Disc L s) (z : ℂ) : ‖L.eval z‖ ≤ (‖z‖+1)^s := by
  have hp := IsAlgClosed.splits L
  rw [hp.eval_eq_prod_roots_of_monic h.monic,←h.degree,hp.natDegree_eq_card_roots]
  exact upper_product _ _ h.on_roots

theorem Disc.lower (h : Disc L s) (hz : 1 ≤ ‖z‖) : (‖z‖-1)^s ≤ ‖L.eval z‖ := by
  have hp := IsAlgClosed.splits L
  rw [hp.eval_eq_prod_roots_of_monic h.monic,←h.degree,hp.natDegree_eq_card_roots]
  exact lower_product _ _ h.on_roots hz

theorem Disc.preimage (h : Disc L s) (hs : 0 < s) (hz : ‖z‖ = 1) :
    ∃ u, ‖u‖ ≤ 2 ∧ L.eval u = z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.eval_surjective (p:=L) (by rw [h.degree];exact hs.ne') z
  change L.eval u = z at hu
  refine ⟨u,?_,hu⟩
  by_contra! he
  have hm := h.lower (show 1 ≤ ‖u‖ by linarith)
  rw [hu,hz] at hm
  exact (one_lt_pow₀ (by linarith : 1 < ‖u‖-1) hs.ne').not_ge hm

theorem coeff_euclidean (P : ℂ[X]) (j : ℕ) : ‖P.coeff j‖ ≤ euclidean P := by
  by_cases hz : j ∈ P.support
  · apply (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mpr
    exact single_le_sum (f:=fun i => ‖P.coeff i‖^2) (fun _ _ => sq_nonneg _) hz
  rw [notMem_support_iff.mp hz,norm_zero]
  exact Real.sqrt_nonneg _

theorem coeffSum_le (hd : P.natDegree ≤ m) : coeffSum P ≤ (m+1:ℝ)*euclidean P := by
  change P.sum (fun _ c => ‖c‖) ≤ _
  rw [sum_over_range' _ (by simp) (m+1) (Nat.lt_succ_of_le hd)]
  apply le_trans (b:=∑ _ ∈ range (m+1), euclidean P)
  · exact sum_le_sum fun i _ => coeff_euclidean P i
  simp

theorem Disc.coeff_bound (hL : Disc L s) (hs : 0 < s) (ht : 32 ≤ t) (hA : 0 ≤ A)
    (h : ∀ w : ℂ, ‖w‖ = t → ‖P.eval (L.eval (x w))‖ ≤ A) (hd : P.natDegree ≤ m) :
    coeffSum P ≤ (m+1:ℝ)*A := by
  apply (coeffSum_le hd).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le hA
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hL.preimage hs hz
  rw [←eval_comp]
  apply annular_max ht _ hu
  intro w hw
  rw [eval_comp]
  exact h w hw

end XXZ.Step65.Orbits.Annulus
