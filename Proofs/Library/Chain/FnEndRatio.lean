import FnEndTransfer
import FnCountEnds
import FnSpinPlaceDet
import FnSpinPlaceBound

/-! All four traces use the same physical partition function. Replacing
an insertion by the identity tests the normalization of the end factors. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

open Gibbs.Centered.Cluster
variable {b z Δ C γ K : ℝ} {n d e : ℕ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}

open scoped MatrixOrder ComplexOrder in
theorem mean_id (b z Δ : ℝ) (L : ℕ) : mean b z Δ (1 : Physical L) = 1 := by
  rw [mean_state,Gibbs.Centered.mean,mul_one]
  apply Complex.ext
  · exact Gibbs.state_trace (free_self _ _ _ _)
  · exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (Gibbs.state_pos (free_self b z Δ L))).trace_nonneg).2.symm

theorem id_conserves (d : ℕ) : conserving (1 : Physical d) := by
  intro y x h
  by_cases he : y = x
  · rw [he]
  exact (h (Matrix.one_apply_ne he)).elim

theorem ratio (P : Params → H →L[ℂ] H) (ht : t (b,z) ≠ 0)
    (p m q : ℕ) (X : Physical d) (Z : Physical e)
    (hd : 0 < d) (he : 0 < e) (hc : conserving X) (hn : n = p+d+m+e+q) :
    let w : Params := (b,z)
    let F := transfer Δ t P w
    mean b z Δ (place (n+1) p X * place (n+1) (p+(d+1)+m) Z) =
      left Δ t w p X ((F.T^m) (right Δ t w q Z)) / Gibbs.Centered.Cluster.factor F (p+d+m+e+q) := by
  intro w F
  rw [free_end_pair _ _ _ _ _ _ _ _ hd he hc hn]
  subst n
  have h := pow_ne_zero (p+d+m+e+q) (inv_ne_zero ht)
  rw [factor_den,← mul_div_mul_left _ _ h]
  congr 1
  simp only [left,right,raw,transfer,F,w,
    ContinuousLinearMap.comp_apply,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul,pow_add]
  ring

theorem connected (ht : t (b,z) ≠ 0) (h : Estimates (transfer Δ t P (b,z)) C γ)
    (hne : ∀ l, Gibbs.Centered.Cluster.factor (transfer Δ t P (b,z)) l ≠ 0)
    (hK : 1 ≤ K) (hh : ∀ (r l : ℕ) (A : Physical l),
      ‖left Δ t (b,z) r A‖ ≤ K^(l+1) * ‖A‖ ∧ ‖right Δ t (b,z) r A‖ ≤ K^(l+1) * ‖A‖)
    (p m q : ℕ) (X : Physical d) (Z : Physical e) (hd : 0 < d) (he : 0 < e)
    (hc : conserving X) (hn : n = p+d+m+e+q) :
    let A := place (n+1) p X
    let B := place (n+1) (p+(d+1)+m) Z
    ‖mean b z Δ (A * B) - mean b z Δ A * mean b z Δ B‖ ≤
      (costBound C γ K)^(d+e+1) * ‖X‖ * ‖Z‖ * Real.exp (-γ*((m+1:ℕ):ℝ)) := by
  have hf := fun (U : Physical d) (V : Physical e) (hu : conserving U) =>
    ratio (Δ:=Δ) P ht p m q U V hd he hu hn
  have h1 := hf 1 1 (id_conserves d)
  have hx := hf X 1 hc
  have hz := hf 1 Z (id_conserves d)
  have hl := place_one (n+1) p d (by omega)
  have hr := place_one (n+1) (p+(d+1)+m) e (by omega)
  dsimp only at h1 hx hz ⊢
  rw [hl,hr,mul_one,mean_id] at h1
  rw [hr,mul_one] at hx
  rw [hl,one_mul] at hz
  rw [hf X Z hc,hx,hz]
  refine cov_bound _ h hK (p:=p) (m:=m) (q:=q) X Z _ _ _ _ (hh p d X).1 ?_
    (hh q e Z).2 ?_ ((div_eq_iff (hne _)).mp h1.symm |>.trans (one_mul _))
  · simpa using (hh p d 1).1
  · simpa using (hh q e 1).2

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
