import AFOBondRetained

/-! Enlarging either margin. Compare to a common larger periodic system.
The derivative order is fixed even when the prescribed support interval
is enlarged inside that system. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

variable {W : Q.Weights} {Δ : ℝ} {p : ℕ}

theorem support_window (h : d ≤ N) (hp : k ≤ p) (ht : p+d+k ≤ N)
    (X : Product.Physical d) :
    supported (univ.filter fun i => k ≤ i.val ∧ i.val+k < N)
      (translateSites N p (embed h X)) := by
  intro i hi a b
  obtain ⟨j,rfl⟩ := (cyclic N p).surjective i
  have hj : d ≤ j.val := by
    apply (cyclic_outside (by omega : p+d ≤ N) j).mpr
    simp only [mem_filter,mem_univ,true_and] at hi
    omega
  rw [← translate_E]
  exact (embed_away h X j hj a b).map (translateSites N p)

theorem periodic_margins (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : Product.Physical d) (hd : 0 < d) (hp : k ≤ p)
    (ht : p+d+k ≤ N) (hr : N+1 < R) :
    iteratedDeriv k (inserted W z (embed (show d ≤ R by omega) X)) 0 =
      iteratedDeriv k (fun b : ℂ => mean z Δ
        (translateSites N p (embed (show d ≤ N by omega) X))
        (core N N) (fun _ => b * (scale Δ : ℂ))) 0 := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, N = a+2*k+1 := ⟨N-2*k-1,by omega⟩
  subst N
  have hs : supported (univ.filter fun i => k ≤ i.val ∧ i.val ≤ k+a)
      (translateSites (a+2*k+1) p (embed (show d ≤ a+2*k+1 by omega) X)) := by
    intro i hi
    apply support_window _ hp ht X i
    simp only [mem_filter,mem_univ,true_and] at *
    omega
  refine Eq.trans ?_ (periodic hW hw hΔ z _ hs (show a+2*k+2 < R by omega))
  rw [embed_translate _ (by omega),translate_inserted hW hw hΔ _ _ _ (by omega)]

theorem enlarged_margins (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : Product.Physical (1+l)) (hp : k ≤ p) (ht : p+(1+l)+k ≤ N) :
    iteratedDeriv k (fun b : ℂ => mean z Δ (centerResponse k X) (core _ (l+2*k+1))
      (fun _ => b * (scale Δ : ℂ))) 0 =
    iteratedDeriv k (fun b : ℂ => mean z Δ
      (translateSites N p (embed (show 1+l ≤ N by omega) X))
      (core N N) (fun _ => b * (scale Δ : ℂ))) 0 :=
  (periodic_left hW hw hΔ z X (show l+2*k+2 < N+2 by omega)).symm.trans
    (periodic_margins hW hw hΔ z X (by omega) hp ht (by omega))

#print axioms periodic_margins
#print axioms enlarged_margins
end XXZ.StringsIX.FiniteDifference.Bonds
end
