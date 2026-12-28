import AnnalsGibbs.FuseVIIAnalytic

/-! The coefficients of the fused transfer matrices do not depend on L. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Finset Complex
set_option maxHeartbeats 1000000
variable (e : Ends) {T : Type} [TopologicalSpace T]
  (V : T → ℂ) (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0)

theorem b_continuous (g : ℝ) : Continuous (e.b g) :=
  continuous_iff_continuousAt.mpr fun v => (e.b_analytic g v).continuousAt

theorem B_continuous : Continuous e.B :=
  continuous_iff_continuousAt.mpr fun v => (e.B_analytic v).continuousAt

include hV hv

theorem coeff_continuous (j : ℕ) : Continuous fun t => e.coeff (V t) j :=
  continuous_iff_continuousAt.mpr fun t =>
    (e.coeff_analytic (hv t) j).continuousAt.comp hV.continuousAt

theorem weight_continuous (i m : ℕ) (a b : Fin (m+1)) :
    Continuous fun t => e.weight (V t) i m a b := by
  have hu (j : ℕ) : Continuous fun t => e.u (V t) j := by unfold u; fun_prop
  have hc (g : ℝ) (j : ℕ) : Continuous fun t => e.b g (e.u (V t) j) :=
    (e.b_continuous g).comp (hu j)
  have hd (g : ℝ) (j : ℕ) : Continuous fun t => e.b g (-e.u (V t) j) :=
    (e.b_continuous g).comp (hu j).neg
  have hn (g : ℝ) (j : ℕ) (t : T) : e.b g (e.u (V t) j) ≠ 0 :=
    e.b_ne _ (by rw [e.u_re]; exact hv t)
  have hr : Continuous fun t => e.r (V t) i :=
    continuous_iff_continuousAt.mpr fun t =>
      (e.r_analytic (hv t) i).continuousAt.comp hV.continuousAt
  have hs : Continuous fun t => sinh (2*e.u (V t) i + m*e.η) := by unfold u; fun_prop
  have ht := continuous_finsetProd (range m) fun k _ =>
    (hc e.minus (i+k)).mul (hc e.plus (i+k+1))
  have hb := continuous_finsetProd (range (m+1)) fun k _ =>
    e.B_continuous.comp (hu (i+k)).neg
  have hp : Continuous fun t => e.prefactor (V t) i m :=
    ((hr.mul hs).mul ht).div hb (fun t => prod_ne_zero_iff.mpr fun k _ =>
      e.reflected_ne (hv t) (i+k))
  have ha := continuous_finsetProd (range a.val) fun k _ =>
    (hd e.plus (i+(m-k))).div (hc e.plus (i+k+1)) (hn e.plus (i+k+1))
  have hl := continuous_finsetProd (range b.val) fun k _ =>
    (hd e.minus (i+k)).div (hc e.minus (i+(m-1-k))) (hn e.minus (i+(m-1-k)))
  exact (hp.mul ha).mul hl

theorem family (hη : sinh e.η ≠ 0) (M N D : ℕ) : Data.Family (fun t => e.data M N D (V t)) := by
  have hn (t : T) (j : ℕ) := e.bulk_ne (hv t) j
  have h₀ (t : T) : sinh (V t) ≠ 0 := Step61.Site.Fusion.sinh_off (hv t)
  refine ⟨fun t => ⟨hη,by simp [data,η],hv t⟩,continuous_const,hV,?_,?_,?_,
    e.weight_continuous V hV hv 1 M,e.weight_continuous V hV hv 0 N⟩
  · simp only [data,Step61.Site.Fusion.Spin.scalar,Step61.Site.Fusion.Spin.S]
    fun_prop
  · exact fun t => mul_ne_zero (hn t (D-1+1)) (h₀ t)
  · exact ((e.coeff_continuous V hV hv 0).mul (e.coeff_continuous V hV hv D)).inv₀
      fun t => mul_ne_zero (e.coeff_ne (hv t) _) (e.coeff_ne (hv t) _)

theorem short_bound [CompactSpace T] (M : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ t, ∀ i j, ‖e.short M (V t) i j‖ ≤ W := by
  have h (i j : Fin (M+1)) : Continuous fun t => e.short M (V t) i j :=
    ((e.coeff_continuous V hV hv 0).inv₀ (fun t => e.coeff_ne (hv t) 0)).mul
      (e.weight_continuous V hV hv 1 M i j)
  have hs : Continuous fun t => ∑ i, ∑ j, ‖e.short M (V t) i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h i j).norm
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max W 0,le_max_right _ _,fun t i j => ?_⟩
  have h₁ : ‖e.short M (V t) i j‖ ≤ ∑ k, ‖e.short M (V t) i k‖ :=
    single_le_sum (f:=fun k => ‖e.short M (V t) i k‖) (fun _ _ => norm_nonneg _) (mem_univ j)
  have h₂ : (∑ k, ‖e.short M (V t) i k‖) ≤ ∑ l, ∑ k, ‖e.short M (V t) l k‖ :=
    single_le_sum (f:=fun l => ∑ k, ‖e.short M (V t) l k‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
  exact h₁.trans (h₂.trans ((Real.le_norm_self _).trans
    ((hW t (Set.mem_univ t)).trans (le_max_left _ _))))

#print axioms coeff_continuous
#print axioms weight_continuous
#print axioms family
#print axioms short_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
