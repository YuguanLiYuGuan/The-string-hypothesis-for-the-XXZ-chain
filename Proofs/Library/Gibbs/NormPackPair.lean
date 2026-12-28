import AnnalsGibbs.NormPack
import AnnalsGibbs.ReorderPair

/-! Apply ScalarQuotient.combined_pack_interior to a matrix unit as in ReorderPair.
The ratio at the two ends is uniformly bounded on a compact family
provided the internal [j] are nonzero. The product estimate uses the
bounds for U only at the two indicated site permutations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Interior
open Finset
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 850000

variable {m M L : ℕ} {η : ℂ} {H C : ℝ}

theorem combined_unit (hp : Product.ScalarQuotient.Interior m η)
    (v : ℂ) (x y : Bits L) (i j : DoubleIndex m m) :
    combined m m η v x y i j = (wt m η i.2.rev.val / wt m η j.2.rev.val) *
      word m η v x y (Matrix.single j.1 j.2.rev 1) i.1 i.2.rev := by
  have he := Product.ScalarQuotient.combined_pack_interior hp v x y (Matrix.single j.1 j.2.rev 1)
  rw [pack_unit η j,Matrix.mulVec_smul,Matrix.mulVec_single_one] at he
  have h : wt m η j.2.rev.val * combined m m η v x y i j =
      word m η v x y (Matrix.single j.1 j.2.rev 1) i.1 i.2.rev * wt m η i.2.rev.val :=
    congrFun he i
  have hn := Product.ScalarQuotient.wt_ne_interior hp (show j.2.rev.val ≤ m by omega)
  rw [div_mul_eq_mul_div,eq_div_iff hn, mul_comm _ (wt m η j.2.rev.val),h,mul_comm]

variable {d : Data (M+1) (M+1)}

theorem pair_U (hp : Product.ScalarQuotient.Interior (M+1) d.η)
    (hg : d.g = Spin.scalar (M+1) d.η d.v)
    (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex (M+1) (M+1)) :
    d.pair σ i j = (wt (M+1) d.η i.2.rev.val / wt (M+1) d.η j.2.rev.val) •
      Product.U M d.η d.v σ j.1 j.2.rev i.1 i.2.rev := by
  ext x y
  rw [Data.pair,hg,Matrix.smul_apply,paired,Interior.combined_unit hp]
  simp only [Product.U,Product.action, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

theorem norm_pair_of_U (hp : Product.ScalarQuotient.Interior (M+1) d.η)
    (hg : d.g = Spin.scalar (M+1) d.η d.v)
    (σ : Equiv.Perm (Fin L)) (hu : ∀ i j a b, ‖Product.U M d.η d.v σ i j a b‖ ≤ H)
    (hc : 0 ≤ C) (hw : ∀ i j : Fin (M+2), ‖wt (M+1) d.η i.val / wt (M+1) d.η j.val‖ ≤ C)
    (i j : DoubleIndex (M+1) (M+1)) :
    ‖d.pair σ i j‖ ≤ C * H := by
  rw [Interior.pair_U hp hg, norm_smul]
  exact mul_le_mul (hw _ _) (hu _ _ _ _) (norm_nonneg _) hc

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {f : T → Data (M+1) (M+1)}

theorem ratio_bound (hd : Data.Family f)
    (hp : ∀ t, Product.ScalarQuotient.Interior (M+1) (f t).η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ i j : Fin (M+2),
      ‖wt (M+1) (f t).η i.val / wt (M+1) (f t).η j.val‖ ≤ C := by
  let w (t : T) (i : Fin (M+2)) := wt (M+1) (f t).η i.val
  have hw (i : Fin (M+2)) : Continuous fun t => w t i :=
    continuous_iff_continuousAt.mpr fun t =>
      wt_continuousAt (s := t) (k := i.val) hd.eta (hp t) (by omega)
  have h : Continuous fun t => ∑ i, ∑ j, ‖w t i / w t j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hw i).div (hw j) (fun t =>
        Product.ScalarQuotient.wt_ne_interior (hp t) (show j.val ≤ M+1 by omega))).norm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun t i j => ?_⟩
  have h₁ : ‖w t i / w t j‖ ≤ ∑ k, ‖w t i / w t k‖ :=
    single_le_sum (f:=fun k => ‖w t i / w t k‖) (fun _ _ => norm_nonneg _) (mem_univ j)
  have h₂ : (∑ k, ‖w t i / w t k‖) ≤ ∑ l, ∑ k, ‖w t l / w t k‖ :=
    single_le_sum (f:=fun l => ∑ k, ‖w t l / w t k‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
  exact h₁.trans (h₂.trans ((Real.le_norm_self _).trans
    ((hC t (Set.mem_univ t)).trans (le_max_left _ _))))

theorem uniform_product_of_U (hd : Data.Family f)
    (hp : ∀ t, Product.ScalarQuotient.Interior (M+1) (f t).η)
    (hg : ∀ t, (f t).g = Spin.scalar (M+1) (f t).η (f t).v)
    (hu : ∀ t L (r : Bool) i j a b,
      ‖Product.U M (f t).η (f t).v (Product.order r L) i j a b‖ ≤ H) :
    ∃ K : ℝ, ∀ t L, ‖(f t).normalizedProduct L‖ ≤ K := by
  obtain ⟨C,hC,hw⟩ := Interior.ratio_bound hd hp
  exact uniform_product hd
    (fun t L => Interior.norm_pair_of_U (hp t) (hg t) Fin.revPerm (hu t L true) hC (hw t))
    (fun t L => Interior.norm_pair_of_U (hp t) (hg t) 1 (hu t L false) hC (hw t))

#print axioms combined_unit
#print axioms pair_U
#print axioms norm_pair_of_U
#print axioms ratio_bound
#print axioms uniform_product_of_U
end XXZ.AnnalsGibbs.Inversion.Reorder.Interior
end
