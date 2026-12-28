import StringsIX.SinControl
import StringsIX.OpAnalytic
import AnnalsGibbs.DVIIIResult
import AnnalsGibbs.ReorderPair

/-! Equal auxiliary dimensions in the open transfer product. Adapt ReorderMean,
ReorderControl, ReorderPair and FuseVIIFamily to the sine strip. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Sine
open Finset
open scoped Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
set_option maxHeartbeats 1100000
variable {M N L : ℕ} {T : Type} [TopologicalSpace T] [CompactSpace T] {A B C H : ℝ}
section
variable {d : Data M N}
theorem product_bound (hd : Good d) (hc : ∀ t, ‖d.weight t‖ ≤ C)
    (hu : ∀ i j, ‖op (d.pair (Fin.revPerm (n:=L)) i j)‖ ≤ A)
    (hw : ∀ i j, ‖op (d.pair (1 : Equiv.Perm (Fin L)) i j)‖ ≤ B) :
    ‖op (d.normalizedProduct L)‖ ≤ Fintype.card (Terms M N) * ((C*A)*B) :=
  weighted_operator (operator_sum hd L) hc (fun _ => hu _ _) (fun _ => hw _ _)

end
section
variable {d : T → Data M N}
theorem uniform_product (hd : Family d)
    (hu : ∀ t L i j, ‖(d t).pair (Fin.revPerm (n:=L)) i j‖ ≤ A)
    (hw : ∀ t L i j, ‖(d t).pair (1 : Equiv.Perm (Fin L)) i j‖ ≤ B) :
    ∃ K : ℝ, ∀ t L, ‖(d t).normalizedProduct L‖ ≤ K := by
  obtain ⟨C,_,hc⟩ := hd.bound
  refine ⟨Fintype.card (Terms M N) * ((C*A)*B), fun t L => ?_⟩
  rw [← norm_op]
  exact Sine.product_bound (hd.valid t) (hc t)
    (fun i j => by rw [norm_op]; exact hu t L i j)
    (fun i j => by rw [norm_op]; exact hw t L i j)

end
variable {f : T → Data (M+1) (M+1)}
open Step61.Site.Fusion.Spin
theorem ratio_bound (hd : Family f) (hp : ∀ t, Regular (M+1) (f t).η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ i j : Fin (M+2),
      ‖wt (M+1) (f t).η i.val / wt (M+1) (f t).η j.val‖ ≤ C := by
  let w (t : T) (i : Fin (M+2)) := wt (M+1) (f t).η i.val
  have hw (i : Fin (M+2)) : Continuous fun t => w t i :=
    wt_continuous hd.eta hp i.val (by omega)
  have h : Continuous fun t => ∑ i, ∑ j, ‖w t i / w t j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hw i).div (hw j) (fun t => wt_ne (hp t) (show j.val ≤ M+1 by omega))).norm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun t i j => ?_⟩
  have h₁ : ‖w t i / w t j‖ ≤ ∑ k, ‖w t i / w t k‖ :=
    single_le_sum (f:=fun k => ‖w t i / w t k‖) (fun _ _ => norm_nonneg _) (mem_univ j)
  have h₂ : (∑ k, ‖w t i / w t k‖) ≤ ∑ l, ∑ k, ‖w t l / w t k‖ :=
    single_le_sum (f:=fun l => ∑ k, ‖w t l / w t k‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
  exact h₁.trans (h₂.trans ((Real.le_norm_self _).trans
    ((hC t (Set.mem_univ t)).trans (le_max_left _ _))))

theorem uniform_product_of_U (hd : Family f) (hp : ∀ t, Regular (M+1) (f t).η)
    (hg : ∀ t, (f t).g = Spin.scalar (M+1) (f t).η (f t).v)
    (hu : ∀ t L (r : Bool) i j a b,
      ‖Product.U M (f t).η (f t).v (Product.order r L) i j a b‖ ≤ H) :
    ∃ K : ℝ, ∀ t L, ‖(f t).normalizedProduct L‖ ≤ K := by
  obtain ⟨C,hC,hw⟩ := ratio_bound hd hp
  exact uniform_product hd
    (fun t L => norm_pair_of_U (hp t) (hg t) Fin.revPerm (hu t L true) hC (hw t))
    (fun t L => norm_pair_of_U (hp t) (hg t) 1 (hu t L false) hC (hw t))

end XXZ.AnnalsGibbs.Inversion.Reorder.Sine

namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Complex Step61.Site.Fusion
open scoped Matrix.Norms.L2Operator
variable (e : SineEnds) {T : Type} [TopologicalSpace T]
  (V : T → ℂ) (hV : Continuous V) (hv : ∀ s, Real.sin (2*(V s).im) ≠ 0)
set_option maxHeartbeats 900000

include hV hv in
theorem family (ht : 0 < e.t) (M N D : ℕ) : Reorder.Sine.Family (fun t => e.data M N D (V t)) := by
  have hη : sinh e.η ≠ 0 := sinh_off (by simpa [η] using ht.ne')
  have hn (t : T) (j : ℕ) := e.bulk_ne (hv t) j
  have h₀ (t : T) : sinh (V t) ≠ 0 := sinh_ne_im (Reorder.Sine.sin_half (hv t))
  refine ⟨fun t => ⟨hη,by simp [data,η],hv t⟩,continuous_const,hV,?_,?_,?_,
    e.weight_continuous V hV hv 1 M,e.weight_continuous V hV hv 0 N⟩
  · simp only [data,Step61.Site.Fusion.Spin.scalar,Step61.Site.Fusion.Spin.S]
    fun_prop
  · exact fun t => mul_ne_zero (hn t (D-1+1)) (h₀ t)
  · exact ((e.coeff_continuous V hV hv 0).mul (e.coeff_continuous V hV hv D)).inv₀
      fun t => mul_ne_zero (e.coeff_ne (hv t) _) (e.coeff_ne (hv t) _)

variable [CompactSpace T] {M : ℕ} {r y : T → ℝ}

def strip (M : ℕ) (r y : T → ℝ) (s : T) := Product.Sine.pt (M+1) e.t (r s) (y s)

omit [CompactSpace T] in
theorem strip_continuous (M : ℕ) (hr : Continuous r) (hy : Continuous y) :
    Continuous (e.strip M r y) := by unfold strip Product.Sine.pt; fun_prop

theorem operator_bound (ht : 0 < e.t) (hr : Continuous r) (hy : Continuous y)
    (hs : ∀ s, |y s| < e.t) (hne : ∀ s, Real.sin (r s) ≠ 0) :
    ∃ K : ℝ, ∀ s L, ‖e.pMatrix L M (e.strip M r y s)‖ ≤ K := by
  have hh (s : T) : Real.sin (r s/2) ≠ 0 :=
    Reorder.Sine.sin_half (by rw [show 2*(r s /2) = r s by ring]; exact hne s)
  obtain ⟨B,_,hb⟩ := Product.Sine.compact_operator (M:=M) continuous_const hr hy hs hh
  refine Reorder.Sine.uniform_product_of_U (H:=B)
    (e.family _ (e.strip_continuous M hr hy)
      (fun s => e.point_ne (M+1) _ (hne s)) ht (M+1) (M+1) (M+2))
    (fun _ => Product.Sine.reg _ ht) (fun _ => rfl) ?_
  intro s L a i j k l
  let w : Product.ScalarQuotient.Coord (M+1) := ⟨(0,1), by simp⟩
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    (hb s L (Product.order a L) i j k l w w)

#print axioms family
#print axioms operator_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
