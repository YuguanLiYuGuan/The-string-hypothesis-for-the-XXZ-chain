import StringsIX.LinControl
import AnnalsGibbs.ReorderMean

/-! Bound the full rational product at arbitrary real boundary fields.
Both constants come from fixed, finite auxiliary spaces. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Complex Finset Step61.Site.Fusion.Spin.MetricForm
open Product.Rational (wtZ pairZ)
open scoped Matrix.Norms.L2Operator
variable (e : RatEnds) {T : Type} [TopologicalSpace T]
  {M : ℕ} {r y : T → ℝ}

def strip (_e : RatEnds) (M : ℕ) (r y : T → ℝ) (s : T) :=
  Product.Rational.pt (M+1) (r s) (y s)
theorem strip_continuous (M : ℕ) (hr : Continuous r) (hy : Continuous y) :
    Continuous (e.strip M r y) := by unfold strip Product.Rational.pt; fun_prop

theorem weight_cost (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : Fin (M+2),
      ‖wtZ (M+1) 0 i.val / wtZ (M+1) 0 j.val‖ ≤ C := by
  let f (i j : Fin (M+2)) := ‖wtZ (M+1) 0 i.val / wtZ (M+1) 0 j.val‖
  refine ⟨∑ i, ∑ j, f i j, by unfold f; positivity,fun i j => ?_⟩
  exact (single_le_sum (f:=fun b => f i b) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ b, f a b) (fun _ _ => by unfold f; positivity) (mem_univ i))

theorem operator_bound [CompactSpace T] (hr : Continuous r) (hy : Continuous y)
    (hs : ∀ s, |y s| < 1) (hne : ∀ s, r s ≠ 0) :
    ∃ K : ℝ, ∀ s L, ‖e.pMatrix L M (e.strip M r y s)‖ ≤ K := by
  have hne' (s : T) : (e.strip M r y s).re ≠ 0 := by
    simp [strip,Product.Rational.pt,div_ofNat_re,hne s]
  obtain ⟨B,_,hb⟩ := Product.Rational.compact_operator (M:=M) hr hy hs hne
  obtain ⟨C,hC,hc⟩ := weight_cost M
  obtain ⟨F,_,hf⟩ := e.factor_bound (M+1) (M+1) (M+1) (e.strip_continuous M hr hy) hne'
  refine ⟨Fintype.card (Terms (M+1) (M+1)) * ((F*(C*B))*(C*B)), fun s L => ?_⟩
  have hu (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex (M+1) (M+1)) :
      ‖op (pairZ (M+1) (M+1) (M+1) 0 (e.strip M r y s) σ i j)‖ ≤ C*B := by
    rw [norm_op,Product.Rational.on_full (hne' s),norm_smul]
    refine mul_le_mul (hc _ _) ?_ (norm_nonneg _) hC
    let w : Product.ScalarQuotient.Coord (M+1) := ⟨(0,1),by simp⟩
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hb s L σ j.1 j.2.rev i.1 i.2.rev w w)
  rw [←norm_op]
  exact weighted_operator (e.operator_sum (hne' s) (M+1) (M+1) (M+1) L)
    (hf s) (fun _ => hu Fin.revPerm _ _) (fun _ => hu 1 _ _)

#print axioms weight_cost
#print axioms operator_bound
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
