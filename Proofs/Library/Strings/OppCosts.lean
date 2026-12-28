import StringsIX.OppResidualBound
import StringsIX.OppIXCutNorm
import StringsIX.OppFlux

/-! Track the two orientations of the weighted Hilbert-Schmidt bound,
keeping the operator bound separate from the variance. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Model
open Matrix Finset Product Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 670000

variable {M n : ℕ} {η u : ℂ}

variable {m : ℕ} {S : Product.State} {K b z Δ H J g : ℝ}
  {A : Physical n} {Y : Physical m}

structure Both (S : Product.State) (A : Physical n) (H : ℝ) : Prop where
  fwd : freeNorm S A ≤ H
  adj : freeNorm S Aᴴ ≤ H

theorem Both.of_norm (h : ‖A‖ ≤ H) : Both (rootAt b z Δ) A H :=
  ⟨(Control.of_norm h).forward,(Control.of_norm h).backward⟩

theorem Both.nonneg (h : Both S A H) : 0 ≤ H :=
  (Real.sqrt_nonneg _).trans h.fwd

theorem Both.le (h : Both S A H) (he : H ≤ J) : Both S A J :=
  ⟨h.fwd.trans he,h.adj.trans he⟩

theorem Both.of_add (h : freeNorm S A + freeNorm S Aᴴ ≤ H) : Both S A H :=
  ⟨(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h,
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h⟩

theorem Both.cost (h : Both S A H) : freeNorm S A + freeNorm S Aᴴ ≤ 2 * H :=
  (add_le_add h.fwd h.adj).trans_eq (two_mul H).symm

theorem Both.scale (h : Both S A H) {v : ℂ} (hv : ‖v‖ ≤ J) :
    Both S (v • A) (J*H) := by
  constructor
  · rw [Terminal.freeNorm_smul]
    exact mul_le_mul hv h.fwd (Real.sqrt_nonneg _) ((norm_nonneg _).trans hv)
  rw [conjTranspose_smul,Terminal.freeNorm_smul,norm_star]
  exact mul_le_mul hv h.adj (Real.sqrt_nonneg _) ((norm_nonneg _).trans hv)

theorem Both.plus {X : Physical n} (h : Both S A H) (hx : Both S X J) :
    Both S (A+X) (H+J) := by
  refine ⟨(Model.triangle _ _).trans (add_le_add h.fwd hx.fwd),?_⟩
  rw [conjTranspose_add]
  exact (Model.triangle _ _).trans (add_le_add h.adj hx.adj)

theorem Both.minus {X : Physical n} (h : Both S A H) (hx : Both S X J) :
    Both S (A-X) (H+J) := by
  simpa only [neg_one_smul,one_mul,sub_eq_add_neg] using
    h.plus (hx.scale (v:=(-1:ℂ)) (show ‖(-1:ℂ)‖ ≤ 1 by simp))

theorem Both.sum {ι : Type} [Fintype ι] [Nonempty ι] {X : ι → Physical n}
    (h : ∀ i, Both S (X i) H) : Both S (∑ i, X i) ((Fintype.card ι:ℝ) * H) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨ScalarQuotient.freeNorm_sum X (h i).nonneg (fun a => (h a).fwd),?_⟩
  rw [Matrix.conjTranspose_sum]
  exact ScalarQuotient.freeNorm_sum _ (h i).nonneg (fun a => (h a).adj)

theorem Both.attach (h : Both S A H) (hy : Both S Y J)
    (hk : 0 ≤ K) (hc : Cut S K) :
    Both S (join false A Y) (Real.sqrt K*H*J) := by
  refine ⟨(weighted_cut hk hc false A Y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h.fwd (Real.sqrt_nonneg _))
    hy.fwd (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h.nonneg)),?_⟩
  rw [join_adjoint]
  exact (weighted_cut hk hc false Aᴴ Yᴴ).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h.adj (Real.sqrt_nonneg _))
    hy.adj (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h.nonneg))

theorem Both.cast (h : Both S A H) (e : n=m) : Both S (transport e A) H := by
  subst m
  exact h

theorem deriv_norm {C : ℝ} (hc : 0 < C)
    (hn : ∀ n i j, ‖normal M η u n i j‖ ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (d : ℂ) i j,
      ‖derivPass M η u d n i j‖ ≤ B * (1+‖d‖) * n := by
  obtain ⟨D,hD,h⟩ := uniform_site_bound (M:=M) (η:=η) (u:=u) (G:=Spin.scalar M η u)
    (r:=false) (C:=C) (fun n i j => by rw [← normal_P]; exact hn n i j)
  refine ⟨D+C,by positivity,fun n d i j => ?_⟩
  rw [derivPass,error_sum]
  have ht := (norm_sum_le Finset.univ _).trans (sum_le_sum fun x _ => h n d i j x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine ht.trans ?_
  rw [mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg d]) (Nat.cast_nonneg _)

#print axioms Both.sum
#print axioms Both.attach
#print axioms deriv_norm
end XXZ.StringsIX.Resonance.Opp
end
