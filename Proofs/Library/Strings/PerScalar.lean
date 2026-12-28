import AnnalsGibbs.PVIIIFixed
import AnnalsGibbs.DVIIISineMatch

/-! Sine weights. The periodic edge weights balance the two coefficients of the TQ
equation. The recursion uses no Q denominators. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

def edge (α φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) :=
  (Q.twist φ ^ j)⁻¹ * sin ((grid α).u v j)^L

def upper (α : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) := sin ((grid α).u v (j+1))^L

def lower (α φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) := Q.twist φ * sin ((grid α).u v j)^L

def spec (α φ : ℝ) (L : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  Fusion.value (edge α φ L v) (τ ∘ (grid α).u v) (upper α L v) (lower α φ L v)

def P (α φ : ℝ) (L D : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  spec α φ L τ v 0 D * spec α φ L τ v 1 D / (edge α φ L v 0 * edge α φ L v D)

variable {α φ : ℝ} {L N K M : ℕ} {τ f : ℂ → ℂ} {v : ℂ}

theorem sin_ne (α : ℝ) (hv : Real.sin v.re ≠ 0) (j : ℕ) : sin ((grid α).u v j) ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp he
  have hr := congrArg Complex.re hk
  simp [Ends.u,coordinates,anisotropy] at hr
  exact hv (Real.sin_eq_zero_iff.mpr ⟨k,hr.symm⟩)

theorem edge_ne (α φ : ℝ) (hv : Real.sin v.re ≠ 0) (L j : ℕ) : edge α φ L v j ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (twist_ne _))) (pow_ne_zero _ (sin_ne α hv _))

theorem lower_ne (α φ : ℝ) (hv : Real.sin v.re ≠ 0) (L j : ℕ) : lower α φ L v j ≠ 0 :=
  mul_ne_zero (twist_ne _) (pow_ne_zero _ (sin_ne α hv _))

theorem balance (α φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) :
    lower α φ L v j * edge α φ L v (j+1) = upper α L v j * edge α φ L v j := by
  have hz := twist_ne φ
  rw [lower,edge,upper,edge,pow_succ]
  field_simp

theorem tq_at (v : ℂ)
    (hf : (Q.periodic L N sin cos τ (grid α).η (Q.twist φ)).TQ f) (j : ℕ) :
    τ ((grid α).u v j) * (grid α).sample f v (j+1) =
      upper α L v j * (grid α).sample f v j + lower α φ L v j * (grid α).sample f v (j+2) := by
  have ht := hf ((grid α).u v j)
  simp only [Q.periodic] at ht
  simp only [Ends.sample,upper,lower,Ends.u_succ,
    show ∀ a b : ℂ, 2*(a+b)-b = 2*a+b by intros; ring,
    show ∀ a b : ℂ, 2*(a+b)+b = 2*a+3*b by intros; ring]
  exact ht

theorem spec_eq (hv : Real.sin v.re ≠ 0)
    (hf : (Q.periodic L N sin cos τ (grid α).η (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ K+1, (grid α).sample f v j ≠ 0) (i n : ℕ) (hn : i+n ≤ K+1) :
    spec α φ L τ v i n = F ((grid α).sample f v) (edge α φ L v) i (i+n) := by
  have h : Recurrence ((grid α).sample f v) (edge α φ L v) (τ ∘ (grid α).u v)
      (upper α L v) (lower α φ L v) K :=
    ⟨hq,fun j _ => lower_ne _ _ hv L j,fun j _ => tq_at v hf j,fun j _ => balance _ _ _ _ j⟩
  exact h.value_eq i n hn

theorem edge_analytic (α φ : ℝ) (L j : ℕ) (v : ℂ) :
    AnalyticAt ℂ (fun z => edge α φ L z j) v := by unfold edge Ends.u; fun_prop

theorem spec_analytic (α φ : ℝ) (hv : Real.sin v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L i m : ℕ) :
    AnalyticAt ℂ (fun z => spec α φ L τ z i m) v := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero => simp only [Fusion.value_zero]; exact analyticAt_const
  | one => simp only [Fusion.value_one]; exact edge_analytic _ _ _ _ _
  | more m ih ih' =>
    simp only [Fusion.value_step,Function.comp_apply]
    have ha : AnalyticAt ℂ (fun z => upper α L z (i+m)) v := by unfold upper Ends.u; fun_prop
    have hd : AnalyticAt ℂ (fun z => lower α φ L z (i+m)) v := by unfold lower Ends.u; fun_prop
    exact ((((ht _).comp ((grid α).u_analytic v (i+m))).mul ih').sub
      (ha.mul ih)).div hd (lower_ne _ _ hv L (i+m))

variable {U : Set ℂ}

theorem P_holomorphic (α φ : ℝ) (hv : ∀ v ∈ U, Real.sin v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L D : ℕ) :
    DifferentiableOn ℂ (P α φ L D τ) U := by
  intro z hz
  have h := hv z hz
  exact (((spec_analytic α φ h ht L 0 D).mul (spec_analytic α φ h ht L 1 D)).div
    ((edge_analytic α φ L 0 z).mul (edge_analytic α φ L D z))
    (mul_ne_zero (edge_ne _ _ h L 0) (edge_ne _ _ h L D))).differentiableAt.differentiableWithinAt

theorem dense_samples {c : Fin (N+1) → ℂ} (ho : IsOpen U) (D : ℕ)
    (hq : (Q.periodic L N sin cos τ (grid α).η (Q.twist φ)).RealSolution c) :
    Dense {v : U | ∀ j ≤ D+1,
      (grid α).sample ((Q.periodic L N sin cos τ (grid α).η (Q.twist φ)).eval c) v j ≠ 0} := by
  have ha (z : ℂ) : AnalyticAt ℂ ((Q.periodic L N sin cos τ (grid α).η (Q.twist φ)).eval c) z := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1),
      sin (w/2)^j.val * cos (w/2)^(N-j.val) * c j) z
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := dense_iff_inter_open.mp ((grid α).dense_samples D ha hq.1)
    _ (ho.isOpenMap_subtype_val W hw) (hW.image _)
  exact ⟨v,hv,hs⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.dense_samples
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.balance
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.tq_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.spec_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.spec_analytic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig.P_holomorphic

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Trig
end
