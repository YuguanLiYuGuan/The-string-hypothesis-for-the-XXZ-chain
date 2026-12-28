import AnnalsGibbs.PVIIIFixed

/-! Rational specialization of PVIIIScalar. The recurrence has no
denominators involving Q. Use the finite sum where all samples are nonzero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (EndSpace)
open Step61.Site.Fusion.Spin.Pass (Bits)
open Product.ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000

variable {φ : ℝ} {L N K M : ℕ} {τ f : ℂ → ℂ} {v : ℂ}

theorem eta : (grid 1).η = I := by simp [Ends.η,grid]

def edge (φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) :=
  (Q.twist φ ^ j)⁻¹ * ((grid 1).u v j)^L

def upper (L : ℕ) (v : ℂ) (j : ℕ) := ((grid 1).u v (j+1))^L

def lower (φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) := Q.twist φ * ((grid 1).u v j)^L

def spec (φ : ℝ) (L : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  Fusion.value (edge φ L v) (τ ∘ (grid 1).u v) (upper L v) (lower φ L v)

def P (φ : ℝ) (L D : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  spec φ L τ v 0 D * spec φ L τ v 1 D / (edge φ L v 0 * edge φ L v D)

theorem u_ne (hv : v.re ≠ 0) (j : ℕ) : (grid 1).u v j ≠ 0 := by
  intro h
  exact hv (by simpa only [Ends.u_re,zero_re] using congrArg Complex.re h)

theorem edge_ne (φ : ℝ) (hv : v.re ≠ 0) (L j : ℕ) : edge φ L v j ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (twist_ne _))) (pow_ne_zero _ (u_ne hv _))

theorem lower_ne (φ : ℝ) (hv : v.re ≠ 0) (L j : ℕ) : lower φ L v j ≠ 0 :=
  mul_ne_zero (twist_ne _) (pow_ne_zero _ (u_ne hv _))

theorem balance (φ : ℝ) (L : ℕ) (v : ℂ) (j : ℕ) :
    lower φ L v j * edge φ L v (j+1) = upper L v j * edge φ L v j := by
  have hz := twist_ne φ
  rw [lower,edge,upper,edge,pow_succ]
  field_simp

theorem tq_at (v : ℂ)
    (hf : (Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).TQ f) (j : ℕ) :
    τ ((grid 1).u v j) * (grid 1).sample f v (j+1) =
      upper L v j * (grid 1).sample f v j + lower φ L v j * (grid 1).sample f v (j+2) := by
  have ht := hf ((grid 1).u v j)
  simp only [Q.periodic,id_eq] at ht
  simp only [Ends.sample,upper,lower,Ends.u_succ,eta,
    show ∀ a b : ℂ, 2*(a+b)-b = 2*a+b by intros; ring,
    show ∀ a b : ℂ, 2*(a+b)+b = 2*a+3*b by intros; ring]
  exact ht

theorem spec_eq (hv : v.re ≠ 0)
    (hf : (Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).TQ f)
    (hq : ∀ j ≤ K+1, (grid 1).sample f v j ≠ 0) (i n : ℕ) (hn : i+n ≤ K+1) :
    spec φ L τ v i n = F ((grid 1).sample f v) (edge φ L v) i (i+n) := by
  have h : Recurrence ((grid 1).sample f v) (edge φ L v) (τ ∘ (grid 1).u v)
      (upper L v) (lower φ L v) K :=
    ⟨hq,fun j _ => lower_ne _ hv L j,fun j _ => tq_at v hf j,fun j _ => balance _ _ _ j⟩
  exact h.value_eq i n hn

theorem edge_analytic (φ : ℝ) (L j : ℕ) (v : ℂ) :
    AnalyticAt ℂ (fun z => edge φ L z j) v := by unfold edge Ends.u; fun_prop

theorem spec_analytic (φ : ℝ) (hv : v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L i m : ℕ) :
    AnalyticAt ℂ (fun z => spec φ L τ z i m) v := by
  unfold spec
  induction m using Nat.twoStepInduction with
  | zero => simp only [Fusion.value_zero]; exact analyticAt_const
  | one => simp only [Fusion.value_one]; exact edge_analytic _ _ _ _
  | more m ih ih' =>
    simp only [Fusion.value_step,Function.comp_apply]
    have ha : AnalyticAt ℂ (fun z => upper L z (i+m)) v := by unfold upper Ends.u; fun_prop
    have hd : AnalyticAt ℂ (fun z => lower φ L z (i+m)) v := by unfold lower Ends.u; fun_prop
    exact ((((ht _).comp ((grid 1).u_analytic v (i+m))).mul ih').sub
      (ha.mul ih)).div hd (lower_ne _ hv L (i+m))

theorem P_analytic (φ : ℝ) (hv : v.re ≠ 0) (ht : ∀ z, AnalyticAt ℂ τ z) (L D : ℕ) :
    AnalyticAt ℂ (P φ L D τ) v :=
  ((spec_analytic φ hv ht L 0 D).mul (spec_analytic φ hv ht L 1 D)).div
    ((edge_analytic φ L 0 v).mul (edge_analytic φ L D v))
    (mul_ne_zero (edge_ne _ hv L 0) (edge_ne _ hv L D))

theorem dense_samples {U : Set ℂ} {c : Fin (N+1) → ℂ} (ho : IsOpen U) (D : ℕ)
    (hq : (Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).RealSolution c) :
    Dense {v : U | ∀ j ≤ D+1,
      (grid 1).sample ((Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).eval c) v j ≠ 0} := by
  have ha (z : ℂ) : AnalyticAt ℂ ((Q.periodic L N id (fun _ => 1) τ I (Q.twist φ)).eval c) z := by
    change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1),
      (w/2)^j.val * (1:ℂ)^(N-j.val) * c j) z
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  apply dense_iff_inter_open.mpr
  intro W hw hW
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := dense_iff_inter_open.mp ((grid 1).dense_samples D ha hq.1)
    _ (ho.isOpenMap_subtype_val W hw) (hW.image _)
  exact ⟨v,hv,hs⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.tq_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.spec_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.P_analytic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear.dense_samples
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted.Linear
end
