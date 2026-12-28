import StringsIX.SpinImpWeight
import StringsIX.ImpLimit

/-! A row indexed by i occurs only once and depends only on β_i.
Its constant and linear coefficients therefore suffice for all
derivatives in which each β_i is used at most once. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Jets

theorem analytic_iterate {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) x := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem linear_jet (L : Variables n →L[ℂ] ℂ) (f : ℂ → ℂ)
    (S : Finset (Fin n)) (x : Variables n) (hf : AnalyticAt ℂ f (L x)) :
    mixed direction S (fun b => f (L b)) x =
    (∏ i ∈ S, L (direction i)) * iteratedDeriv S.card f (L x) := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => simp [Jets.empty,iteratedDeriv_zero]
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi _ h).false
    have he : mixed direction S (fun b => f (L b)) =ᶠ[𝓝 x]
        fun b => (∏ j ∈ S, L (direction j)) * iteratedDeriv S.card f (L b) := by
      filter_upwards [(L.continuous.continuousAt (x:=x)).eventually hf.eventually_analyticAt] with b hb
      exact ih b hb
    have hd := ((analytic_iterate hf S.card).differentiableAt.hasDerivAt.hasFDerivAt.comp
      x L.hasFDerivAt).const_mul (∏ j ∈ S, L (direction j))
    rw [insert_min direction hi,partialAt,he.fderiv_eq (𝕜:=ℂ),prod_insert hn,
      card_insert_of_notMem hn,iteratedDeriv_succ]
    change fderiv ℂ (fun b => _ * ((iteratedDeriv S.card f) ∘ L) b) x _ = _
    rw [hd.fderiv]
    change (∏ j ∈ S, L (direction j)) * (L (direction i) * deriv _ (L x)) = _
    ring

/-- Equality of the coefficients under the square-zero condition. -/
structure Same (f g : Variables n → ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  equal : ∀ S, mixed direction S f 0 = mixed direction S g 0

namespace Same
variable {f g u v : Variables n → ℂ}

theorem single {p q : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (he : p 0=q 0) (hd : deriv p 0=deriv q 0) (i : Fin n) :
    Same (fun b => p (b i)) (fun b => q (b i)) := by
  let L := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i
  refine ⟨hp.comp (f:=L) (L.analyticAt 0),hq.comp (f:=L) (L.analyticAt 0),fun S => ?_⟩
  change mixed direction S (fun b => p (L b)) 0 = mixed direction S (fun b => q (L b)) 0
  rw [linear_jet L p S 0 (by rwa [map_zero]),linear_jet L q S 0 (by rwa [map_zero]),map_zero]
  by_cases h : ∀ j ∈ S, j=i
  · by_cases hS : S=∅
    · simp [hS,iteratedDeriv_zero,he]
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hS
    have hi := h j hj
    have e : S={i} := by
      ext k
      rw [mem_singleton]
      exact ⟨h k,fun ek => ek.symm ▸ hi ▸ hj⟩
    simp [e,iteratedDeriv_succ,iteratedDeriv_zero,hd]
  push Not at h
  obtain ⟨j,hj,e⟩ := h
  have hv : L (direction j) = 0 := by
    change direction j i = 0
    simp [direction,e.symm]
  rw [prod_eq_zero hj hv,zero_mul,zero_mul]

theorem identity (hf : AnalyticAt ℂ f 0) : Same f f := ⟨hf,hf,fun _ => rfl⟩
theorem scalar (c : ℂ) : Same (n:=n) (fun _ => c) (fun _ => c) := identity analyticAt_const

theorem trans_near (h : Same f g) (hu : f =ᶠ[𝓝 0] u) (hv : g =ᶠ[𝓝 0] v) : Same u v where
  left := h.left.congr hu
  right := h.right.congr hv
  equal S := by
    rw [←(Jets.congr direction hu S).self_of_nhds,←(Jets.congr direction hv S).self_of_nhds,
      h.equal]

theorem plus (h : Same f g) (k : Same u v) :
    Same (fun b => f b + u b) (fun b => g b + v b) := by
  refine ⟨h.left.add k.left,h.right.add k.right,fun S => ?_⟩
  change mixed direction S (f+u) 0 = mixed direction S (g+v) 0
  rw [Jets.add direction h.left k.left,Jets.add direction h.right k.right,h.equal,k.equal]

theorem times (h : Same f g) (k : Same u v) :
    Same (fun b => f b * u b) (fun b => g b * v b) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,fun S => ?_⟩
  change mixed direction S (f*u) 0 = mixed direction S (g*v) 0
  rw [Jets.mul direction h.left k.left,Jets.mul direction h.right k.right]
  simp only [h.equal,k.equal]

theorem inverse (h : Same f g) (hf : f 0 ≠ 0) :
    Same (fun b => (f b)⁻¹) (fun b => (g b)⁻¹) := by
  have he := h.equal ∅
  rw [Jets.empty,Jets.empty] at he
  have hg : g 0 ≠ 0 := he ▸ hf
  have k := h.times (identity ((h.left.inv hf).mul (h.right.inv hg)))
  have m : Same (fun b => (g b)⁻¹) (fun b => (f b)⁻¹) := by
    apply k.trans_near
    · filter_upwards [h.left.continuousAt.eventually_ne hf] with x hx
      rw [Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,←mul_assoc,mul_inv_cancel₀ hx,one_mul]
    filter_upwards [h.right.continuousAt.eventually_ne hg] with x hx
    rw [Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,mul_left_comm,mul_inv_cancel₀ hx,mul_one]
  exact ⟨m.right,m.left,fun S => (m.equal S).symm⟩

theorem ratio (h : Same f g) (k : Same u v) (hu : u 0 ≠ 0) :
    Same (fun b => f b / u b) (fun b => g b / v b) := by
  simp only [div_eq_mul_inv]
  exact h.times (k.inverse hu)

theorem sum {I : Type} (s : Finset I) {a b : I → Variables n → ℂ}
    (h : ∀ i, Same (a i) (b i)) :
    Same (fun x => ∑ i ∈ s, a i x) (fun x => ∑ i ∈ s, b i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact scalar 0
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).plus ih

theorem product {I : Type} (s : Finset I) {a b : I → Variables n → ℂ}
    (h : ∀ i, Same (a i) (b i)) :
    Same (fun x => ∏ i ∈ s, a i x) (fun x => ∏ i ∈ s, b i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty];exact scalar 1
  | @insert i s hi ih => simp only [prod_insert hi];exact (h i).times ih
end Same

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.linear_jet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.single
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.plus
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.times
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.inverse
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.ratio
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.sum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Same.product
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
