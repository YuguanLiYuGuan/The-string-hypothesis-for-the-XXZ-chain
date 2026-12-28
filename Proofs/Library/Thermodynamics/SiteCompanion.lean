import XXZ.PhaseFourSiteScalar

/-! Descending comparison in (F) for complex anisotropy, using
FcPivotCoeff with nonzero sinh instead of real positivity. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection Orbit Chart Auxiliary
  Fixed.Comparison Bethe
private theorem divided_head_coeff {n j : ℕ} {z a : ℂ} {p q : ℂ[X] × ℂ[X]}
    (hp : Head z p j a) (hq : Head z q n 1) :
    ((1+X) * divided p q).coeff (n+j) =
      (X*p.1).coeff j * q.2.coeff n - p.2.coeff j * (X*q.1).coeff n := by
  have he : X * divided p q = X * p.1 * q.2 - p.2 * (X * q.1) := by
    unfold divided
    ring
  have hb : (X * divided p q).natDegree ≤ j+n := by
    rw [he]
    exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le hp.1 hq.2.1)
      (natDegree_mul_le_of_le hp.2.1 hq.1)).trans (le_of_eq (max_self _))
  have hl : (divided p q).coeff (j+n) = 0 := by
    rw [← coeff_X_mul]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hb)
  rw [add_mul, one_mul, coeff_add, Nat.add_comm n j, hl, zero_add, he, coeff_sub,
    coeff_mul_add_eq_of_natDegree_le hp.1 hq.2.1,
    coeff_mul_add_eq_of_natDegree_le hp.2.1 hq.1]


variable {n m d : ℕ} {z : ℂ}

theorem pivot_eval (j : Fin n) (hs : sinh z ≠ 0) (a A B C D : ℂ)
    (hp : ∀ k : ℂ, k^2 - 2*cosh z*k + 1 = 0 → k*A + B = a*k^j.val)
    (hq : ∀ k : ℂ, k^2 - 2*cosh z*k + 1 = 0 → k*C + D = 1*k^n) :
    A*D - B*C = pivot j z * a := by
  let k : ℂ := exp z
  have hk : k ≠ 0 := exp_ne_zero _
  have hden : k - k⁻¹ ≠ 0 := by
    rw [show k - k⁻¹ = 2*sinh z by rw [two_sinh,exp_neg]]
    exact mul_ne_zero two_ne_zero hs
  have hsum : 2*cosh z = k + k⁻¹ := by rw [two_cosh,exp_neg]
  have hplus : k^2 - 2*cosh z*k + 1 = 0 := by
    rw [hsum, add_mul, inv_mul_cancel₀ hk]
    ring
  have hminus : (k⁻¹)^2 - 2*cosh z*k⁻¹ + 1 = 0 := by
    rw [hsum, add_mul, mul_inv_cancel₀ hk]
    ring
  have piv : pivot j z = ((k^(n-j.val))⁻¹-k^(n-j.val))/(k-k⁻¹) := rfl
  apply mul_left_cancel₀ hden
  calc
    _ = (k*A+B) * (k⁻¹*C+D) - (k⁻¹*A+B) * (k*C+D) := by ring
    _ = _ := by
      rw [hp k hplus, hp _ hminus, hq k hplus, hq _ hminus, piv, ← mul_assoc (k-k⁻¹),
        mul_div_cancel₀ _ hden, pow_sub₀ k hk j.isLt.le, mul_inv_rev, inv_inv, inv_pow, inv_pow]
      ring

theorem pivot_event (j : Fin n) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, sinh z ≠ 0 ∧ pivot j z ≠ 0 := by
  let k : ℂ := (n-j.val:ℕ)
  have hk : k ≠ 0 := by
    have hj : n-j.val ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr hj
  have ht : Tendsto (fun z => k*z) (𝓝[≠] α) (𝓝[≠] (k*α)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show ContinuousAt (fun z => k*z) α by fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mt (mul_left_cancel₀ hk) hz
  have hs (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, sinh z ≠ 0 := by
    simpa using sinh_add_eventually_ne a 0
  filter_upwards [hs α,ht.eventually (hs _)] with z hz h
  refine ⟨hz,div_ne_zero ?_ ?_⟩
  · have he : (exp z ^ (n-j.val))⁻¹ - exp z ^ (n-j.val) = -(2*sinh (k*z)) := by
      rw [two_sinh,exp_neg,neg_sub];unfold k;rw [exp_nat_mul]
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero h)
  rw [←exp_neg,←two_sinh]
  exact mul_ne_zero two_ne_zero hz

theorem t_comparison (j : Fin n) (hs : sinh z ≠ 0) (hp : pivot j z ≠ 0)
    {w y : Values n 0} (he : mapCoeff n (cosh z) w = y) :
    (pivot j z)⁻¹ * (y (.inr j) - mapCoeff n (cosh z) (above j w) (.inr j)) = w (.inr j) := by
  have hh := reduce_trunc (cosh z) n (remainderT j w) j (remainderT_high j w)
  rw [remainderT_at] at hh
  have hq := reduce_head (cosh z) n 1 (w ∘ Sum.inl)
  rw [← he]
  change (pivot j z)⁻¹ * ((site n (cosh z) w).coeff (n+j.val) -
    (site n (cosh z) (above j w)).coeff (n+j.val)) = _
  rw [←coeff_sub,site_sub_above,divided_head_coeff hh hq,
    pivot_eval j hs _ _ _ _ _ hh.2.2 hq.2.2]
  exact inv_mul_cancel_left₀ hp _

def Known (n : ℕ) (f : Values n 0 → ℂ) : Prop :=
  ∃ p : FcExpr (Symbol n), ∀ z, sinh z ≠ 0 → (∀ j : Fin n, pivot j z ≠ 0) →
    ∀ θ x τ, AnalyticOnNhd ℂ τ Set.univ → ScalarEquation n z θ x τ →
      p.eval (observed n z θ τ) = f x

theorem Known.companion (h : ∀ j : Fin n, Known n (fun x => x (.inl j))) (j : Fin n) :
    Known n (fun x => x (.inr j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have ha (k : Var n 0) : Known n (fun x => above j x k) := by
      rcases k with k|k
      · exact h k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk] using ih k hk
      simp only [above,Sum.elim_inr,ite_eq_right hk]
      exact ⟨.const 0,fun _ _ _ _ _ _ _ _ => rfl⟩
    choose g hg using ha
    let c : FcExpr (Symbol n) := .var (.inl ⟨cosh,fun _ => analyticAt_cosh.meromorphicAt⟩)
    let r := (Universal.P n (.inr j)).subst (fun i => i.elim c g)
    let y : FcExpr (Symbol n) := .var (.inr (.inl (.inr j)))
    refine ⟨.mul (.var (.inl ⟨_,pivot_inv j⟩)) (.add y (.mul (.const (-1)) r)),?_⟩
    intro z hs hp θ x τ ht hx
    have hr : r.eval (observed n z θ τ) = mapCoeff n (cosh z) (above j x) (.inr j) := by
      unfold r
      rw [Universal.fixed_eval]
      unfold fcValues Universal.fixed
      rw [FcExpr.eval_subst,FcExpr.eval_subst]
      apply congrArg (Universal.P n (.inr j)).eval
      funext i
      cases i with
      | none => rfl
      | some k => exact hg k z hs hp θ x τ ht hx
    change (pivot j z)⁻¹ * (fcSiteCoordinates n θ (.inr j) +
      (-1) * r.eval (observed n z θ τ)) = _
    rw [hr,neg_one_mul,←sub_eq_add_neg]
    exact t_comparison j hs (hp j) hx.1

theorem Known.recovers (h : ∀ j : Fin n, Known n (fun x => x (.inl j)))
    (hm : 2 ≤ m) (hd : d.Coprime m) : ∃ P : Formula n, Recovers m d P := by
  have ha (j : Var n 0) : Known n (fun x => x j) := by
    rcases j with j|j
    · exact h j
    exact Known.companion h j
  choose g hg using ha
  have hδ : Meromorphic (δ m) := by
    intro z
    exact (show AnalyticAt ℂ (fun t => sinh (m*t)) z by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  let c : FcExpr (Symbol n) := .var (.inl ⟨_,hδ⟩)
  refine ⟨Sum.elim (fun j => g (.inl j)) (fun j => .mul c (g (.inr j))),?_⟩
  filter_upwards [Jac.delta_event hm hd,eventually_all.mpr
    (fun j : Fin n => pivot_event j (angle d m))] with z hs hp θ x τ ht hx j
  have he (k) := hg k z hs.1 (fun j => (hp j).2) θ x τ ht hx
  rw [unscaled_apply]
  rcases j with j|j
  · rw [Sum.elim_inl,Sum.elim_inl,one_mul,he]
  rw [Sum.elim_inr,Sum.elim_inr,FcExpr.eval,he]
  rfl

end XXZ.Step61.Site

end

