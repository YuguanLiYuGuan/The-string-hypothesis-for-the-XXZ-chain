import XXZ.PhaseFourSiteDirections
import XXZ.PhaseThreeUnitCount

/-! Step 61 §4. Deform the homogeneous value in coefficient space at
the fixed rational angle. The target of the chart is affine. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}


theorem target_limit (n : ℕ) : Tendsto (target (n:=n)) (𝓝 0) (𝓝 (baseOffset n)) := by
  let u : Limit.Point n → Values n 0 := fun y i => y (baseIndex n i)
  have hu : Continuous u := continuous_pi fun _ => continuous_apply _
  have he : target (n:=n) = fun y => baseEquiv n (u y) + baseOffset n := by
    funext y
    have h : baseCoeffs (u y) = y := by funext i; simp [baseCoeffs,u]
    exact (congrArg target h.symm).trans (basePoly_eval _).symm
  rw [he]
  have hc := ((baseEquiv n).toLinearMap.continuous_of_finiteDimensional.comp hu).add
    (continuous_const (y:=baseOffset n))
  have hz : u 0 = 0 := rfl
  have ht : Tendsto (fun y => baseEquiv n (u y) + baseOffset n) (𝓝 0)
      (𝓝 (baseEquiv n (u 0) + baseOffset n)) := hc.tendsto _
  rwa [hz,map_zero,zero_add] at ht

def Code (n m : ℕ) := Σ k : ℕ, (Fin (n-k*m) → ℂ) × Values k 0

def code {y : Limit.Point n} (j : Glue.Label m d 0 y) : Code n m :=
  ⟨j.1.val, Chart.take _ (Glue.core m j.1.val j.2.1.val),j.2.2.val⟩

def coeffs (a : Param n m k 0) : Code n m := ⟨k,a.1,a.2.1⟩

theorem encoded {y : Limit.Point n} (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (x : Param n m k 0)
    (h : output w d (angle d m,x) = target y) :
    ∃ j : Glue.Label m d 0 y, code j = coeffs x := by
  obtain ⟨z,hz,h₁,h₂⟩ := limiting_solution hm hd hk (Nat.zero_le k) w x h
  have ht : k ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hk
  have hf : ∀ i, MvPolynomial.eval x.2.1 (atCenter k 0 i) = Limit.segment n k 0 z i := by
    intro i
    exact (centerPolynomial_low _ _).symm.trans
      ((congrArg (fun p : ℂ[X] => p.coeff (eqIndex i)) h₂.symm).trans
      (Limit.f_segment z 0 k i (Nat.zero_le _)))
  refine ⟨⟨⟨k,Nat.lt_succ_of_le ht⟩,⟨z,hz⟩,⟨x.2.1,Nat.zero_le _,hf⟩⟩,?_⟩
  change (⟨k,Chart.take _ (Limit.monicValue (2*k) (n-k*m) z),x.2.1⟩ : Code n m) = _
  rw [h₁,take_monic]
  rfl

theorem deform_actual (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0}
    (hr : Directions d w p) (hc : output w d (angle d m,p) = baseOffset n) :
    ∃ g : Limit.Point n → Param n m k 0, Tendsto g (𝓝 0) (𝓝 p) ∧
      ∀ᶠ y in 𝓝 (0 : Limit.Point n), output w d (angle d m,g y) = target y := by
  let α := angle d m
  have hi := hr.injective hm hd hk
  have hj (v : Param n m k 0)
      (ht : HasDerivAt (fun t : ℂ => output w d (α,p+t • v)) 0 0) : v=0 := by
    have hl : HasDerivAt (fun t : ℂ => p+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
    have hh := (Jac.partial_has (output_at w hm hd p)).comp_hasDerivAt_of_eq (0:ℂ) hl (by simp)
    exact hi ((hh.unique ht).trans (map_zero _).symm)
  have he : finrank ℂ (Param n m k 0) = finrank ℂ (Limit.Point n) := by
    rw [param_dim (by omega) hk (Nat.zero_le k)]
    simp [Limit.Point,Limit.Id]
  obtain ⟨g,hg,hga,hge,_⟩ := invert_branch (output_at w hm hd p) he hj
  rw [hc] at hg hga hge
  have ht : Tendsto (fun y : Limit.Point n => (α,target y)) (𝓝 0) (𝓝 (α,baseOffset n)) :=
    tendsto_const_nhds.prodMk_nhds (target_limit n)
  refine ⟨fun y => g (α,target y),hg ▸ hga.tendsto.comp ht,?_⟩
  exact ht.eventually hge

theorem deform (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0}
    (hr : Directions d w p) (hc : output w d (angle d m,p) = baseOffset n) :
    ∃ g : Limit.Point n → Param n m k 0, Tendsto g (𝓝 0) (𝓝 p) ∧
      ∀ᶠ y in 𝓝 (0 : Limit.Point n), ∃ j : Glue.Label m d 0 y, code j = coeffs (g y) := by
  obtain ⟨g,hg,he⟩ := deform_actual hm hd hk hr hc
  exact ⟨g,hg,he.mono fun _ hy => encoded hm hd hk _ _ hy⟩

end XXZ.Step61.Specialize

