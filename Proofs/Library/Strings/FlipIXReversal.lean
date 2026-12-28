import StringsIX.FlipIXPeriod
import StringsIX.SpinEigen

/-! Reverse the full transfer matrices in spin coordinates. For z ≠ 0,
rescale the previously established hyperbolic identity. For z = 0 use
analyticity of the finite entries, before taking any eigenvectors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Filter Gibbs.Bond XXZ.StringsIX.Resonance.Model
open scoped Topology

theorem invert_subset (r : Finset (Fin L)) :
    invertBits (bits L r) = bits L rᶜ := by
  funext i
  by_cases h : i ∈ r <;> simp [bits,invertBits,h]

theorem paired (l : List (Fin L)) (z η u : ℂ) :
    Reversal.Paired (row l z η u) (row l z η u) := by
  intro a d r t
  have he (v : ℂ) (hv : v ≠ 0) :
      row l v η u (!a) (!d) rᶜ tᶜ = row l v η u a d r t := by
    have hm := Reversal.mirror l (v*η) 0 (v*u) a d r t
    rw [row_scale hv]
    simp only [Matrix.smul_apply,hm]
  by_cases hz : z = 0
  · subst z
    by_contra hn
    have ha (a d : Bool) (r t : Finset (Fin L)) :
        AnalyticAt ℂ (fun v => row l v η u a d r t) 0 :=
      row_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _)
        (s_analytic _ _) l a d r t
    have hc := ((ha (!a) (!d) rᶜ tᶜ).sub (ha a d r t)).continuousAt
    obtain ⟨v,hv,hn'⟩ := ((eventually_mem_nhdsWithin).and
      ((hc.eventually_ne (sub_ne_zero.mpr hn)).filter_mono
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
    exact hn' (sub_eq_zero.mpr (he v hv))
  exact he z hz

theorem swapped_b (z p u : ℂ) : b z (-p) u = b z p (-u) := by
  by_cases h : z = 0
  · simp [h,b,s_zero,c_zero]
  simp [b,s_ne h,even_c]

theorem swapped_rows (l : List (Fin L)) (z η u : ℂ) (a d : Bool)
    (r t : Finset (Fin L)) :
    (row l z η u (!a) (!d) * row l.reverse z η u (!d) (!a)) rᶜ tᶜ =
      (row l z η u a d * row l.reverse z η u d a) r t := by
  symm
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Reversal.word L) _ _ fun v => ?_
  exact congrArg₂ (·*·) (paired l z η u a d r v).symm
    (paired l.reverse z η u d a v t).symm

theorem swapped_diag (l : List (Fin L)) (z η q u : ℂ) (a : Bool)
    (r t : Finset (Fin L)) :
    diag l z η (-q) u (!a) rᶜ tᶜ = diag l z η q u a r t := by
  have e (d : Bool) := swapped_rows l z η u a d r t
  have e₀ := e false
  have e₁ := e true
  simp only [Bool.not_true,Bool.not_false] at e₀ e₁
  simp only [diag,swapped_b,neg_neg,Matrix.add_apply,Matrix.smul_apply,e₀,e₁,add_comm]

theorem reverse_periodic (l : List (Fin L)) (z η u : ℂ) (φ : ℝ) :
    spinMatrix (perFull l z η (twist (-φ)) u) =
      twist (-φ) • reversal L (spinMatrix (perFull l z η (twist φ) u)) := by
  ext x y
  obtain ⟨r,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [Matrix.smul_apply,reversal_entry,invert_subset,invert_subset,
    spinMatrix_apply,spinMatrix_apply,Reversal.twist_neg]
  have e₀ := paired l z η u false false r t
  have e₁ := paired l z η u true true r t
  simp only [Bool.not_true,Bool.not_false] at e₀ e₁
  have ht : twist φ ≠ 0 := Complex.exp_ne_zero _
  simp only [perFull,Matrix.add_apply,Matrix.smul_apply,e₀,e₁,smul_eq_mul]
  rw [mul_add,←mul_assoc,inv_mul_cancel₀ ht,one_mul,add_comm]

theorem reverse_open (l : List (Fin L)) (z η p q u : ℂ) :
    spinMatrix (opFull l z η (-p) (-q) u) =
      reversal L (spinMatrix (opFull l z η p q u)) := by
  ext x y
  obtain ⟨r,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [reversal_entry,invert_subset,invert_subset,spinMatrix_apply,spinMatrix_apply]
  have e₀ := swapped_diag l z η (-q) u false r t
  have e₁ := swapped_diag l z η (-q) u true r t
  simp only [Bool.not_true,Bool.not_false,neg_neg] at e₀ e₁
  simp only [opFull,Matrix.add_apply,Matrix.smul_apply,e₀,e₁,swapped_b,
    show -u-η = -(u+η) by ring,neg_neg,add_comm]

theorem reverse_open_fields (l : List (Fin L)) (z η u : ℂ) (g k : ℝ) :
    spinMatrix (opFull l z η (coefficient z η (-g)) (coefficient z η (-k)) u) =
      reversal L (spinMatrix (opFull l z η (coefficient z η g) (coefficient z η k) u)) := by
  have e (g : ℝ) : coefficient z η (-g) = -coefficient z η g := by
    simp [coefficient,neg_div]
  rw [e,e,reverse_open]

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.invert_subset
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.paired
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.swapped_b
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.swapped_rows
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.swapped_diag
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_periodic
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_open
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reverse_open_fields
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
