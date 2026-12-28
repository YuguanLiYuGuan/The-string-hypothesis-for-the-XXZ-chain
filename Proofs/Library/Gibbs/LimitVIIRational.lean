import AnnalsGibbs.LimitVIIPhysical

/-! The paper's rational limit, with real t, trigonometric arguments
tu and it, and fixed physical fields. The transfer matrices here do
not include the extra scalar in the cleared open TQ relation. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

theorem per_rescale (M : ℕ) (l : List (Fin L)) {t : ℝ} (ht : t ≠ 0) (φ : ℝ) (u : ℂ) :
    periodicTransfer M l (I*t) 1 φ u =
      ((t:ℂ)⁻¹)^l.length • periodicTransfer M l I t φ ((t:ℂ)*u) := by
  have ht' := ofReal_ne_zero.mpr ht
  simp only [periodicTransfer,ofReal_one,mul_one,per_scale (mul_ne_zero I_ne_zero ht'),
    per_scale I_ne_zero,mul_inv,mul_pow,smul_smul,mul_assoc]
  rw [mul_comm (t:ℂ) I,mul_comm (((t:ℂ)⁻¹)^l.length)]

theorem ratio_rescale {t : ℝ} (ht : t ≠ 0) (g : ℝ) :
    ratio (I*t) 1 g * (I*(t:ℂ))⁻¹ = ratio I t g * I⁻¹ := by
  have ht' := ofReal_ne_zero.mpr ht
  simp only [ratio,ofReal_one,mul_one,s_ne (mul_ne_zero I_ne_zero ht'),s_ne I_ne_zero,
    mul_assoc,mul_comm (t:ℂ) I,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem op_rescale (M : ℕ) (l : List (Fin L)) {t : ℝ} (ht : t ≠ 0) (g h : ℝ) (u : ℂ) :
    openTransfer M l (I*t) 1 g h u =
      ((t:ℂ)⁻¹)^(2*l.length) • openTransfer M l I t g h ((t:ℂ)*u) := by
  have ht' := ofReal_ne_zero.mpr ht
  simp only [openTransfer,ofReal_one,mul_one,op_scale (mul_ne_zero I_ne_zero ht'),
    op_scale I_ne_zero,ratio_rescale ht]
  simp only [mul_inv,mul_pow,smul_smul,mul_assoc]
  rw [mul_comm (t:ℂ) I,mul_comm (((t:ℂ)⁻¹)^(2*l.length))]

theorem open_analytic (l : List (Fin L)) (a g h : ℝ) {x : ℂ} (hn : s x (I*a) ≠ 0)
    (u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun z => openTransfer M l z a g h u i j) x := by
  have hb (r : ℝ) (v : ℂ) :
      AnalyticAt ℂ (fun z => b z (ratio z a r) v) x :=
    (c_analytic x v).add ((analyticAt_const.div (s_analytic x (I*a)) hn).mul (s_analytic x v))
  have hr (l : List (Fin L)) (d e : Bool) (k n : Word L) :
      AnalyticAt ℂ (fun z => row l z (I*a) u d e k n) x :=
    row_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _)
      (s_analytic _ _) l d e k n
  have hm (d e : Bool) : AnalyticAt ℂ (fun z =>
      (row l z (I*a) u d e * row l.reverse z (I*a) u e d) i.val j.val) x := by
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (hr l d e i.val k).mul (hr l.reverse e d k j.val)
  have hd (d : Bool) :
      AnalyticAt ℂ (fun z => diag l z (I*a) (ratio z a h) u d i.val j.val) x :=
    ((hb h u).mul (hm d false)).add ((hb h (-u)).mul (hm d true))
  exact ((hb g (u+I*a)).mul (hd false)).add ((hb g (-u-I*a)).mul (hd true))

theorem to_zero : Tendsto (fun t : ℝ => I * (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => I * (t:ℂ)) := by fun_prop
  simpa using h.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := ({0} : Set ℝ)ᶜ))

theorem matrix_cont {J : Type} {f : ℂ → Matrix J J ℂ}
    (h : ∀ i j, ContinuousAt (fun z => f z i j) 0) : ContinuousAt f 0 :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => h i j

theorem periodic_cont (M : ℕ) (l : List (Fin L)) (η w u : ℂ) :
    ContinuousAt (fun z => per M l z η w u) 0 :=
  matrix_cont (f := fun z => per M l z η w u) fun i j =>
    (per_z (M := M) l η w 0 u i j).continuousAt

theorem periodic_limit (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (φ : ℝ) (u : ℂ) :
    Tendsto (fun t : ℝ => ((t:ℂ)⁻¹)^L • periodicTransfer M l I t φ ((t:ℂ)*u))
      (𝓝[≠] 0) (𝓝 (periodicTransfer M l 0 1 φ u)) := by
  have hc : ContinuousAt (fun z => periodicTransfer M l z 1 φ u) 0 := by
    unfold periodicTransfer
    exact periodic_cont M l _ _ u
  refine (hc.tendsto.comp to_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,per_rescale M l ht,length_sites hl hall]

theorem open_limit (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (g h : ℝ) (u : ℂ) :
    Tendsto (fun t : ℝ => ((t:ℂ)⁻¹)^(2*L) • openTransfer M l I t g h ((t:ℂ)*u))
      (𝓝[≠] 0) (𝓝 (openTransfer M l 0 1 g h u)) := by
  have hn : s 0 (I*(↑(1:ℝ):ℂ)) ≠ 0 := by simp [s_zero]
  have hc : ContinuousAt (fun z => openTransfer M l z 1 g h u) 0 :=
    matrix_cont (f := fun z => openTransfer M l z 1 g h u)
      fun i j => (open_analytic l 1 g h hn u i j).continuousAt
  refine (hc.tendsto.comp to_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,op_rescale M l ht,length_sites hl hall]

#print axioms per_rescale
#print axioms ratio_rescale
#print axioms op_rescale
#print axioms open_analytic
#print axioms to_zero
#print axioms matrix_cont
#print axioms periodic_cont
#print axioms periodic_limit
#print axioms open_limit
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
