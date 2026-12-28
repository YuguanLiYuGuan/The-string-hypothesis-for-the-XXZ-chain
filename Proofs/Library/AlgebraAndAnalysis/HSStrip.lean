import XXZ.Paper93BHSAxis
import XXZ.Paper93BHSScalar
import XXZ.Paper93BHOuter
import XXZ.PhaseFourGAngleLogDistance

/-! Uniform strip bound for the ordered complex sites. Each pivot
can be paid for by the same factor |Re η|⁻¹ off the imaginary axis.
The two semicircles then remove this factor from the estimate. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS
open Step33 Step37 Step37.FcWronskian Step61.Site Step65.Det Step65.Station

variable {n : ℕ} {z : ℂ} {P : Formula n} {θ : FcSite n}

theorem off_axis_budget (hn : 0 < n) (hz : |z.re| ≤ 1/2) (h : z.re ≠ 0) :
    Node.Budget n (Real.exp (100*n) / |z.re|) ∧
    ∀ j : ℕ, j < n → 1 ≤ ‖2*sinh ((n-j:ℕ)*z)‖ * (Real.exp (100*n) / |z.re|) := by
  have he := Node.budget hn
  have hp := abs_pos.mpr h
  have hu : Real.exp (100*n) ≤ Real.exp (100*n) / |z.re| :=
    le_div_self (Real.exp_pos _).le hp (by linarith)
  refine ⟨⟨he.size.trans hu,he.count.trans hu,he.circle.trans hu,he.inverse.trans hu,
    he.dimension.trans hu⟩,?_⟩
  intro j hj
  have hl := Step70.Angles.sinh_norm_ge ((n-j:ℕ)*z)
  rw [mul_re,natCast_re,natCast_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg
    (Nat.cast_nonneg (α:=ℝ) (n-j))] at hl
  have hk : (1:ℝ) ≤ ↑(n-j:ℕ) := by exact_mod_cast (show 1 ≤ n-j by omega)
  have ht := (le_mul_of_one_le_left hp.le hk).trans hl
  rw [norm_mul,norm_ofNat,←mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact (show |z.re| ≤ 2*‖sinh ((n-j:ℕ)*z)‖ by linarith).trans
    (le_mul_of_one_le_right (by positivity) he.one)

theorem entry_strip (hn : 0 < n) (hP : UnscaledRead P)
    (he : ∀ z, Pivots n z → ∀ θ, Eligible P z θ)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Fin n) (s t : Word n)
    (hz : |z.re| ≤ 1/(256*n)) :
    ‖first P θ j z s t‖ ≤ Real.exp (271*n) := by
  refine scalar_strip (f:=fun w => first P θ j w s t) hn ?_
    (fun _ hi => (first_axis hn hP hi hθ j).2.1 s t) ?_ hz
  · intro w
    by_cases hw : w.re = 0
    · exact (analytic_entry (first_axis hn hP hw hθ j).1 s t).differentiableAt
    exact (fill_regular
      (analytic_entry ((he w (off_axis n hw) θ).2 (.inl j)) s t)).differentiableAt
  intro w hv hw
  obtain ⟨hb,hp⟩ := off_axis_budget hn hv hw
  have hE := he w (off_axis n hw) θ
  rw [first_eq hE]
  exact H.site_Qcoarse hb hθ hv hp hP hE j s t

theorem op_strip (hn : 0 < n) (hP : UnscaledRead P)
    (he : ∀ z, Pivots n z → ∀ θ, Eligible P z θ)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Fin n)
    (hz : |z.re| ≤ 1/(256*n)) :
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (first P θ j z)‖ ≤ Real.exp (279*n) := by
  have hb := fun s t => entry_strip hn hP he hθ j s t hz
  refine (op_le (by positivity) hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (dim_exp n) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

/-- Appendix A.1, strip holomorphy and operator norm. One and the same
formula and its entrywise punctured limits work for every site list. -/
theorem strip_Q (hn : 0 < n) :
    ∃ P : Formula n, UnscaledRead P ∧
      (∀ z, Pivots n z → ∀ θ, Eligible P z θ) ∧
      ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) → ∀ j : Fin n,
        AnalyticOnNhd ℂ (first P θ j) Set.univ ∧
        (∀ z, Eligible P z θ → first P θ j z = recovered P (z,θ) (.inl j)) ∧
        (∀ z, (fun w => recovered P (w,θ) (.inl j)) =ᶠ[𝓝[≠] z] first P θ j) ∧
        (∀ z : ℂ, |z.re| ≤ 1/(256*n) →
          ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (first P θ j z)‖ ≤ Real.exp (279*n)) := by
  obtain ⟨P,hP,he,ha⟩ := actual hn
  refine ⟨P,hP,he,?_⟩
  intro θ hθ j
  exact ⟨(ha θ hθ j).1,(ha θ hθ j).2.1,first_germ P θ j,fun _ hz =>
    op_strip hn hP he hθ j hz⟩

end XXZ.Paper93B.HS
end
