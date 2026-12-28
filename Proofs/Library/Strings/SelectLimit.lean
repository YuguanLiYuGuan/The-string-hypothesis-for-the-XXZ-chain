import StringsIX.SelectAngle

/-! Fix t before passing to the limit in the boundary parameter.
Normalize the real representatives of Q by the sup norm of their
coefficients. The normalization prevents the zero solution in a limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {per : Bool} {L M : ℕ} {t b d : ℝ}

theorem independent (per : Bool) (L M : ℕ) (t b d : ℝ) (τ : ℂ → ℂ)
    (q : Fin (M+1) → ℂ) (he : (equation per L M t b d τ).eval q = 0) : q = 0 := by
  cases per
  · exact (Q.hyperbolic t).open_indep L M τ b d q he
  · exact (Q.hyperbolic t).periodic_indep L M τ (Q.twist b) q he

def normalize (c : Fin (M+1) → ℂ) := (‖c‖:ℂ)⁻¹ • c

theorem normalized_solution {E : Q.Equation (Fin (M+1))} {c : Fin (M+1) → ℂ}
    (h : E.RealSolution c) :
    E.RealSolution (normalize c) ∧ ‖normalize c‖ = 1 := by
  have hc : c ≠ 0 := by
    intro he
    apply h.1
    funext w
    simp [Q.Equation.eval,he]
  have hn := norm_ne_zero_iff.mpr hc
  have hne : (‖c‖:ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hn)
  have he (w : ℂ) : E.eval (normalize c) w = (‖c‖:ℂ)⁻¹ * E.eval c w := by
    rw [Q.Equation.eval,normalize,dotProduct_smul,smul_eq_mul,Q.Equation.eval]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro hz
    apply h.1
    funext w
    exact (mul_eq_zero.mp ((he w).symm.trans (congrFun hz w))).resolve_left hne
  · intro u
    rw [he,he,he,mul_left_comm (E.τ u),h.2.1]
    ring
  · intro w
    rw [he,he,h.2.2,map_mul,map_inv₀,conj_ofReal]
  · rw [normalize,norm_smul,norm_inv,norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]

theorem solution_limit {p : ℕ → ℝ} {g : ℕ → ℂ → ℂ} {c : ℕ → Fin (M+1) → ℂ}
    {f : ℂ → ℂ} {q : Fin (M+1) → ℂ}
    (hp : Tendsto p atTop (𝓝 b)) (hg : ∀ u, Tendsto (fun n => g n u) atTop (𝓝 (f u)))
    (hc : Tendsto c atTop (𝓝 q)) (hqn : q ≠ 0)
    (h : ∀ n, (equation per L M t (p n) d (g n)).RealSolution (c n)) :
    (equation per L M t b d f).RealSolution q := by
  let D := fun n => equation per L M t (p n) d (g n)
  let E := equation per L M t b d f
  have he (w : ℂ) : Tendsto (fun n => (D n).eval (c n) w) atTop (𝓝 (E.eval q w)) := by
    simp only [Q.Equation.eval,dotProduct]
    apply tendsto_finsetSum
    intro j _
    cases per <;> exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp hc j)
  refine ⟨fun hz => hqn (independent _ _ _ _ _ _ _ _ hz),?_,?_⟩
  · intro u
    have ht : Tendsto (fun n => (D n).τ u) atTop (𝓝 (E.τ u)) := by
      cases per
      · exact tendsto_const_nhds.mul (hg u)
      · exact hg u
    have hend (z : ℂ) : Continuous (fun x => Q.ends sinh cosh (I*t) x d z) := by
      unfold Q.ends Q.boundary
      exact (continuous_const.sub (((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const).div_const _)).mul continuous_const
    have ha : Continuous (fun x => (equation per L M t x d f).a u) := by
      cases per
      · exact (continuous_const.mul (hend u)).mul continuous_const
      · exact continuous_const
    have hd : Continuous (fun x => (equation per L M t x d f).d u) := by
      cases per
      · exact (continuous_const.mul (hend (-u-I*t))).mul continuous_const
      · have hz : Continuous Q.twist := Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)
        exact hz.mul continuous_const
    have ha' : Tendsto (fun n => (D n).a u) atTop (𝓝 (E.a u)) := by
      cases per <;> exact (ha.tendsto b).comp hp
    have hd' : Tendsto (fun n => (D n).d u) atTop (𝓝 (E.d u)) := by
      cases per <;> exact (hd.tendsto b).comp hp
    refine tendsto_nhds_unique_of_eventuallyEq (ht.mul (he (2*u+E.η)))
      ((ha'.mul (he (2*u-E.η))).add (hd'.mul (he (2*u+3*E.η)))) ?_
    exact Eventually.of_forall fun n => by cases per <;> exact (h n).2.1 u
  · intro w
    exact tendsto_nhds_unique_of_eventuallyEq (he (conj w))
      ((Complex.continuous_conj.tendsto _).comp (he w))
      (Eventually.of_forall fun n => (h n).2.2 w)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.independent
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.normalized_solution
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.solution_limit
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
