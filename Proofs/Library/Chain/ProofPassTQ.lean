import ProofPassTQMatrix

/-! Pass to the limit with moving spectral arguments in all three
evaluations of the Q function. The eigenvalue is only evaluated at u. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {L : ℕ} {z u η p : ℂ} {Z U H P : ℕ → ℂ} {t b d : ℝ}
  {T B D : ℕ → ℝ} {Θ : ℕ → Fin L → ℂ}

private theorem sites_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 0))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => sites (Z n) (Θ n) (U n)) atTop (𝓝 (sites z (0 : Fin L → ℂ) u)) :=
  tendsto_finsetProd _ fun i _ => s_tendsto hz (hu.sub (tendsto_pi_nhds.mp hθ i))

private theorem bulk_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 0))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => bulk (Z n) (Θ n) (U n)) atTop (𝓝 (bulk z (0 : Fin L → ℂ) u)) :=
  tendsto_finsetProd _ fun i _ =>
    (s_tendsto hz (hu.sub (tendsto_pi_nhds.mp hθ i))).mul
      (s_tendsto hz (hu.add (tendsto_pi_nhds.mp hθ i)))

theorem TQ_limit (per : Bool) (M : ℕ)
    {C : ℕ → Fin (M+1) → ℂ} {q : Fin (M+1) → ℂ} {W : ℕ → ℂ → ℂ} {w : ℂ → ℂ}
    (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 0))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hn : Limit.s z (I*t) ≠ 0) (hq : Tendsto C atTop (𝓝 q))
    (hw : ∀ u, Tendsto (fun n => W n u) atTop (𝓝 (w u)))
    (hTQ : ∀ n, (equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)).TQ
      ((equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)).eval (C n))) :
    (equation per M z (0 : Fin L → ℂ) t b d w).TQ
      ((equation per M z (0 : Fin L → ℂ) t b d w).eval q) := by
  let F := fun n => equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)
  let E := equation per M z (0 : Fin L → ℂ) t b d w
  have he := eta_tendsto ht
  have hη : Tendsto (fun n => (F n).η) atTop (𝓝 E.η) := by cases per <;> exact he
  have hv {V : ℕ → ℂ} {v : ℂ} (h : Tendsto V atTop (𝓝 v)) :
      Tendsto (fun n => (F n).eval (C n) (V n)) atTop (𝓝 (E.eval q v)) := by
    simp only [Q.Equation.eval,dotProduct]
    apply tendsto_finsetSum
    intro j _
    have hs := s_tendsto hz (h.div_const 2)
    cases per
    · exact ((hs.pow 2).pow j.val).mul (tendsto_pi_nhds.mp hq j)
    · exact ((hs.pow j.val).mul ((c_tendsto hz (h.div_const 2)).pow (M-j.val))).mul
        (tendsto_pi_nhds.mp hq j)
  have hp := ratio_tendsto hz ht hb hn
  have hr := ratio_tendsto hz ht hd hn
  intro u
  have hτ : Tendsto (fun n => (F n).τ u) atTop (𝓝 (E.τ u)) := by
    cases per
    · exact (s_tendsto hz (tendsto_const_nhds.add he)).mul (hw u)
    · exact hw u
  have ha : Tendsto (fun n => (F n).a u) atTop (𝓝 (E.a u)) := by
    cases per
    · exact ((s_tendsto hz (tendsto_const_nhds.add (tendsto_const_nhds.mul he))).mul
        ((boundary_tendsto hz hp tendsto_const_nhds).mul
          (boundary_tendsto hz hr tendsto_const_nhds))).mul
            (bulk_tendsto hz hθ (tendsto_const_nhds.add he))
    · exact sites_tendsto hz hθ (tendsto_const_nhds.add he)
  have hd' : Tendsto (fun n => (F n).d u) atTop (𝓝 (E.d u)) := by
    cases per
    · exact ((s_tendsto hz tendsto_const_nhds).mul
        ((boundary_tendsto hz hp (tendsto_const_nhds.sub he)).mul
          (boundary_tendsto hz hr (tendsto_const_nhds.sub he)))).mul
            (bulk_tendsto hz hθ tendsto_const_nhds)
    · exact (twist_tendsto hb).mul (sites_tendsto hz hθ tendsto_const_nhds)
  have h₂ : Tendsto (fun _ : ℕ => 2*u) atTop (𝓝 (2*u)) := tendsto_const_nhds
  have h₃ : Tendsto (fun _ : ℕ => (3:ℂ)) atTop (𝓝 3) := tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (hτ.mul (hv (h₂.add hη)))
    ((ha.mul (hv (h₂.sub hη))).add (hd'.mul (hv (h₂.add (h₃.mul hη)))))
    (Eventually.of_forall fun n => hTQ n u)

#print axioms TQ_limit
end XXZ.Annals55.BetheFrame
end
