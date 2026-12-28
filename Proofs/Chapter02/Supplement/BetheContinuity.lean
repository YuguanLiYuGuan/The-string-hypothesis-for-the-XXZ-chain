import ProofPassTQ

/-! Annals 2ceadfc, 02_spectrum.tex:28–88.
Generalize the zero-shift limits of ProofPassTQMatrix and ProofPassTQ.
The reflected row approaches −ξ, and both shifts enter the open-chain bulk.
The scalar limits s_tendsto through ratio_tendsto are reused unchanged. -/

noncomputable section
namespace XXZ.Annals55.BetheFrame.Inhomogeneous
open Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {L : ℕ} {z u η p : ℂ} {Z U H P : ℕ → ℂ} {t b d : ℝ}
  {T B D : ℕ → ℝ} {Θ : ℕ → Fin L → ℂ} {ξ : Fin L → ℂ}

private theorem site_tendsto (hz : Tendsto Z atTop (𝓝 z)) (he : Tendsto H atTop (𝓝 η))
    (hu : Tendsto U atTop (𝓝 u)) (i : Fin L) (a c : Bool) (r t : Finset (Fin L)) :
    Tendsto (fun n => Limit.site i (Z n) (H n) (U n) a c r t) atTop
      (𝓝 (Limit.site i z η u a c r t)) := by
  cases a <;> cases c <;>
    simp only [Limit.site,Block.full,Matrix.of_apply,Bool.false_eq_true,
      ite_false,ite_true,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply]
  · by_cases hrt : r = t
    · by_cases hi : i ∈ r
      · simp only [ite_eq_left hrt,ite_eq_left hi]
        exact s_tendsto hz hu
      · simp only [ite_eq_left hrt,ite_eq_right hi]
        exact s_tendsto hz (hu.add he)
    · simp only [ite_eq_right hrt]
      exact tendsto_const_nhds
  · exact (s_tendsto hz he).mul tendsto_const_nhds
  · exact (s_tendsto hz he).mul tendsto_const_nhds
  · by_cases hrt : r = t
    · by_cases hi : i ∈ r
      · simp only [ite_eq_left hrt,ite_eq_left hi]
        exact s_tendsto hz (hu.add he)
      · simp only [ite_eq_left hrt,ite_eq_right hi]
        exact s_tendsto hz hu
    · simp only [ite_eq_right hrt]
      exact tendsto_const_nhds

open SiteAdjoint.Scale (row diag)

private theorem row_tendsto (l : List (Fin L)) (hz : Tendsto Z atTop (𝓝 z))
    (he : Tendsto H atTop (𝓝 η)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (u : ℂ) (a c : Bool) (r t : Finset (Fin L)) :
    Tendsto (fun n => row l (Z n) (H n) (Θ n) u a c r t) atTop (𝓝 (row l z η ξ u a c r t)) := by
  induction l generalizing a r with
  | nil => exact tendsto_const_nhds
  | cons i l ih =>
    have hcons (x e : ℂ) (θ : Fin L → ℂ) :
        row (i::l) x e θ u = Limit.site i x e (u-θ i) * row l x e θ u := by simp [row]
    simp only [hcons,Matrix.mul_apply,Matrix.sum_apply]
    apply tendsto_finsetSum
    intro j _
    apply tendsto_finsetSum
    intro k _
    exact (site_tendsto hz he (tendsto_const_nhds.sub (tendsto_pi_nhds.mp hθ i)) i a j r k).mul
      (ih j k)

private theorem diag_tendsto (l : List (Fin L)) (hz : Tendsto Z atTop (𝓝 z))
    (he : Tendsto H atTop (𝓝 η)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (hp : Tendsto P atTop (𝓝 p)) (u : ℂ) (a : Bool) (r t : Finset (Fin L)) :
    Tendsto (fun n => diag l (Z n) (H n) (Θ n) (P n) u a r t) atTop
      (𝓝 (diag l z η ξ p u a r t)) := by
  have hθ' : Tendsto (fun n => -Θ n) atTop (𝓝 (-ξ)) := hθ.neg
  have h (c : Bool) : Tendsto (fun n => (row l (Z n) (H n) (Θ n) u a c *
      row l.reverse (Z n) (H n) (-Θ n) u c a) r t) atTop
      (𝓝 ((row l z η ξ u a c * row l.reverse z η (-ξ) u c a) r t)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ =>
      (row_tendsto l hz he hθ u a c r k).mul (row_tendsto l.reverse hz he hθ' u c a k t)
  simp only [diag,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((boundary_tendsto hz hp tendsto_const_nhds).mul (h false)).add
    ((boundary_tendsto hz hp tendsto_const_nhds).mul (h true))

theorem transfer_entry_tendsto (per : Bool) (M : ℕ) (l : List (Fin L))
    (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hn : Limit.s z (I*t) ≠ 0) (u : ℂ) (i j : Sector L M) :
    Tendsto (fun n => transfer per M l (Z n) (Θ n) (T n) (B n) (D n) u i j) atTop
      (𝓝 (transfer per M l z ξ t b d u i j)) := by
  have he := eta_tendsto ht
  cases per
  · have hp := ratio_tendsto hz ht hb hn
    have hq := ratio_tendsto hz ht hd hn
    exact ((boundary_tendsto hz hp (tendsto_const_nhds.add he)).mul
      (diag_tendsto l hz he hθ hq u false i.val j.val)).add
        ((boundary_tendsto hz hp (tendsto_const_nhds.sub he)).mul
          (diag_tendsto l hz he hθ hq u true i.val j.val))
  · exact (row_tendsto l hz he hθ u false false i.val j.val).add
      ((twist_tendsto hb).mul (row_tendsto l hz he hθ u true true i.val j.val))

private theorem sites_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => sites (Z n) (Θ n) (U n)) atTop (𝓝 (sites z ξ u)) :=
  tendsto_finsetProd _ fun i _ => s_tendsto hz (hu.sub (tendsto_pi_nhds.mp hθ i))

private theorem bulk_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => bulk (Z n) (Θ n) (U n)) atTop (𝓝 (bulk z ξ u)) :=
  tendsto_finsetProd _ fun i _ =>
    (s_tendsto hz (hu.sub (tendsto_pi_nhds.mp hθ i))).mul
      (s_tendsto hz (hu.add (tendsto_pi_nhds.mp hθ i)))

theorem TQ_limit (per : Bool) (M : ℕ)
    {C : ℕ → Fin (M+1) → ℂ} {q : Fin (M+1) → ℂ} {W : ℕ → ℂ → ℂ} {w : ℂ → ℂ}
    (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 ξ))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hn : Limit.s z (I*t) ≠ 0) (hq : Tendsto C atTop (𝓝 q))
    (hw : ∀ u, Tendsto (fun n => W n u) atTop (𝓝 (w u)))
    (hTQ : ∀ n, (equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)).TQ
      ((equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)).eval (C n))) :
    (equation per M z ξ t b d w).TQ
      ((equation per M z ξ t b d w).eval q) := by
  let F := fun n => equation per M (Z n) (Θ n) (T n) (B n) (D n) (W n)
  let E := equation per M z ξ t b d w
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

#print axioms transfer_entry_tendsto
#print axioms TQ_limit
end XXZ.Annals55.BetheFrame.Inhomogeneous
end
