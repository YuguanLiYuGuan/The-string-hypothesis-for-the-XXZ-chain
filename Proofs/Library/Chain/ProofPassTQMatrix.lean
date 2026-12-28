import ProofBetheFrameDefs

/-! Joint continuity of the shifted matrix in the scale, shifts,
angle, and fields, including scale zero. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {L : ℕ} {z u η p : ℂ} {Z U H P : ℕ → ℂ} {t b d : ℝ}
  {T B D : ℕ → ℝ} {Θ : ℕ → Fin L → ℂ}

private theorem s_prod (z u : ℂ) : Limit.s z u = u * Limit.s (z*u) 1 := by
  by_cases hz : z = 0
  · simp [hz,Limit.s_zero]
  by_cases hu : u = 0
  · simp [hu,Limit.s_ne hz]
  rw [Limit.s_ne hz,Limit.s_ne (mul_ne_zero hz hu),mul_one,mul_inv_rev,
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ hu,one_mul]

theorem s_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => Limit.s (Z n) (U n)) atTop (𝓝 (Limit.s z u)) := by
  rw [show (fun n => Limit.s (Z n) (U n)) = (fun n => U n * Limit.s (Z n * U n) 1) by
    funext n; exact s_prod _ _,s_prod z u]
  exact hu.mul ((Limit.s_analytic (z*u) 1).continuousAt.tendsto.comp (hz.mul hu))

theorem c_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => Limit.c (Z n) (U n)) atTop (𝓝 (Limit.c z u)) :=
  (Complex.continuous_cosh.tendsto _).comp (hz.mul hu)

theorem boundary_tendsto (hz : Tendsto Z atTop (𝓝 z)) (hp : Tendsto P atTop (𝓝 p))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => Limit.b (Z n) (P n) (U n)) atTop (𝓝 (Limit.b z p u)) :=
  (c_tendsto hz hu).add (hp.mul (s_tendsto hz hu))

theorem eta_tendsto (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n => I * (T n : ℂ)) atTop (𝓝 (I*t)) :=
  tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto t).comp ht)

theorem twist_tendsto (hb : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => Q.twist (B n)) atTop (𝓝 (Q.twist b)) := by
  have h : Continuous Q.twist :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact (h.tendsto _).comp hb

theorem ratio_tendsto (hz : Tendsto Z atTop (𝓝 z)) (ht : Tendsto T atTop (𝓝 t))
    (hb : Tendsto B atTop (𝓝 b)) (hn : Limit.s z (I*t) ≠ 0) :
    Tendsto (fun n => Limit.ratio (Z n) (T n) (B n)) atTop (𝓝 (Limit.ratio z t b)) :=
  (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto b).comp hb)).neg.div
    (s_tendsto hz (eta_tendsto ht)) hn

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
    (he : Tendsto H atTop (𝓝 η)) (hθ : Tendsto Θ atTop (𝓝 0))
    (u : ℂ) (a c : Bool) (r t : Finset (Fin L)) :
    Tendsto (fun n => row l (Z n) (H n) (Θ n) u a c r t) atTop (𝓝 (row l z η 0 u a c r t)) := by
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
    (he : Tendsto H atTop (𝓝 η)) (hθ : Tendsto Θ atTop (𝓝 0))
    (hp : Tendsto P atTop (𝓝 p)) (u : ℂ) (a : Bool) (r t : Finset (Fin L)) :
    Tendsto (fun n => diag l (Z n) (H n) (Θ n) (P n) u a r t) atTop
      (𝓝 (diag l z η 0 p u a r t)) := by
  have hθ' : Tendsto (fun n => -Θ n) atTop (𝓝 0) := by simpa using hθ.neg
  have h (c : Bool) : Tendsto (fun n => (row l (Z n) (H n) (Θ n) u a c *
      row l.reverse (Z n) (H n) (-Θ n) u c a) r t) atTop
      (𝓝 ((row l z η 0 u a c * row l.reverse z η 0 u c a) r t)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ =>
      (row_tendsto l hz he hθ u a c r k).mul (row_tendsto l.reverse hz he hθ' u c a k t)
  simp only [diag,neg_zero,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((boundary_tendsto hz hp tendsto_const_nhds).mul (h false)).add
    ((boundary_tendsto hz hp tendsto_const_nhds).mul (h true))

theorem transfer_entry_tendsto (per : Bool) (M : ℕ) (l : List (Fin L))
    (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 0))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hn : Limit.s z (I*t) ≠ 0) (u : ℂ) (i j : Sector L M) :
    Tendsto (fun n => transfer per M l (Z n) (Θ n) (T n) (B n) (D n) u i j) atTop
      (𝓝 (transfer per M l z 0 t b d u i j)) := by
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

theorem transfer_tendsto (per : Bool) (M : ℕ) (l : List (Fin L))
    (hz : Tendsto Z atTop (𝓝 z)) (hθ : Tendsto Θ atTop (𝓝 0))
    (ht : Tendsto T atTop (𝓝 t)) (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hn : Limit.s z (I*t) ≠ 0) (u : ℂ) :
    Tendsto (fun n => transfer per M l (Z n) (Θ n) (T n) (B n) (D n) u) atTop
      (𝓝 (transfer per M l z 0 t b d u)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    transfer_entry_tendsto per M l hz hθ ht hb hd hn u i j

#print axioms s_tendsto
#print axioms transfer_entry_tendsto
#print axioms transfer_tendsto
end XXZ.Annals55.BetheFrame
end
