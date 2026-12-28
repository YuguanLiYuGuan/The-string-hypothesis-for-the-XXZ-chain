import AnnalsGibbs.LimitVIIMatrix

/-! Entrywise holomorphy in the scale or the spectral parameter.
No division by a boundary weight occurs here. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

variable {z u : ℂ → ℂ} {η x : ℂ}

theorem b_analytic (x p u : ℂ) : AnalyticAt ℂ (fun z => b z p u) x :=
  (c_analytic _ _).add (analyticAt_const.mul (s_analytic _ _))

theorem b_spectral (z p u : ℂ) : AnalyticAt ℂ (b z p) u :=
  (spectral_c _ _).add (analyticAt_const.mul (spectral_s _ _))

variable (hu : AnalyticAt ℂ (fun t => s (z t) (u t)) x)
  (ha : AnalyticAt ℂ (fun t => s (z t) (u t+η)) x)
  (he : AnalyticAt ℂ (fun t => s (z t) η) x)
include hu ha he

theorem site_analytic (i : Fin L) (a d : Bool) (v w : Word L) :
    AnalyticAt ℂ (fun t => site i (z t) η (u t) a d v w) x := by
  cases a <;> cases d <;>
    simp only [site,Block.full,Matrix.of_apply,Bool.false_eq_true,ite_false,
      ite_true,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  · split_ifs
    · exact hu
    · exact ha
    · exact analyticAt_const
  · exact he.mul analyticAt_const
  · exact he.mul analyticAt_const
  · split_ifs
    · exact ha
    · exact hu
    · exact analyticAt_const

theorem row_analytic (l : List (Fin L)) (a d : Bool) (v w : Word L) :
    AnalyticAt ℂ (fun t => row l (z t) η (u t) a d v w) x := by
  induction l generalizing a v with
  | nil => simp only [row,List.map_nil,List.prod_nil]; exact analyticAt_const
  | cons i l ih =>
    have hcons (y r : ℂ) : row (i::l) y η r = site i y η r * row l y η r := by simp [row]
    simp only [hcons,Matrix.mul_apply,Matrix.sum_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (site_analytic hu ha he i a j v k).mul (ih j k)

theorem per_analytic (l : List (Fin L)) (w : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => per M l (z t) η w (u t) i j) x :=
  (row_analytic hu ha he l false false i.val j.val).add
    (analyticAt_const.mul (row_analytic hu ha he l true true i.val j.val))

theorem op_analytic {p q : ℂ}
    (hp : AnalyticAt ℂ (fun t => b (z t) p (u t+η)) x)
    (hp' : AnalyticAt ℂ (fun t => b (z t) p (-u t-η)) x)
    (hq : AnalyticAt ℂ (fun t => b (z t) q (u t)) x)
    (hq' : AnalyticAt ℂ (fun t => b (z t) q (-u t)) x)
    (l : List (Fin L)) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => op M l (z t) η p q (u t) i j) x := by
  have hprod (a d : Bool) : AnalyticAt ℂ (fun t =>
      (row l (z t) η (u t) a d * row l.reverse (z t) η (u t) d a) i.val j.val) x := by
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (row_analytic hu ha he l a d i.val k).mul
      (row_analytic hu ha he l.reverse d a k j.val)
  have hd (a : Bool) : AnalyticAt ℂ (fun t => diag l (z t) η q (u t) a i.val j.val) x :=
    (hq.mul (hprod a false)).add (hq'.mul (hprod a true))
  exact (hp.mul (hd false)).add (hp'.mul (hd true))

omit hu ha he in
theorem per_z (l : List (Fin L)) (η w x u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => per M l t η w u i j) x :=
  per_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _)
    (s_analytic _ _) l w i j

omit hu ha he in
theorem op_z (l : List (Fin L)) (η p q x u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => op M l t η p q u i j) x :=
  op_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _)
    (s_analytic _ _) (b_analytic _ _ _) (b_analytic _ _ _) (b_analytic _ _ _)
    (b_analytic _ _ _) l i j

omit hu ha he in
theorem per_u (l : List (Fin L)) (z η w u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => per M l z η w t i j) u :=
  per_analytic (z := fun _ => z) (u := id) (spectral_s _ _)
    ((spectral_s _ _).comp (analyticAt_id.add analyticAt_const)) analyticAt_const l w i j

omit hu ha he in
theorem op_u (l : List (Fin L)) (z η p q u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => op M l z η p q t i j) u :=
  op_analytic (z := fun _ => z) (u := id) (spectral_s _ _)
    ((spectral_s _ _).comp (analyticAt_id.add analyticAt_const)) analyticAt_const
    ((b_spectral _ _ _).comp (analyticAt_id.add analyticAt_const))
    ((b_spectral _ _ _).comp (analyticAt_id.neg.sub analyticAt_const))
    (b_spectral _ _ _) ((b_spectral _ _ _).comp analyticAt_id.neg) l i j

#print axioms b_analytic
#print axioms b_spectral
#print axioms site_analytic
#print axioms row_analytic
#print axioms per_analytic
#print axioms op_analytic
#print axioms per_z
#print axioms op_z
#print axioms per_u
#print axioms op_u
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
