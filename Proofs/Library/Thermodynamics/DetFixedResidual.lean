import XXZ.PhaseFourDetFixedChart
import XXZ.PhaseFourDetShiftCoordinates

/-! Step68_jacobian, §§1–2. A moving monic divisor contributes
the derivative of the divisor times the quotient. -/
noncomputable section
open Polynomial Finset Complex Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Rational
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Nodes Det.Isotropic.Shift
variable {M : ℕ} {P Q : ℂ → ℂ[X]} {U V : ℂ[X]}

theorem mod_slope (hp : Family P 0) (hq : Family Q 0) (hm : ∀ t, (Q t).IsMonicOfDegree M)
    (hu : Slope P U) (hv : Slope Q V) :
    Slope (fun t => P t %ₘ Q t) ((U - V * (P 0 /ₘ Q 0)) %ₘ Q 0) := by
  obtain ⟨r,hr,he⟩ := (family_mod hq hp hm).slope
  obtain ⟨q,hd,_⟩ := (family_div hq hp hm).slope
  have hf := hr.add (hv.poly hd)
  simp only [modByMonic_add_div] at hf
  have hs : r.degree < (Q 0).degree := by
    rw [degree_eq_natDegree (hm 0).2.ne_zero,(hm 0).1,degree_lt_iff_coeff_zero]
    intro i hi
    have hh (t : ℂ) : (P t %ₘ Q t).coeff i=0 := by
      have h := degree_modByMonic_lt (P t) (hm t).2
      rw [degree_eq_natDegree (hm t).2.ne_zero,(hm t).1] at h
      exact (degree_lt_iff_coeff_zero _ _).mp h i hi
    exact (he i).unique (by simp only [hh];exact hasDerivAt_const _ _)
  have ha : r+Q 0*q=U-V*(P 0 /ₘ Q 0) := by rw [hu.unique hf];ring
  rw [(div_modByMonic_unique q r (hm 0).2 ⟨ha,hs⟩).2]
  exact hr

theorem mod_vanishing (hp : Family P 0) (hq : Family Q 0) (hm : ∀ t, (Q t).IsMonicOfDegree M)
    (hu : Slope P U) (hz : P 0=0) :
    Slope (fun t => P t %ₘ Q t) (U %ₘ Q 0) := by
  obtain ⟨_,hv,_⟩ := hq.slope
  simpa only [hz,zero_divByMonic,mul_zero,sub_zero] using mod_slope hp hq hm hu hv

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {A B : E → ℂ[X]} {η : ℂ}

set_option maxHeartbeats 500000 in
theorem w_family (hp : Family A x) (hq : Family B x) (hs : sinh η ≠ 0) :
    Family (fun z => W η (A z) (B z)) x := by
  obtain ⟨m,hm⟩ := hp.bounded
  obtain ⟨n,hn⟩ := hq.bounded
  let p := fun z => W η (A z) (B z)
  have hb (z : E) : (p z).natDegree ≤ m+n :=
    (W_le hs _ _).trans (Nat.add_le_add (hm z) (hn z))
  refine ⟨⟨_,hb⟩,fun i => ?_⟩
  let a (j : Fin (m+n+1)) := s (Step61.Chart.node j.val)
  have ha : Function.Injective a := Step61.Chart.nodes.comp Fin.val_injective
  have hh (z : E) : p z=Lagrange.interpolate univ a (fun j => (p z).eval (a j)) := by
    apply Lagrange.eq_interpolate ha.injOn
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (hb z)
  have he (z : E) : (p z).coeff i = ∑ j, (p z).eval (a j) *
      (Lagrange.basis univ a j).coeff i := by
    conv_lhs => rw [hh z]
    simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
  change AnalyticAt ℂ (fun z => (p z).coeff i) x
  simp only [he]
  exact univ.analyticAt_fun_sum (fun j _ =>
    (Family.W_at (η:=fun _ => η) hp hq analyticAt_const hs (Step61.Chart.node_pos j.val)).mul analyticAt_const)

def normPoly (η : ℂ) (R : ℂ[X]) := Step61.Limit.prodForm (cosh η) R.natDegree R

theorem norm_monic (η : ℂ) {R : ℂ[X]} (hr : R.IsMonicOfDegree M) :
    (normPoly η R).IsMonicOfDegree (2*M) := by
  obtain ⟨h,d⟩ := Step61.Limit.prod_degree η hr.2 rfl
  exact ⟨d.trans (congrArg (2*·) hr.1),h⟩

theorem norm_family (η : ℂ) (hp : Family A x) (hm : ∀ z, (A z).IsMonicOfDegree M) :
    Family (fun z => normPoly η (A z)) x := by
  apply Family.by_eval ⟨2*M,fun z => (norm_monic η (hm z)).1.le⟩
  intro y
  obtain ⟨u,hu⟩ := sinh_sq_surj 0 y
  have hu' : s u=y := by simpa [s] using hu
  rw [←hu']
  simp only [normPoly,Step61.Limit.prod_eval (argSum_eval u η) (argProd_eval u η) _ rfl]
  exact (hp.value analyticAt_const).mul (hp.value analyticAt_const)

theorem lower_family {u : E → Fin M → ℂ} (h : AnalyticAt ℂ u x) :
    Family (fun z => lower (u z)) x := by
  refine ⟨⟨M,fun z => natDegree_le_of_degree_le (lower_degree _).le⟩,fun i => ?_⟩
  by_cases hi : i<M
  · simp only [lower_coeff,dite_eq_left hi]
    exact analyticAt_pi_iff.mp h _
  simp only [lower_coeff,dite_eq_right hi]
  exact analyticAt_const

end

end XXZ.Step65.Orbits.Rational

end

/-! The reduced equation in step68_jacobian §1. Take the monic
remainder before differentiating. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational
open Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Nodes Det.Isotropic.Shift
variable {M n m k d : ℕ} {η : ℂ}

def E (n M : ℕ) (η : ℂ) (x : Values M 0) : Values M 0 :=
  let R := Step61.Chart.monic (x ∘ Sum.inl)
  let h := lower (x ∘ Sum.inr)
  trim M ((W η h R-X^(2*n)) %ₘ normPoly η R)

def vector (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :=
  (first x.2.1).comp (orbitLambda m d) * rightMap w x.2.2 -
    (companion d x).comp (orbitLambda m d) * leftMap w x.2.2

def select (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) : Values (n-k*m) 0 :=
  Sum.elim x.1 (Step61.Chart.take (n-k*m) (vector w d x %ₘ Step61.Chart.monic x.1))

theorem regular_E (hs : sinh η ≠ 0) (n M : ℕ) (x : Values M 0) :
    AnalyticAt ℂ (E n M η) x := by
  let R := fun y : Values M 0 => Step61.Chart.monic (y ∘ Sum.inl)
  let h := fun y : Values M 0 => lower (y ∘ Sum.inr)
  have hi : AnalyticAt ℂ (@id (Values M 0)) x := analyticAt_id
  have hr : Family R x :=
    Family.monic_at (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hi (Sum.inl i))
  have hh : Family h x :=
    lower_family (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hi (Sum.inr i))
  have hm (y) : (R y).IsMonicOfDegree M := ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hF := family_mod (norm_family η hr hm)
    ((w_family hh hr hs).sub (Family.const (X^(2*n)))) (fun y => norm_monic η (hm y))
  exact analyticAt_pi_iff.mpr fun i => hF.coeff _

theorem regular_select (hm : 0 < m) (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    AnalyticAt ℂ (select w d) x := by
  have h : AnalyticAt ℂ (@id (Param n m k 0)) x := analyticAt_id
  have hp : Family (fun p : Param n m k 0 => first p.2.1) x :=
    Family.first_at (analyticAt_fst.comp analyticAt_snd)
  have hq : Family (fun p : Param n m k 0 => companion d p) x :=
    Family.v0_at h hm (η:=fun _ => angle d m) analyticAt_const rfl
  have he : Family (vector w d) x :=
    ((hp.comp (Family.const _)).mul (Family.right_at w h)).sub
      ((hq.comp (Family.const _)).mul (Family.left_at w h))
  have hr : Family (fun p : Param n m k 0 => Step61.Chart.monic p.1) x :=
    Family.monic_at analyticAt_fst
  have hF := family_mod hr he (fun p =>
    show (Step61.Chart.monic p.1).IsMonicOfDegree (n-k*m) from
      ⟨(monic_degree _).2,(monic_degree _).1⟩)
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact analyticAt_pi_iff.mp analyticAt_fst i
  exact hF.coeff i.val

theorem w_factor (hs : sinh η ≠ 0) (R V : ℂ[X]) :
    W η (R*V) R = normPoly η R * W η V 1 := by
  apply positive_ext
  intro u hu
  apply mul_left_cancel₀ (shifted_ne hs hu)
  rw [eval_mul,W_eval,normPoly,
    Step61.Limit.prod_eval (argSum_eval u η) (argProd_eval u η) _ rfl,
    mul_left_comm _ (_*_) ((W _ _ _).eval _),W_eval]
  simp only [eval_mul,eval_one]
  ring

theorem w_mod (hs : sinh η ≠ 0) (R H : ℂ[X]) :
    W η H R = W η (H %ₘ R) R + normPoly η R * W η (H /ₘ R) 1 := by
  rw [←w_factor hs,←w_add hs,modByMonic_add_div]

end XXZ.Step65.Orbits.Rational
