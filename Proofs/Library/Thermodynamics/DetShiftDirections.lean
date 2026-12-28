import XXZ.PhaseFourDetShiftDerivative
import XXZ.PhaseThreeJacMap

/-! Step 60 isotropic §4. Differentiate the full quotient equations
in the directions corresponding to a prescribed remainder and quotient.
Use the same order of the rows as in outputBasis. -/
noncomputable section
open Polynomial Filter Complex Matrix
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step37.FcWronskian Step61.Chart
open Step61.Auxiliary (first eqIndex)
variable {n m : ℕ} {c : ℂ[X]} {z a : ℂ}

def rem (h : m ≤ n) (b : Vec n) : ℂ[X] :=
  input (2*m) 0 fun i => b ⟨i.val,by omega⟩

def quo (h : m ≤ n) (b : Vec n) : ℂ[X] :=
  input (2*(n-m)) 0 fun i => b ⟨i.val+2*m,by omega⟩

theorem remainder_small (h : m ≤ n) (b : Vec n) : (rem h b).degree < ((2*m:ℕ):WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rcases hi.eq_or_lt with e|e
  · rw [←e,rem,input_top]
  exact input_high _ _ _ _ e

theorem quotient_small (h : m ≤ n) (b : Vec n) : (quo h b).degree < ((2*(n-m):ℕ):WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rcases hi.eq_or_lt with e|e
  · rw [←e,quo,input_top]
  exact input_high _ _ _ _ e

theorem rem_coeff (h : m ≤ n) (b : Vec n) (i : ℕ) (hi : i < 2*m) :
    (rem h b).coeff i = b ⟨i,by omega⟩ :=
  input_low _ _ _ ⟨i,hi⟩

theorem quo_coeff (h : m ≤ n) (b : Vec n) (i : ℕ) (hi : i < 2*(n-m)) :
    (quo h b).coeff i = b ⟨i+2*m,by omega⟩ :=
  input_low _ _ _ ⟨i,hi⟩

theorem assemble (h : m ≤ n) (b : Vec n) :
    glue (n+n) (2*m) (rem h b) (quo h b) = b := by
  funext i
  rw [glue]
  split
  · next hi => exact rem_coeff h b i.val hi
  · next hi =>
    rw [quo_coeff (hi:=by omega)]
    exact congrArg b (Fin.ext (by dsimp;omega))

def prescribe (h : m ≤ n) : Vec n →ₗ[ℂ] Domain n m where
  toFun b :=
    (fun i => if hi : 0 < eqIndex i ∧ eqIndex i ≤ 2*m then b ⟨eqIndex i-1,by omega⟩ else 0,
     fun i => b ⟨(finSumFinEquiv i).val+2*m,by have := (finSumFinEquiv i).isLt;omega⟩)
  map_add' b b' := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [Pi.add_apply,Prod.fst_add]
    split <;> simp
  map_smul' d b := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [Pi.smul_apply,Prod.smul_fst,RingHom.id_apply]
    split <;> simp

theorem subtract_degree {P Q : ℂ[X]} {k : ℕ} (hp : P.IsMonicOfDegree k)
    (hq : Q.IsMonicOfDegree k) : (P-Q).degree < k := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [coeff_sub]
  rcases hi.eq_or_lt with rfl|hi
  · rw [((isMonicOfDegree_iff ..).mp hp).2,((isMonicOfDegree_iff ..).mp hq).2,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hi),
    coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt hi),sub_self]

theorem high_degree (hm : m ≤ n) (z : ℂ) (w : Domain n m) :
    (high z w.1 w.2).degree < ((2*(n-m):ℕ):WithBot ℕ) :=
  subtract_degree (Shift.A_monic _ ⟨(Q_leading _ _).2,(Q_leading _ _).1⟩
    (T_degree_lt _ _)) (scaled_monic (aux_monic _ hm) _)

theorem low_degree (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n)) (z : ℂ)
    (w : Domain n m) : (low c z w.1 w.2).degree < ((2*n:ℕ):WithBot ℕ) := by
  have hg : (Shift.G z (first w.1)*aux w.1).IsMonicOfDegree (2*n) := by
    have h := ((Shift.scaled_args z).monic_norm (first_monic w.1)).mul (aux_monic w.1 hm)
    rw [show 2*m+2*(n-m) = 2*n by omega] at h
    exact h
  exact subtract_degree (Shift.monic_add hg
    (Shift.K_degree z hm (Q_leading _ w.2).2.le (p_degree w.1 (Q _ w.2))
      (first_monic w.1).1.le)) hc

variable {w : ℂ → Domain n m} {h : m ≤ n} {b : Vec n}

theorem high_deriv
    (hv : HasDerivAt (fun t => equations c a (z,w t)) (prescribe h b) 0) :
    DPoly (fun t => high z (w t).1 (w t).2) (quo h b) := by
  intro j
  by_cases hj : j < 2*(n-m)
  · let i : Index (n-m) := finSumFinEquiv.symm ⟨j,by omega⟩
    have he : (finSumFinEquiv i).val = j := by simp [i]
    have hh : HasDerivAt (fun t => (equations c a (z,w t)).2) (prescribe h b).2 0 :=
      by
        have hr := (ContinuousLinearMap.snd ℂ (Point n m) (LargePoint (n-m))).hasFDerivAt.comp_hasDerivAt (0:ℂ) hv
        exact hr
    have hd := hasDerivAt_pi.mp hh i
    rw [quo_coeff h b j hj]
    simpa only [equations,highMap,prescribe,LinearMap.coe_mk,AddHom.coe_mk,he] using hd
  have hz (t : ℂ) := (degree_lt_iff_coeff_zero _ _).mp (high_degree h z (w t)) j
    (le_of_not_gt hj)
  simp only [hz,(degree_lt_iff_coeff_zero _ _).mp (quotient_small h b) j (le_of_not_gt hj)]
  exact hasDerivAt_const _ _

theorem low_deriv (hc : c.IsMonicOfDegree (2*n))
    (hv : HasDerivAt (fun t => equations c a (z,w t)) (prescribe h b) 0) :
    DPoly (fun t => low c z (w t).1 (w t).2) (rem h b) := by
  intro j
  by_cases hj : j < 2*n
  · let i : Vars n m := finSumFinEquiv.symm ⟨j+1,by omega⟩
    have he : eqIndex i = j+1 := by simp [i,eqIndex]
    have hh : HasDerivAt (fun t => (equations c a (z,w t)).1) (prescribe h b).1 0 :=
      by
        have hr := (ContinuousLinearMap.fst ℂ (Point n m) (LargePoint (n-m))).hasFDerivAt.comp_hasDerivAt (0:ℂ) hv
        exact hr
    have hd := hasDerivAt_pi.mp hh i
    simp only [equations,Pi.sub_apply,lowMap,he,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,sub_zero] at hd
    have he' : (prescribe h b).1 i = (rem h b).coeff j := by
      by_cases hk : j < 2*m
      · rw [rem_coeff h b j hk]
        simp [prescribe,he,show j+1 ≤ 2*m by omega]
      rw [(degree_lt_iff_coeff_zero _ _).mp (remainder_small h b) j (le_of_not_gt hk)]
      simp [prescribe,he,show ¬j+1 ≤ 2*m by omega]
    rw [←he']
    exact hd
  have hz (t : ℂ) := (degree_lt_iff_coeff_zero _ _).mp (low_degree h hc z (w t)) j
    (le_of_not_gt hj)
  simp only [hz,(degree_lt_iff_coeff_zero _ _).mp (remainder_small h b) j (by omega)]
  exact hasDerivAt_const _ _

end XXZ.Step65.Det.Isotropic.Rational

end

/-! The derivative of the input change (Q,T)=(UV,PV+RU)
is tested on the directions of the preceding file. If the derivatives
of u,V,p,R are zero, the only possible differentiated term in the
small-scale equation is G times the derivative of the monic quotient.
The remainder has smaller degree than G. -/
noncomputable section
open Polynomial Filter Finset Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step61.Chart

def Stationary (P : ℂ → ℂ[X]) : Prop := DPoly P 0
namespace Stationary
variable {P Q : ℂ → ℂ[X]} {s t : ℂ[X]}

theorem const (p : ℂ[X]) : Stationary (fun _ => p) := DPoly.const p

theorem add (hp : Stationary P) (hq : Stationary Q) :
    Stationary (fun y => P y+Q y) := by
  simpa only [Stationary,zero_add] using DPoly.add hp hq

theorem sub (hp : Stationary P) (hq : Stationary Q) :
    Stationary (fun y => P y-Q y) := by
  simpa only [Stationary,sub_self] using DPoly.sub hp hq

theorem mul (hp : Stationary P) (hq : Stationary Q) :
    Stationary (fun y => P y*Q y) := by
  simpa only [Stationary,zero_mul,mul_zero,zero_add] using DPoly.mul hp hq

theorem comp_down (hp : Stationary P) (e : ℂ) :
    Stationary (fun y => (P y).comp (Shift.down e)) := by
  simpa only [Stationary,zero_comp] using DPoly.down hp e

def Both (s t : ℂ[X]) (P : ℂ → ℂ[X]) :=
  Stationary (fun y => (Shift.atRoot s t (P y)).re) ∧
  Stationary (fun y => (Shift.atRoot s t (P y)).im)

theorem Both.add (hp : Both s t P) (hq : Both s t Q) :
    Both s t (fun y => P y+Q y) := by
  simp only [Both,map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  exact ⟨hp.1.add hq.1,hp.2.add hq.2⟩

theorem Both.mul (hp : Both s t P) (hq : Both s t Q) :
    Both s t (fun y => P y*Q y) := by
  simp only [Both,map_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  exact ⟨(hp.1.mul hq.1).add (((const _).mul hp.2).mul hq.2),
    ((hp.1.mul hq.2).add (hp.2.mul hq.1)).add (((const _).mul hp.2).mul hq.2)⟩

theorem both (hp : Stationary P) (hb : ∃ k, ∀ y, (P y).natDegree ≤ k) (s t : ℂ[X]) :
    Both s t P := by
  obtain ⟨n,hn⟩ := hb
  have he : P = fun y => ∑ i ∈ range (n+1), C ((P y).coeff i)*X^i :=
    funext fun y => (P y).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn y))
  have hc (i : ℕ) : Both s t (fun y => C ((P y).coeff i)) := by
    simp only [Both,Shift.atRoot_C]
    refine ⟨?_,const _⟩
    intro j
    by_cases h : j = 0
    · subst j
      simpa only [coeff_C_zero,coeff_zero] using (show DPoly P 0 from hp) i
    simp only [coeff_C_of_ne_zero h,coeff_zero]
    exact hasDerivAt_const _ _
  rw [he]
  suffices ∀ S : Finset ℕ, Both s t (fun y => ∑ i ∈ S, C ((P y).coeff i)*X^i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨const _,const _⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact ((hc i).mul (Q:=fun _ => X^i) ⟨const _,const _⟩).add ih

theorem norm (hp : Stationary P) (hb : ∃ k, ∀ y, (P y).natDegree ≤ k) (s t : ℂ[X]) :
    Stationary (fun y => Shift.norm s t (P y)) := by
  have h := hp.both hb s t
  simp only [Shift.norm,sq]
  exact (((const _).mul (h.2.mul h.2)).add (((const _).mul h.2).mul h.1)).add (h.1.mul h.1)

theorem diff (hp : Stationary P) (hq : Stationary Q)
    (hb : ∃ k, ∀ y, (P y).natDegree ≤ k) (hc : ∃ k, ∀ y, (Q y).natDegree ≤ k)
    (s t : ℂ[X]) : Stationary (fun y => Shift.diff s t (P y) (Q y)) := by
  have h := hp.both hb s t
  have g := hq.both hc s t
  exact (h.2.mul g.1).sub (h.1.mul g.2)

end Stationary

open Step37.FcWronskian
namespace Rational
open Step61.Auxiliary (first)
variable {n m : ℕ} {c : ℂ[X]} {w : ℂ → Domain n m} {h : m ≤ n} {b : Vec n}

theorem stationary_upper (hv : Stationary (fun t => Q (n-m) (w t).2))
    (hr : Stationary (fun t => T (n-m) (w t).2))
    (hm : m ≤ n) : Stationary (fun t => high 0 (w t).1 (w t).2) := by
  have vb : ∃ k, ∀ t, (Q (n-m) (w t).2).natDegree ≤ k :=
    ⟨n-m,fun t => (Q_leading _ _).2.le⟩
  have rb : ∃ k, ∀ t, (T (n-m) (w t).2).natDegree ≤ k :=
    ⟨n-m,fun t => natDegree_le_of_degree_le (T_degree_lt _ _).le⟩
  have ha : Stationary (fun t => Shift.A 0 (Q (n-m) (w t).2) (T (n-m) (w t).2)) :=
    (hv.norm vb _ _).add ((Stationary.const _).mul (hr.diff hv rb vb _ _))
  have he (t : ℂ) : (aux (w t).1).scaleRoots (0^2) = X^(2*(n-m)) := by
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),scaleRoots_zero,(aux_monic _ hm).2.leadingCoeff,
      one_smul,(aux_monic _ hm).1]
  simp only [high,Shift.upper,he]
  exact ha.sub (Stationary.const _)

theorem stationary_lower (hu : Stationary (fun t => first (w t).1))
    (hv : Stationary (fun t => Q (n-m) (w t).2))
    (hp : Stationary (fun t => p (w t).1 (Q (n-m) (w t).2))) :
    Stationary (fun t => Shift.G 0 (first (w t).1)) ∧
    Stationary (fun t => Shift.K 0 (first (w t).1) (p (w t).1 (Q (n-m) (w t).2))
      (Q (n-m) (w t).2)) := by
  have ub : ∃ k, ∀ t, (first (w t).1).natDegree ≤ k :=
    ⟨m,fun t => (first_monic _).1.le⟩
  have pb : ∃ k, ∀ t, (p (w t).1 (Q (n-m) (w t).2)).natDegree ≤ k :=
    ⟨m,fun t => natDegree_le_of_degree_le (p_degree _ _).le⟩
  have vb : ∃ k, ∀ t, ((Q (n-m) (w t).2).comp (Shift.down (0^2))).natDegree ≤ k :=
    ⟨(n-m)*(Shift.down (0^2)).natDegree,fun t => by rw [natDegree_comp,(Q_leading _ _).2]⟩
  exact ⟨hu.norm ub _ _,((Stationary.const _).mul ((hv.comp_down _).norm vb _ _)).mul
    (hp.diff hu pb ub _ _)⟩

theorem variation_zero (hw : AnalyticAt ℂ w 0)
    (hu : Stationary (fun t => first (w t).1))
    (hv : Stationary (fun t => Q (n-m) (w t).2))
    (hp : Stationary (fun t => p (w t).1 (Q (n-m) (w t).2)))
    (hr : Stationary (fun t => T (n-m) (w t).2))
    (hL : DPoly (fun t => low c 0 (w t).1 (w t).2) (rem h b))
    (hH : DPoly (fun t => high 0 (w t).1 (w t).2) (quo h b)) : b = 0 := by
  have hz := hH.unique (stationary_upper hv hr h)
  obtain ⟨a,ha⟩ := differential (aux_family (analyticAt_fst.comp (f:=w) hw))
  obtain ⟨hg,hk⟩ := stationary_lower hu hv hp
  have he := hL.unique (((DPoly.mul hg ha).add hk).sub (DPoly.const c))
  simp only [zero_mul,zero_add,add_zero,sub_zero] at he
  have hm : (Shift.G 0 (first (w 0).1)).IsMonicOfDegree (2*m) :=
    (Shift.scaled_args 0).monic_norm (first_monic _)
  have hrem : rem h b = 0 := eq_zero_of_dvd_of_degree_lt (show Shift.G 0 (first (w 0).1) ∣ rem h b from ⟨a,he⟩) (by
    rw [degree_eq_natDegree hm.2.ne_zero,hm.1]
    exact remainder_small h b)
  rw [←assemble h b,hz,hrem]
  funext i
  simp [glue]

end Rational
end XXZ.Step65.Det.Isotropic
