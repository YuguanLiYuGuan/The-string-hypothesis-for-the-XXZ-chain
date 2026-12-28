import Bridge.AxisSplitCoeff
import Bridge.EndsAxis

/-!
The normalized products of the fused transfer matrices of StringsIX with displaced arguments as double rows, for Δ ≥ 1
(04_inversion.tex:170-192, 320-323).

Let F_i(v) be the fused transfer matrix of StringsIX with the eigenvalue F_{i,i+D}, D = M + 1, and h_j(v) the edge factors.  Then
(h_0(v)h_D(v))⁻¹ F_1(v+s/4) F_0(v-s/4) is the double row `ringR` of the local matrices `localF` at v with the displacement s, with
coefficients that are regular in v and s.

* `ring_linear`, `ring_trig`: periodic chains with a twist, Δ = 1 and Δ > 1.  For Δ > 1 the weight of StringsIX is sin at the
  argument iv, here it is sinh at v.
* `ring_ratEnds`, `ring_sineEnds`: open chains with two end fields, Δ = 1 and Δ > 1, from the reflected exchange relations
  `Reorder.Linear.regroup` and `Reorder.Sine.regroup`.
* `reg_ratEnds`, `reg_sineEnds`: the coefficients.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin.Pass (Bits words coefficient)
open Step61.Site.Fusion.Spin.MetricForm (DoubleIndex)
open Step61.Site.Fusion.Spin.Exchange (PairMatrix)
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Aux)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder (Terms)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder.Fusion (SineEnds RatEnds)
open _root_.XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds (rowZ)

/-! ### Periodic chains -/

section Periodic
variable (M : ℕ) (θ : ℝ) (L : ℕ)

theorem chain_one : (List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L)).reverse = Q.Generic.ABA.Energy.chain L :=
  congrArg List.reverse (List.ofFn_id _)

theorem traceF_rat (v : ℂ) : traceF id M Complex.I θ L v = Inversion.Reorder.Fusion.Twisted.Linear.T L M v θ := by
  unfold traceF Inversion.Reorder.Fusion.Twisted.Linear.T Inversion.Reorder.Fusion.Twisted.Linear.traceRow rowF
  rw [chain_one]
  rfl

theorem traceF_sinh (η v : ℂ) : traceF Complex.sinh M η θ L v = Inversion.Reorder.Fusion.Twisted.T L M η v θ := rfl

/-- Periodic chains at Δ = 1: the normalized product of the fused transfer matrices of the dimension M + 1. -/
theorem ring_linear (u s : ℂ) :
    ringR true (localF id M Complex.I u) (fun t => aPer M θ t u) (fun t => (t,t)) (fun t => (t,t)) L s =
      (Inversion.Reorder.Fusion.Twisted.Linear.edge θ L u 0 * Inversion.Reorder.Fusion.Twisted.Linear.edge θ L u (M+1))⁻¹ •
        (Inversion.Reorder.Fusion.Twisted.Linear.fused θ L (u+s/4) 1 M *
          Inversion.Reorder.Fusion.Twisted.Linear.fused θ L (u-s/4) 0 M) := by
  have e1 : (Inversion.Reorder.Fusion.Twisted.grid 1).u (u+s/4) 1 = u+Complex.I+s/4 := by
    rw [Inversion.Reorder.Fusion.Ends.u,Inversion.Reorder.Fusion.Twisted.Linear.eta,Nat.cast_one]
    ring
  have e0 (v : ℂ) : (Inversion.Reorder.Fusion.Twisted.grid 1).u v 0 = v := Inversion.Reorder.Fusion.Ends.u_zero _ _
  have e2 : (Inversion.Reorder.Fusion.Twisted.grid 1).u u (M+1) = u+((M+1:ℕ):ℂ)*Complex.I := by
    rw [Inversion.Reorder.Fusion.Ends.u,Inversion.Reorder.Fusion.Twisted.Linear.eta]
  have ht := pow_ne_zero (M+1) (Inversion.Reorder.Fusion.Twisted.twist_ne θ)
  rw [ring_per,traceF_rat,traceF_rat,Inversion.Reorder.Fusion.Twisted.Linear.fused,Inversion.Reorder.Fusion.Twisted.Linear.fused,
    smul_mul_smul_comm,smul_smul,e1,e0]
  congr 1
  simp only [Inversion.Reorder.Fusion.Twisted.Linear.edge,e0,e2,pow_zero,inv_one,one_mul,scalarF,id_eq,Nat.zero_add,
    Nat.add_comm 1 M,mul_pow,mul_inv,inv_inv]
  field_simp

/-- Periodic chains at Δ > 1: the normalized product of the fused transfer matrices of the dimension M + 1. -/
theorem ring_trig (α : ℝ) (u s : ℂ) :
    ringR true (localF Complex.sinh M (α:ℂ) u) (fun t => aPer M θ t u) (fun t => (t,t)) (fun t => (t,t)) L s =
      (Inversion.Reorder.Fusion.Twisted.Trig.edge α θ L (u*Complex.I) 0 *
        Inversion.Reorder.Fusion.Twisted.Trig.edge α θ L (u*Complex.I) (M+1))⁻¹ •
        (Inversion.Reorder.Fusion.Twisted.Trig.fused α θ L ((u+s/4)*Complex.I) 1 M *
          Inversion.Reorder.Fusion.Twisted.Trig.fused α θ L ((u-s/4)*Complex.I) 0 M) := by
  have hη : (Inversion.Reorder.Fusion.Twisted.grid α).η = (α:ℂ)*Complex.I := Inversion.Reorder.Fusion.Ends.coordinates _
  have e1 : (Inversion.Reorder.Fusion.Twisted.grid α).u ((u+s/4)*Complex.I) 1 = (u+α+s/4)*Complex.I := by
    rw [Inversion.Reorder.Fusion.Ends.u,hη,Nat.cast_one]
    ring
  have e0 (v : ℂ) : (Inversion.Reorder.Fusion.Twisted.grid α).u v 0 = v := Inversion.Reorder.Fusion.Ends.u_zero _ _
  have e2 : (Inversion.Reorder.Fusion.Twisted.grid α).u (u*Complex.I) (M+1) = (u+((M+1:ℕ):ℂ)*α)*Complex.I := by
    rw [Inversion.Reorder.Fusion.Ends.u,hη]
    ring
  have ht := pow_ne_zero (M+1) (Inversion.Reorder.Fusion.Twisted.twist_ne θ)
  have hI : Complex.I ^ L ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [ring_per,traceF_sinh,traceF_sinh,Inversion.Reorder.Fusion.Twisted.Trig.fused,Inversion.Reorder.Fusion.Twisted.Trig.fused,
    e1,e0,hη,Inversion.Reorder.Fusion.Twisted.Trig.T_mul_I,Inversion.Reorder.Fusion.Twisted.Trig.T_mul_I,smul_smul,smul_smul,
    smul_mul_smul_comm,smul_smul]
  congr 1
  simp only [Inversion.Reorder.Fusion.Twisted.Trig.edge,e0,e2,pow_zero,inv_one,one_mul,scalarF,Nat.zero_add,
    Nat.add_comm 1 M,Complex.sin_mul_I,mul_pow,mul_inv,inv_inv]
  field_simp

end Periodic

/-! ### Open chains at Δ = 1 -/

section RatOpen
variable (e : RatEnds) {M L : ℕ} {u : ℂ}

theorem openF_rat (v : ℂ) (A : Fin (M+1) → Fin (M+1) → ℂ) : openF id M Complex.I L v A = RatEnds.transferZ L 0 v A := by
  simp only [openF,RatEnds.transferZ,rowZ_zero]

/-- The constant of the double row of an open chain at Δ = 1. -/
def constRat (M : ℕ) (u : ℂ) : ℂ := (e.coeff u 0 * e.coeff u (M+1))⁻¹

/-- The product of the edge factors at Δ = 1. -/
theorem edge_rat (M L : ℕ) (u : ℂ) : (e.edge L u 0 * e.edge L u (M+1))⁻¹ =
    constRat e M u * ((scalarF id M Complex.I u ^ L)⁻¹)^2 := by
  have h (j : ℕ) : e.edge L u j = e.coeff u j * (e.u u j)^(2*L) := by
    simp only [RatEnds.edge,RatEnds.edgeZ,Q.Generic.ABA.Limit.s_zero,id_eq,RatEnds.coeff]
  have hj : e.u u (M+1) = u+((M+1:ℕ):ℂ)*Complex.I := rfl
  rw [h,h,e.u_zero,hj,constRat,scalarF,id_eq,id_eq]
  generalize e.coeff u 0 = p
  generalize e.coeff u (M+1) = q
  generalize u+((M+1:ℕ):ℂ)*Complex.I = w
  simp only [mul_inv,mul_pow,pow_mul',inv_pow]
  ring

/-- The reflected exchange matrix at Δ = 1; it depends only on the difference of the arguments v + i and -v - Mi. -/
def swapRat (M : ℕ) (u : ℂ) : PairMatrix M M := Inversion.Reorder.Linear.crossed M M (u+Complex.I) u

theorem swap_shift (M : ℕ) (u s : ℂ) :
    Inversion.Reorder.Linear.crossed M M (u+Complex.I+s/4) (u-s/4) = swapRat M u := by
  unfold swapRat Inversion.Reorder.Linear.crossed Inversion.Reorder.Linear.crossedZ
  congr 1
  unfold Step61.Site.Fusion.Spin.reflected
  ring

/-- Open chains at Δ = 1: the normalized product of the fused transfer matrices of the dimension M + 1. -/
theorem ring_ratEnds (hu : u.re ≠ 0) {s : ℂ} (hs : (u-s/4).re ≠ 0) :
    ringR false (localF id M Complex.I u) (fun t => aOpen (constRat e M) (fun v => e.weight v 1 M) (fun v => e.weight v 0 M)
      (swapRat M) t u) lOpen rOpen L s =
      (e.edge L u 0 * e.edge L u (M+1))⁻¹ • (e.fused L (u+s/4) 1 M * e.fused L (u-s/4) 0 M) := by
  have e1 : e.u (u+s/4) 1 = u+Complex.I+s/4 := by
    unfold RatEnds.u
    rw [Nat.cast_one]
    ring
  have hx : (u+Complex.I+s/4 - Step61.Site.Fusion.Spin.reflected M Complex.I (u-s/4)).re ≠ 0 := by
    have h : u+Complex.I+s/4 - Step61.Site.Fusion.Spin.reflected M Complex.I (u-s/4) =
        u+Complex.I - Step61.Site.Fusion.Spin.reflected M Complex.I u := by
      unfold Step61.Site.Fusion.Spin.reflected
      ring
    rw [h]
    exact Inversion.Reorder.Linear.off M hu
  rw [ring_open id Complex.I (constRat e M) (fun v => e.weight v 1 M) (fun v => e.weight v 0 M) (swapRat M) L u s
    (fun i j k l => by
      have h := Inversion.Reorder.Linear.regroup L hs hx i j k l
      simp only [swap_shift,rowZ_zero] at h
      exact h),openF_rat,openF_rat]
  have h1 : RatEnds.transferZ L 0 (u+Complex.I+s/4) (e.weight (u+s/4) 1 M) = e.fused L (u+s/4) 1 M := by
    rw [← e1]
    rfl
  have h0 : RatEnds.transferZ L 0 (u-s/4) (e.weight (u-s/4) 0 M) = e.fused L (u-s/4) 0 M := by
    unfold RatEnds.fused RatEnds.fusedZ
    rw [e.u_zero]
    rfl
  rw [h1,h0,edge_rat]

theorem rat_weight_analytic (hu : u.re ≠ 0) (i m : ℕ) (a b : Fin (m+1)) : AnalyticAt ℂ (fun v => e.weight v i m a b) u := by
  have ha (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.bZ 0 g (e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j)
  have hb (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.bZ 0 g (-e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j).neg
  have hn (g : ℝ) (j : ℕ) : e.bZ 0 g (e.u u j) ≠ 0 := e.b_ne g (by rw [e.u_re]; exact hu)
  have hs : AnalyticAt ℂ (fun v => Q.Generic.ABA.Limit.s 0 (2*e.u v i + m*Complex.I)) u := by
    simp only [Q.Generic.ABA.Limit.s_zero,id_eq]
    unfold RatEnds.u
    fun_prop
  have hP : AnalyticAt ℂ (fun v => e.prefactorZ 0 v i m) u := by
    unfold RatEnds.prefactorZ
    refine (((e.r_analytic hu i).mul hs).mul ?_).div ?_ ?_
    · exact Finset.analyticAt_fun_prod _ fun l _ => (ha e.minus (i+l)).mul (ha e.plus (i+l+1))
    · exact Finset.analyticAt_fun_prod _ fun l _ => (e.B_analytic _).comp (e.u_analytic u (i+l)).neg
    exact prod_ne_zero_iff.mpr fun l _ => e.reflected_ne hu (i+l)
  have hO : AnalyticAt ℂ (fun v => e.outerZ 0 v i m a.val) u := by
    unfold RatEnds.outerZ
    exact Finset.analyticAt_fun_prod _ fun l _ => (hb e.plus (i+(m-l))).div (ha e.plus (i+l+1)) (hn e.plus (i+l+1))
  have hI : AnalyticAt ℂ (fun v => e.innerZ 0 v i m b.val) u := by
    unfold RatEnds.innerZ
    exact Finset.analyticAt_fun_prod _ fun l _ => (hb e.minus (i+l)).div (ha e.minus (i+(m-1-l))) (hn e.minus (i+(m-1-l)))
  exact (hP.mul hO).mul hI

/-- The coefficients of the double row of an open chain at Δ = 1 are regular for Re v ≠ 0. -/
theorem reg_ratEnds (M : ℕ) (t : Terms M M) : Reg {v : ℂ | v.re ≠ 0} (aOpen (constRat e M) (fun v => e.weight v 1 M)
    (fun v => e.weight v 0 M) (swapRat M) t) := by
  refine reg_aOpen (fun v hv => ContinuousAt.continuousWithinAt ?_) (fun i j v hv => rat_weight_analytic e hv 1 M i j)
    (fun i j v hv => rat_weight_analytic e hv 0 M i j) (fun i l w q p => ?_) t
  · exact ((e.coeff_analytic hv 0).mul (e.coeff_analytic hv (M+1))).continuousAt.inv₀
      (mul_ne_zero (e.coeff_ne hv 0) (e.coeff_ne hv (M+1)))
  · exact continuousOn_iff_continuous_domRestrict.mpr
      (Inversion.Reorder.Linear.coeff_continuous (b:=fun v : {v : ℂ | v.re ≠ 0} => (v:ℂ)) continuous_subtype_val
        (fun v => v.2) i l w q p)

end RatOpen

/-! ### Open chains at Δ > 1 -/

section SineOpen
variable (e : SineEnds) {M L : ℕ} {u : ℂ}

/-- The constant of the double row of an open chain at Δ > 1. -/
def constSin (M : ℕ) (u : ℂ) : ℂ := (e.coeff u 0 * e.coeff u (M+1))⁻¹

/-- The product of the edge factors at Δ > 1. -/
theorem edge_sin (M L : ℕ) (u : ℂ) : (e.edge L u 0 * e.edge L u (M+1))⁻¹ =
    constSin e M u * ((scalarF Complex.sinh M (e.t:ℂ) u ^ L)⁻¹)^2 := by
  have h (j : ℕ) : e.edge L u j = e.coeff u j * (Complex.sinh (e.u u j))^(2*L) := rfl
  have hj : e.u u (M+1) = u+((M+1:ℕ):ℂ)*(e.t:ℂ) := rfl
  rw [h,h,e.u_zero,hj,constSin,scalarF]
  generalize e.coeff u 0 = p
  generalize e.coeff u (M+1) = q
  generalize Complex.sinh (u+((M+1:ℕ):ℂ)*(e.t:ℂ)) = w
  generalize Complex.sinh u = v
  simp only [mul_inv,mul_pow,pow_mul',inv_pow]
  ring

/-- The reflected exchange matrix at Δ > 1. -/
def swapSin (M : ℕ) (u : ℂ) : PairMatrix M M := Step61.Site.Fusion.Spin.Pass.crossed M M e.η (u+e.η) u

/-- Open chains at Δ > 1: the normalized product of the fused transfer matrices of the dimension M + 1. -/
theorem ring_sineEnds (ht : 0 < e.t) (hu : Real.sin (2*u.im) ≠ 0) {s : ℂ} (hs : Real.sin (u-s/4).im ≠ 0) :
    ringR false (localF Complex.sinh M (e.t:ℂ) u) (fun t => aOpen (constSin e M) (fun v => e.weight v 1 M)
      (fun v => e.weight v 0 M) (swapSin e M) t u) lOpen rOpen L s =
      (e.edge L u 0 * e.edge L u (M+1))⁻¹ • (e.fused L (u+s/4) 1 M * e.fused L (u-s/4) 0 M) := by
  have hη : Complex.sinh e.η ≠ 0 := by
    change Complex.sinh (e.t:ℂ) ≠ 0
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
  have hi : e.η.im = 0 := Complex.ofReal_im _
  have e1 : e.u (u+s/4) 1 = u+e.t+s/4 := by
    unfold SineEnds.u SineEnds.η
    rw [Nat.cast_one]
    ring
  have hf : u+e.η+s/4 - Step61.Site.Fusion.Spin.reflected M e.η (u-s/4) =
      u+e.η - Step61.Site.Fusion.Spin.reflected M e.η u := StringsIX.Resonance.Opp.fixed_argument M e.η u s
  have hx : Real.sin (u+e.η+s/4 - Step61.Site.Fusion.Spin.reflected M e.η (u-s/4)).im ≠ 0 := by
    rw [hf]
    simpa [Step61.Site.Fusion.Spin.reflected,hi,two_mul] using hu
  rw [ring_open Complex.sinh (e.t:ℂ) (constSin e M) (fun v => e.weight v 1 M) (fun v => e.weight v 0 M) (swapSin e M) L u s
    (fun i j k l => by
      have h := Inversion.Reorder.Sine.regroup L hη hi hs hx i j k l
      rw [StringsIX.Resonance.Opp.fixed_crossed] at h
      exact h)]
  have h1 : openF Complex.sinh M (e.t:ℂ) L (u+e.t+s/4) (e.weight (u+s/4) 1 M) = e.fused L (u+s/4) 1 M := by
    rw [← e1]
    rfl
  have h0 : openF Complex.sinh M (e.t:ℂ) L (u-s/4) (e.weight (u-s/4) 0 M) = e.fused L (u-s/4) 0 M := by
    unfold SineEnds.fused
    rw [e.u_zero]
    rfl
  rw [h1,h0,edge_sin]

theorem sine_weight_analytic (hu : Real.sin (2*u.im) ≠ 0) (i m : ℕ) (a b : Fin (m+1)) :
    AnalyticAt ℂ (fun v => e.weight v i m a b) u := by
  have ha (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.b g (e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j)
  have hb (g : ℝ) (j : ℕ) : AnalyticAt ℂ (fun v => e.b g (-e.u v j)) u :=
    (e.b_analytic g _).comp (e.u_analytic u j).neg
  have hn (g : ℝ) (j : ℕ) : e.b g (e.u u j) ≠ 0 := e.b_ne g (by rw [e.u_im]; exact hu)
  have hs : AnalyticAt ℂ (fun v => Complex.sinh (2*e.u v i + m*e.η)) u := by
    unfold SineEnds.u
    fun_prop
  have hP : AnalyticAt ℂ (fun v => e.prefactor v i m) u := by
    unfold SineEnds.prefactor
    refine (((e.r_analytic hu i).mul hs).mul ?_).div ?_ ?_
    · exact Finset.analyticAt_fun_prod _ fun l _ => (ha e.minus (i+l)).mul (ha e.plus (i+l+1))
    · exact Finset.analyticAt_fun_prod _ fun l _ => (e.B_analytic _).comp (e.u_analytic u (i+l)).neg
    exact prod_ne_zero_iff.mpr fun l _ => e.reflected_ne hu (i+l)
  have hO : AnalyticAt ℂ (fun v => e.outer v i m a.val) u := by
    unfold SineEnds.outer
    exact Finset.analyticAt_fun_prod _ fun l _ => (hb e.plus (i+(m-l))).div (ha e.plus (i+l+1)) (hn e.plus (i+l+1))
  have hI : AnalyticAt ℂ (fun v => e.inner v i m b.val) u := by
    unfold SineEnds.inner
    exact Finset.analyticAt_fun_prod _ fun l _ => (hb e.minus (i+l)).div (ha e.minus (i+(m-1-l))) (hn e.minus (i+(m-1-l)))
  exact (hP.mul hO).mul hI

/-- The coefficients of the double row of an open chain at Δ > 1 are regular for sin(2 Im v) ≠ 0. -/
theorem reg_sineEnds (ht : 0 < e.t) (M : ℕ) (t : Terms M M) : Reg {v : ℂ | Real.sin (2*v.im) ≠ 0}
    (aOpen (constSin e M) (fun v => e.weight v 1 M) (fun v => e.weight v 0 M) (swapSin e M) t) := by
  have hη : Complex.sinh e.η ≠ 0 := by
    change Complex.sinh (e.t:ℂ) ≠ 0
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
  have hi : e.η.im = 0 := Complex.ofReal_im _
  refine reg_aOpen (fun v hv => ContinuousAt.continuousWithinAt ?_) (fun i j v hv => sine_weight_analytic e hv 1 M i j)
    (fun i j v hv => sine_weight_analytic e hv 0 M i j) (fun i l w q p => ?_) t
  · exact ((e.coeff_analytic hv 0).mul (e.coeff_analytic hv (M+1))).continuousAt.inv₀
      (mul_ne_zero (e.coeff_ne hv 0) (e.coeff_ne hv (M+1)))
  · refine continuousOn_iff_continuous_domRestrict.mpr (Step61.Site.Fusion.Spin.Pass.coefficient_continuous
      (R:=fun v : {v : ℂ | Real.sin (2*v.im) ≠ 0} => swapSin e M v) ?_ (fun v => ?_) i l w q p)
    · apply Step61.Site.Fusion.Spin.Pass.matrix_continuous M M (α:=fun _ => e.η) continuous_const
      unfold Step61.Site.Fusion.Spin.reflected
      fun_prop
    · refine Inversion.Reorder.Sine.trans_unit M M hη hi ?_
      have h := v.2
      simpa [Step61.Site.Fusion.Spin.reflected,hi,two_mul] using h

end SineOpen

#print axioms ring_linear
#print axioms ring_trig
#print axioms ring_ratEnds
#print axioms reg_ratEnds
#print axioms ring_sineEnds
#print axioms reg_sineEnds
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
