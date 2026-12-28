import StringsIX.AxisMatrices
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Move the center w without changing the sector or the boundary data.
The two variable formulas are holomorphic even where a particular
Baxter polynomial vanishes. This lets the scalar matrix identity and
the vanishing at resonance extend across such points. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 320000
namespace Model
variable (c : Model)

def center (z : ℂ) := if (c.w+z).re ≠ 0 then c.w+z else c.w

def slide (z : ℂ) : Model :=
  { c with w := c.center z, hw := by unfold center; split; assumption; exact c.hw }

theorem slide_zero : c.slide 0 = c := by simp [slide,center,c.hw]

theorem good : ∀ᶠ z in 𝓝 (0:ℂ), c.center z = c.w+z := by
  have h : ContinuousAt (fun z : ℂ => (c.w+z).re) 0 := by fun_prop
  filter_upwards [h.eventually_ne (show (c.w+0).re ≠ 0 by simpa using c.hw)] with z hz
  exact ite_eq_left hz

variable {z : ℂ}

theorem slide_h (hz : c.center z = c.w+z) (κ v : ℂ) (j : ℕ) :
    (c.slide z).h (κ,v) j = c.h (κ,z+v) j := by
  simp only [h,R,u,B,eta,slide,hz,add_assoc]

theorem slide_T (hz : c.center z = c.w+z) (κ v : ℂ) (j : ℕ) :
    (c.slide z).T (κ,v) j = c.T (κ,z+v) j := by
  simp only [T,u,eta,fieldRatio,slide,hz,add_assoc]
  rfl

theorem slide_fused (hz : c.center z = c.w+z) (κ v : ℂ) (i n : ℕ) :
    (c.slide z).fused (κ,v) i n = c.fused (κ,z+v) i n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact congrArg (fun h : ℂ => h • (1:c.Mat)) (c.slide_h hz κ v i)
  | more j h0 h1 =>
    rw [fused_step,fused_step,h1,h0,c.slide_T hz]
    simp only [lower,upper,B,u,eta,slide,hz,add_assoc]
    rfl

def offset (p : ℂ × ℂ) := (p.1,p.2 + -p.1)
def quotient (p : ℂ × ℂ) (j : ℕ) := c.h (offset p) j / c.h p 0
def radical (p : ℂ × ℂ) := exp (log (c.quotient p 0) / 2)
def wideM (p : ℂ × ℂ) := (c.omega*c.h p 0*c.radical p)⁻¹ •
  (c.D (offset p) - c.fused (offset p) 1 (c.s-1))

theorem slide_U (hz : c.center z = c.w+z) (κ : ℂ) :
    (c.slide z).U κ = c.quotient (κ,z) c.s := by
  rw [U,c.slide_h hz,c.slide_h hz,add_zero]
  rfl

theorem slide_M (hz : c.center z = c.w+z) (κ : ℂ) :
    (c.slide z).M κ = c.wideM (κ,z) := by
  simp only [M,leading,root,ratio,minus,horizontal,base,D,c.slide_h hz,c.slide_fused hz,add_zero]
  rfl

theorem a_offset : AnalyticAt ℂ offset 0 := by
  exact analyticAt_fst.prod (analyticAt_snd.add analyticAt_fst.neg)

theorem a_quotient (j : ℕ) : AnalyticAt ℂ (fun p => c.quotient p j) 0 :=
  ((c.a_h j).comp_of_eq a_offset (by simp [offset])).div (c.a_h 0) (c.h_ne 0)

theorem quotient_zero : c.quotient 0 0 = 1 := by
  have ho : offset 0 = 0 := by simp [offset]
  rw [quotient,ho,div_self (c.h_ne 0)]

theorem a_wideM (l m : c.Site) : AnalyticAt ℂ (fun p => c.wideM p l m) 0 := by
  have hn : c.omega*c.h 0 0*c.radical 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero c.omega_ne (c.h_ne 0)) (exp_ne_zero _)
  have hr : AnalyticAt ℂ c.radical 0 :=
    (((c.a_quotient 0).clog (by rw [quotient_zero]; exact one_mem_slitPlane)).div_const
      (c:=(2:ℂ))).cexp
  have hd (i n : ℕ) : AnalyticAt ℂ (fun p => c.fused (offset p) i n l m) 0 :=
    (c.a_fused i n l m).comp_of_eq a_offset (by simp [offset])
  unfold wideM D
  exact ((((analyticAt_const.mul (c.a_h 0)).mul hr).inv hn)).mul
    ((hd 0 (c.s+1)).sub (hd 1 (c.s-1)))

theorem slice {f : Germ} (hf : AnalyticAt ℂ f 0) :
    ContinuousAt (fun z : ℂ => deriv (fun κ => f (κ,z)) 0) 0 := by
  have ht : ContinuousAt (fun z : ℂ => ((0:ℂ),z)) 0 := by fun_prop
  have hd : ContinuousAt (fderiv ℂ f) ((0:ℂ),(0:ℂ)) := hf.fderiv.continuousAt
  have ha : ContinuousAt (fun z : ℂ => fderiv ℂ f (0,z) (1,0)) 0 :=
    (hd.comp' ht).clm_apply continuousAt_const
  apply ha.congr
  filter_upwards [ht.tendsto.eventually (show ∀ᶠ p in 𝓝 ((0:ℂ),(0:ℂ)), AnalyticAt ℂ f p
    from hf.eventually_analyticAt)] with z hz
  exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun κ : ℂ => (κ,z)) (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) z))).deriv.symm

theorem shifted_deriv {f : ℂ → ℂ} {g : ℂ → ℂ → ℂ} (ha : AnalyticAt ℂ f 0)
    (hg : ∀ᶠ z in 𝓝 (0:ℂ), ∀ v, g z v = f (z+v)) :
    ContinuousAt (fun z => deriv (g z) 0) 0 := by
  apply ha.deriv.continuousAt.congr
  filter_upwards [hg] with z hz
  rw [show g z = fun v => f (z+v) from funext hz,deriv_comp_const_add,add_zero]

theorem cont_mat {g : ℂ → c.Mat} (h : ∀ l m, ContinuousAt (fun z => g z l m) 0) :
    ContinuousAt g 0 :=
  continuousAt_pi' fun l => continuousAt_pi' fun m => h l m

theorem cont_h (j : ℕ) : ContinuousAt (fun z => (c.slide z).h 0 j) 0 := by
  have a : AnalyticAt ℂ (fun z : ℂ => c.h (0,z) j) 0 :=
    (c.a_h j).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  apply a.continuousAt.congr
  filter_upwards [c.good] with z hz
  simpa only [add_zero] using! (c.slide_h hz 0 0 j).symm

theorem cont_fused (i n : ℕ) : ContinuousAt (Y:=c.Mat) (fun z => ((c.slide z).fused 0 i n : c.Mat)) 0 := by
  apply c.cont_mat
  intro l m
  have a : AnalyticAt ℂ (fun z : ℂ => c.fused (0,z) i n l m) 0 :=
    (c.a_fused i n l m).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  apply a.continuousAt.congr
  filter_upwards [c.good] with z hz
  simpa only [add_zero] using! congrArg (fun A : c.Mat => A l m) (c.slide_fused hz 0 0 i n).symm

theorem cont_dF (i n : ℕ) :
    ContinuousAt (fun z => derivM (ι:=c.Site) (fun v => (c.slide z).fused (0,v) i n)) 0 := by
  apply c.cont_mat
  intro l m
  have a : AnalyticAt ℂ (fun z : ℂ => c.fused (0,z) i n l m) 0 :=
    (c.a_fused i n l m).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  apply shifted_deriv (g:=fun z v => (c.slide z).fused (0,v) i n l m) a
  filter_upwards [c.good] with z hz v
  rw [c.slide_fused hz]

theorem cont_M : ContinuousAt (Y:=c.Mat) (fun z => ((c.slide z).M 0 : c.Mat)) 0 := by
  apply c.cont_mat
  intro l m
  have a : AnalyticAt ℂ (fun z : ℂ => c.wideM (0,z) l m) 0 :=
    (c.a_wideM l m).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  apply a.continuousAt.congr
  filter_upwards [c.good] with z hz
  rw [c.slide_M hz]

theorem cont_dM : ContinuousAt (fun z => derivM (ι:=c.Site) (c.slide z).M) 0 := by
  apply c.cont_mat
  intro l m
  apply (slice (c.a_wideM l m)).congr
  filter_upwards [c.good] with z hz
  unfold derivM
  simp only [c.slide_M hz]

theorem cont_m : ContinuousAt (fun z => (c.slide z).m) 0 := by
  have a : AnalyticAt ℂ (fun z : ℂ => c.quotient (0,z) c.s) 0 :=
    (c.a_quotient c.s).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  apply a.continuousAt.congr
  filter_upwards [c.good] with z hz
  rw [← c.slide_U hz,U_zero]

theorem cont_lambda : ContinuousAt (fun z => (c.slide z).lambda) 0 := by
  apply (slice (c.a_quotient c.s)).congr
  filter_upwards [c.good] with z hz
  rw [← lambda_eq,funext (c.slide_U hz)]

theorem slope_deriv : slope c.base = deriv (fun v => c.h (0,v) 0) 0 := by
  have ha : DifferentiableAt ℂ c.base 0 := (c.a_h 0).differentiableAt
  exact (ha.hasFDerivAt.comp_hasDerivAt (f:=fun v : ℂ => ((0:ℂ),v)) (0:ℂ)
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)))).deriv.symm

theorem cont_log : ContinuousAt (fun z => logSlope (c.slide z).base) 0 := by
  have a : AnalyticAt ℂ (fun z : ℂ => c.h (0,z) 0) 0 :=
    (c.a_h 0).comp_of_eq (f:=fun z : ℂ => (0,z)) (by fun_prop) rfl
  have hd : ContinuousAt (fun z => slope (c.slide z).base) 0 := by
    simp only [slope_deriv]
    apply shifted_deriv (g:=fun z v => (c.slide z).h (0,v) 0) a
    filter_upwards [c.good] with z hz v
    rw [c.slide_h hz]
  exact hd.div (c.cont_h 0) ((c.slide 0).h_ne 0)

theorem cont_N {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C Ap Cp U : ℂ → Matrix ι ι ℂ} {H K W J R m : ℂ → ℂ}
    (ha : ContinuousAt A 0) (hb : ContinuousAt B 0) (hc : ContinuousAt C 0)
    (hA : ContinuousAt Ap 0) (hC : ContinuousAt Cp 0) (hU : ContinuousAt U 0)
    (h0 : ContinuousAt H 0) (hs : ContinuousAt K 0) (ho : ContinuousAt W 0)
    (hj : ContinuousAt J 0) (hr : ContinuousAt R 0) (hm : ContinuousAt m 0)
    (hn : H 0 ≠ 0) (hkn : K 0 ≠ 0) :
    ContinuousAt (fun z => Resonance.N (A z) (B z) (C z) (Ap z) (Cp z) (U z)
      (H z) (K z) (W z) (J z) (R z) (m z)) 0 := by
  have hp := (h0.mul hs).inv₀ (mul_ne_zero hn hkn)
  have hω := ho.div h0 hn
  have hJ : ContinuousAt (fun z => (1+m z)*J z/2+R z) 0 :=
    (((continuousAt_const.add hm).mul hj).div_const _).add hr
  unfold Resonance.N
  exact ((hp.smul (ha.mul hb)).mul ((hU.sub (hJ.smul continuousAt_const)).sub
    (hω.smul hC))).add ((hp.smul (hb.mul hA)).mul (continuousAt_const.add (hω.smul hc)))

theorem cont_op : ContinuousAt (Y:=c.Mat) (fun z => (c.slide z).op) 0 := by
  have ho : ContinuousAt (fun z => (c.slide z).omega) 0 := by
    change ContinuousAt (fun _ : ℂ => c.omega) 0
    exact continuousAt_const
  unfold op
  exact cont_N (ι:=c.Site)
    (A:=fun z => (c.slide z).A 0) (B:=fun z => (c.slide z).Bstar)
    (C:=fun z => (c.slide z).C 0) (Ap:=fun z => derivM (ι:=c.Site) (c.slide z).A)
    (Cp:=fun z => derivM (ι:=c.Site) (c.slide z).C)
    (U:=fun z => derivM (ι:=c.Site) (c.slide z).M)
    (H:=fun z => (c.slide z).h 0 0) (K:=fun z => (c.slide z).h 0 (c.slide z).s)
    (W:=fun z => (c.slide z).omega) (J:=fun z => logSlope (c.slide z).base)
    (R:=fun z => (c.slide z).lambda) (m:=fun z => (c.slide z).m)
    (c.cont_fused 0 c.s) (c.cont_fused 1 c.s) (c.cont_fused 1 (c.s-1))
    (c.cont_dF 0 c.s) (c.cont_dF 1 (c.s-1)) c.cont_dM
    (c.cont_h 0) (c.cont_h c.s) ho c.cont_log c.cont_lambda c.cont_m
    ((c.slide 0).h_ne 0) ((c.slide 0).h_ne c.s)

#print axioms XXZ.StringsIX.Resonance.Model.cont_M
#print axioms XXZ.StringsIX.Resonance.Model.cont_dM
#print axioms XXZ.StringsIX.Resonance.Model.cont_lambda
#print axioms XXZ.StringsIX.Resonance.Model.cont_op
end Model
end XXZ.StringsIX.Resonance
end
