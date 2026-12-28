import XXZ.PhaseFourSiteJacInput
import XXZ.PhaseFourDetFixedLines
import Mathlib.Analysis.Calculus.LogDeriv

/-! Step 68 (3) and step 70 §4.1. Differentiate at a zero of
the coefficient map. Evaluation moves with the selected root.
The derivative of that evaluation applied to the zero residual
vanishes, so the Jacobian has exactly the stated row. -/
noncomputable section
open Complex Matrix Polynomial Finset
namespace XXZ.Step70.Volume.Window
open Step37.FcWronskian Step68.Shift Step65.Det.Isotropic
open Step61.Chart (basePoly)
open Step65.Orbits.Rational (base_coeff base_degree)
variable {n q b p a : ℕ} {w : Window n q b p a} {Γ : ℂ[X]}

def targetAt (w : Window n q b p a) (Γ : ℂ[X]) :=
  (target w.pairs w.γ (2*b) w.yvals (fun j => Γ.eval (w.yvals j))).submatrix (Equiv.refl _) w.vi

def jacAt (E : (Step37.FcWronskian.Index n → ℂ) → Step37.FcWronskian.Index n → ℂ) (x : Step37.FcWronskian.Index n → ℂ) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (LinearMap.toMatrix' (fderiv ℂ E x).toLinearMap)

theorem jacAt_vector (E : (Step37.FcWronskian.Index n → ℂ) → Step37.FcWronskian.Index n → ℂ) (x h : Step37.FcWronskian.Index n → ℂ) :
    jacAt E x *ᵥ vector n h = vector n (fderiv ℂ E x h) := by
  rw [jacAt,vector,Step65.Det.Isotropic.reindex_mul,LinearMap.toMatrix'_mulVec]
  rfl

theorem targetAt_vector (w : Window n q b p a) (Γ : ℂ[X]) (h : Step37.FcWronskian.Index n → ℂ) :
    w.targetAt Γ *ᵥ vector n h =
      mix w.pairs w.γ *ᵥ fun j => (basePoly n h).eval (w.yvals j) / (-Γ.eval (w.yvals j)) := by
  rw [targetAt,submatrix_mulVec_equiv,target_action]
  change mix w.pairs w.γ *ᵥ _ = _
  apply congrArg (mix w.pairs w.γ *ᵥ ·)
  funext j
  apply congrArg (· / (-Γ.eval (w.yvals j)))
  let e : n+n=2*q+2*b := by have := w.count;omega
  have hp := powers_eval e (vector n h ∘ w.vi.symm) (w.yvals j)
  rw [←hp]
  have hv (k : Fin (n+n)) : (vector n h ∘ w.vi.symm) (((finCongr e).trans finSumFinEquiv.symm) k) =
      vector n h k := congrArg (vector n h) (w.vi.symm_apply_apply k)
  simp only [hv]
  have hd : (basePoly n h).degree < ((n+n:ℕ):WithBot ℕ) := by rw [←two_mul];exact base_degree h
  refine eval_vector hd (vector n h) ?_ _
  intro k
  rw [base_coeff,dite_eq_left (show k.val < 2*n by omega)]
  rfl

def numerator (w : Window n q b p a) (Γ : ℂ[X]) (α : Fin q → ℂ)
    (i : Fin q) (e : Bool) (s : ℂ) :=
  Γ.eval (y w.η (w.travel α s i) e)

def divisor (w : Window n q b p a) (α : Fin q → ℂ)
    (i : Fin q) (e : Bool) (s : ℂ) :=
  Step68.Shift.U w.η (w.travel α s) w.Q₀ i e

def logRatio (w : Window n q b p a) (Γ : ℂ[X]) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :=
  logDeriv (fun s => w.numerator Γ α i e s / w.divisor α i e s) 0

def pulled (w : Window n q b p a) (Γ : ℂ[X]) (c : Fin (2*q) → ℂ) (j : Fin (2*q)) :=
  w.logRatio Γ (positions c) (w.enum j).1 (w.enum j).2 - transfers c (w.enum j).1

theorem quotient_rule {f g u : ℂ → ℂ} {d τ : ℂ}
    (hf : HasDerivAt f (f 0*τ) 0) (hg : DifferentiableAt ℂ g 0) (hu : DifferentiableAt ℂ u 0)
    (hz : g 0= -f 0*u 0) (hn : g 0≠0)
    (hd : HasDerivAt (fun s => -f s*u s-g s) d 0) :
    d / (-g 0) = logDeriv (fun s => g s/u s) 0 - τ := by
  have hp : -f 0*u 0 ≠ 0 := hz.symm.trans_ne hn
  have h₁ := right_ne_zero_of_mul hp
  have h₂ := neg_ne_zero.mp (left_ne_zero_of_mul hp)
  rw [hd.unique ((hf.neg.mul hu.hasDerivAt).sub hg.hasDerivAt),logDeriv_apply,Pi.neg_apply]
  change _ = deriv (g/u) 0/(g 0/u 0)-τ
  rw [(hg.hasDerivAt.div hu.hasDerivAt h₁).deriv,hz]
  field_simp
  ring

theorem y_at (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    AnalyticAt ℂ (fun s => y w.η (w.travel α s i) e) 0 := by
  unfold y travel base; fun_prop

theorem z_at (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    AnalyticAt ℂ (fun s => z w.η (w.travel α s i) e) 0 := by
  unfold z travel base; fun_prop

theorem numerator_at (w : Window n q b p a) (Γ : ℂ[X]) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    AnalyticAt ℂ (w.numerator Γ α i e) 0 := (w.y_at α i e).aeval_polynomial Γ

theorem divisor_at (w : Window n q b p a) (α : Fin q → ℂ) (i : Fin q) (e : Bool) :
    AnalyticAt ℂ (w.divisor α i e) 0 := by
  unfold divisor
  simp only [Step68.Shift.U,omitted,eval_mul,eval_prod,eval_sub,eval_X,eval_C]
  refine (analyticAt_const.add (w.y_at α i e)).mul (((w.z_at α i e).aeval_polynomial w.Q₀).mul
    (Finset.analyticAt_fun_prod _ fun j _ => (w.z_at α i e).sub ?_))
  unfold travel base;fun_prop

def Evaluation (w : Window n q b p a) (Γ : ℂ[X])
    (E : (Step37.FcWronskian.Index n → ℂ) → Step37.FcWronskian.Index n → ℂ) :=
  ∀ (x : Step37.FcWronskian.Index n → ℂ) (v : Fin q → ℂ), Q n x=w.Q₀*block v →
    ∀ (i : Fin q) (e : Bool), (basePoly n (E x)).eval (y w.η (v i) e) =
      -(Step37.FcWronskian.T n x).eval (base (v i))*Step68.Shift.U w.η v w.Q₀ i e - Γ.eval (y w.η (v i) e)

variable {E : (Step37.FcWronskian.Index n → ℂ) → Step37.FcWronskian.Index n → ℂ} {x : Step37.FcWronskian.Index n → ℂ}

theorem Evaluation.equal (he : w.Evaluation Γ E)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T) (hE : E x=0)
    (i : Fin q) (e : Bool) : Γ.eval (y w.η (w.v i) e) = -w.t i*Step68.Shift.U w.η w.v w.Q₀ i e := by
  have h := he x w.v hQ i e
  rw [hE,map_zero,eval_zero,hT] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem Evaluation.entry (he : w.Evaluation Γ E)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T) (hE : E x=0)
    (hd : DifferentiableAt ℂ E x) (hr : Function.Injective w.root)
    (c : Fin (2*q) → ℂ) (i : Fin q) (e : Bool) (hn : Γ.eval (y w.η (w.v i) e)≠0) :
    (basePoly n (fderiv ℂ E x (w.increment c))).eval (y w.η (w.v i) e) /
      (-Γ.eval (y w.η (w.v i) e)) = w.logRatio Γ (positions c) i e - transfers c i := by
  have hp := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) (path_deriv hr c) (path_zero hQ hT c).symm
  have h₀ : (E ∘ w.path c) 0=0 := by rw [Function.comp_apply,path_zero hQ hT,hE]
  have hx := eval_move hp h₀ (w.y_at (positions c) i e)
  simp only [Function.comp_apply,travel_zero,fun s => he _ _ (w.path_Q c s) i e,
    path_T hT c] at hx
  let f := fun s => (w.movingT c s).eval (base (w.travel (positions c) s i))
  have hf : f 0=w.t i := by simp [f,t,movingT,root]
  have hc : w.numerator Γ (positions c) i e 0=Γ.eval (y w.η (w.v i) e) := by
    simp [numerator]
  have hu : w.divisor (positions c) i e 0=Step68.Shift.U w.η w.v w.Q₀ i e := by simp [divisor]
  have hh : HasDerivAt f (f 0*transfers c i) 0 := by rw [hf];exact transfer_deriv hr c i
  have hh' := quotient_rule hh (w.numerator_at Γ (positions c) i e).differentiableAt
    (w.divisor_at (positions c) i e).differentiableAt
    (by rw [hc,hf,hu,he.equal hQ hT hE]) (hc.trans_ne hn) hx
  rw [hc] at hh'
  exact hh'

theorem general_action (he : w.Evaluation Γ E)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T) (hE : E x=0)
    (hd : DifferentiableAt ℂ E x) (hr : Function.Injective w.root)
    (hΓ : ∀ i e, Γ.eval (y w.η (w.v i) e)≠0) (c : Fin (2*q) → ℂ) :
    (w.targetAt Γ * jacAt E x * w.sourceMatrix) *ᵥ c =
      mix w.pairs w.γ *ᵥ w.pulled Γ c := by
  rw [←mulVec_mulVec,←mulVec_mulVec,←vector_increment,jacAt_vector,targetAt_vector]
  apply congrArg (mix w.pairs w.γ *ᵥ ·)
  funext j
  exact he.entry hQ hT hE hd hr c _ _ (hΓ _ _)

end XXZ.Step70.Volume.Window
end


