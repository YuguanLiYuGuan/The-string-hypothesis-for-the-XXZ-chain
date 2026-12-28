import XXZ.PhaseFourDetGramBalance
import XXZ.PhaseFourDetFixedDet

/-! An evaluation of the original determinant and the reduced equation.
Cancelling a selected linear factor before specializing the argument
also handles x₊=x₋. -/
noncomputable section
open Complex Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step68.Shift
open Step37.FcWronskian Step60.Fusion Step61.Chart
variable {q : ℕ} {η : ℂ} {Q T Γ : ℂ[X]}

theorem base_eq (u : ℂ) : base u = s u := rfl

theorem W_linear_factor (hs : sinh η ≠ 0) (T G : ℂ[X]) (r u : ℂ) (e : Bool) :
    (W η T ((X-C r)*G)).eval (s u) =
      (y η u (!e)-r)*(W η T G).eval (s u) -
      (1+s u)*T.eval (y η u (!e))*G.eval (y η u e) := by
  let P := W η T ((X-C r)*G)
  let D := W η T G
  let f := fun v => P.eval (s v)
  let g := fun v => (y η v (!e)-r)*D.eval (s v) -
    (1+s v)*T.eval (y η v (!e))*G.eval (y η v e)
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ =>
    (show AnalyticAt ℂ s z from by unfold s; fun_prop).aeval_polynomial P
  have hb : AnalyticOnNhd ℂ g Set.univ := by
    intro z _
    have h : AnalyticAt ℂ s z := by unfold s;fun_prop
    have hy (b) : AnalyticAt ℂ (fun v => y η v b) z := by unfold y base;fun_prop
    exact (((hy _).sub analyticAt_const).mul (h.aeval_polynomial D)).sub
      (((analyticAt_const.add h).mul ((hy _).aeval_polynomial T)).mul
        ((hy _).aeval_polynomial G))
  have he : f =ᶠ[𝓝 (1:ℂ)] g := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by simp : (0:ℝ)<(1:ℂ).re))] with v hv
    apply mul_left_cancel₀ (shifted_ne hs hv)
    unfold f g P D
    rw [W_eval]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    cases e
    · simp only [Bool.not_false,y,base_eq,ite_true,Bool.false_eq_true,ite_false,←sub_eq_add_neg]
      linear_combination (r-s (v+η/2))*(W_eval η T G v)
    simp only [Bool.not_true,y,base_eq,ite_true,Bool.false_eq_true,ite_false,←sub_eq_add_neg]
    linear_combination (r-s (v-η/2))*(W_eval η T G v)
  exact congrFun (ha.eq_of_eventuallyEq hb he) u

theorem W_root (hs : sinh η ≠ 0) (T G : ℂ[X]) (v : ℂ) (e : Bool) :
    (W η T ((X-C (s v))*G)).eval (y η v e) =
      -T.eval (s v) * ((1+y η v e)*G.eval (z η v e)) := by
  let u := v + if e then η/2 else -(η/2)
  have h₁ : y η u (!e)=s v := by
    cases e <;> simp [u,y,base_eq]
  have h₂ : y η u e=z η v e := by
    cases e <;> simp [u,y,z] <;> ring_nf
  change (W η T ((X-C (s v))*G)).eval (s u) =
      -T.eval (s v)*((1+s u)*G.eval (z η v e))
  rw [W_linear_factor hs _ _ _ _ e,h₁,h₂,sub_self,zero_mul]
  ring

theorem prod_root (η v : ℂ) (e : Bool) (h : Q.IsRoot (s v)) :
    (Step61.Limit.prodForm (cosh η) Q.natDegree Q).eval (y η v e)=0 := by
  change Q.eval (s v)=0 at h
  cases e
  · rw [y,base_eq,ite_eq_right (by decide),
      Step61.Limit.prod_eval (argSum_eval _ _) (argProd_eval _ _) _ rfl]
    simp [h]
  rw [y,base_eq,ite_eq_left rfl,Step61.Limit.prod_eval (argSum_eval _ _) (argProd_eval _ _) _ rfl]
  simp [h]

theorem selected_eval (hs : sinh η ≠ 0) (v : Fin q → ℂ) (Q₀ A : ℂ[X])
    (hQ : Q=Q₀*block v)
    (h : Γ=A * Step61.Limit.prodForm (cosh η) Q.natDegree Q + W η T Q)
    (i : Fin q) (e : Bool) :
    Γ.eval (y η (v i) e) = -T.eval (s (v i))*U η v Q₀ i e := by
  have he : Q=(X-C (s (v i)))*(Q₀*omitted v i) := by rw [hQ,split_block v i,mul_left_comm,base_eq]
  have hr : Q.IsRoot (s (v i)) := by simp [he,Polynomial.IsRoot]
  rw [h,eval_add,eval_mul,prod_root η _ _ hr,mul_zero,zero_add,he,W_root hs,U]

end XXZ.Step68.Shift

end

/-! Step68_jacobian (3). Evaluate the remainder equation at all
shifted roots before differentiation. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step68.Shift
open Step37.FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary
  Step65.Orbits.Nodes Step65.Orbits.Rational
variable {q : ℕ}

def coords (v h : Fin q → ℂ) : Values q 0 :=
  Sum.elim (Step61.Chart.take q (block v)) h

theorem block_monic (v : Fin q → ℂ) : (block v).IsMonicOfDegree q :=
  Step70.Volume.monic_product (base ∘ v)

theorem coord_monic (v h : Fin q → ℂ) :
    Step61.Chart.monic (coords v h ∘ Sum.inl)=block v :=
  monic_take (block_monic v).2 (block_monic v).1

theorem coord_remainder (a : Shape) (v h : Fin a.M → ℂ) (Γ : ℂ[X]) :
    basePoly a.M (a.EAt Γ (coords v h))=
      (W a.η (lower h) (block v)-Γ) %ₘ normPoly a.η (block v) := by
  have hp := norm_monic a.η (block_monic v)
  have hm := degree_modByMonic_lt (W a.η (lower h) (block v)-Γ) hp.2
  rw [degree_eq_natDegree hp.2.ne_zero,hp.1] at hm
  simp only [Shape.EAt,coord_monic]
  exact base_trim hm

theorem coord_eval (a : Shape) (v h : Fin a.M → ℂ) (Γ : ℂ[X]) (i : Fin a.M) (e : Bool) :
    (basePoly a.M (a.EAt Γ (coords v h))).eval (y a.η (v i) e)=
      -(lower h).eval (base (v i))*U a.η v 1 i e-Γ.eval (y a.η (v i) e) := by
  have hR : (block v).IsRoot (s (v i)) := Step70.Volume.product_root (base ∘ v) i
  have hp : (normPoly a.η (block v)).eval (y a.η (v i) e)=0 := prod_root _ _ _ hR
  have he : (W a.η (lower h) (block v)).eval (y a.η (v i) e)=
      -(lower h).eval (base (v i))*U a.η v 1 i e :=
    selected_eval a.angle_ne v 1 0 (Q:=block v) (by simp) (by simp) i e
  rw [coord_remainder,modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hp,
    zero_mul,sub_zero,eval_sub,he]

def B (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) (i : Fin q) (e : Bool) :=
  Γ.eval (y η (v i) e) / U η v 1 i e

structure Regular (η : ℂ) (Γ : ℂ[X]) (v : Fin q → ℂ) : Prop where
  roots : Function.Injective (base ∘ v)
  shifts : Function.Injective (values η v)
  values : ∀ i e, Γ.eval (y η (v i) e) ≠ 0
  factors : ∀ i e, U η v 1 i e ≠ 0

variable {a : Shape} {Γ : ℂ[X]} {v h : Fin a.M → ℂ}

theorem coord_equal (hE : a.EAt Γ (coords v h) = 0) (i : Fin a.M) (e : Bool) :
    Γ.eval (y a.η (v i) e)=-(lower h).eval (base (v i))*U a.η v 1 i e := by
  have he := coord_eval a v h Γ i e
  rw [hE,map_zero,eval_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem B_equal (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0)
    (i : Fin a.M) (e : Bool) :
    B a.η Γ v i e=-(lower h).eval (base (v i)) := by
  rw [B,coord_equal hE,mul_div_cancel_right₀ _ (hr.factors _ _)]

theorem regular_h (hr : Regular a.η Γ v) (hE : a.EAt Γ (coords v h)=0) (i : Fin a.M) :
    (lower h).eval (base (v i)) ≠ 0 := by
  intro hz
  apply hr.values i true
  rw [coord_equal hE,hz,neg_zero,zero_mul]

theorem regular_speed {η : ℂ} {v : Fin q → ℂ} (hr : Regular η Γ v) (i : Fin q) :
    sinh (2*v i) ≠ 0 := by
  intro hz
  have hh := y_difference η (v i)
  rw [hz,mul_zero,sub_eq_zero] at hh
  have ht : (i,true) = (i,false) := hr.shifts hh
  cases ht

end XXZ.Step68.Shift
