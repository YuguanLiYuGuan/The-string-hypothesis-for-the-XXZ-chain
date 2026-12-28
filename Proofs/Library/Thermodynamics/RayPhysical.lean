import XXZ.PhaseFourRayProduct
import XXZ.PhaseFourRelative
import XXZ.PhaseFourDimension

/-! Formula (1) of step 60 in absolute value on the open real interval.
The Jacobian is evaluated on the actual spin space, in the same
coordinate X=2Δ as the primitive trace determinant. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
open Arithmetic

def atAngle (a : ℝ) := ((Real.pi*a:ℝ):ℂ)*I
theorem parameter (a : ℝ) : 2*cosh (atAngle a) = ((2*Step70.point a:ℝ):ℂ) := by
  rw [atAngle,cosh_mul_I,Step70.point]
  push_cast
  rfl

theorem pure (a : ℝ) : (atAngle a).re = 0 := by simp [atAngle]

variable {a : ℝ}

theorem off_nodes (n : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    ¬ Node n ((2*Step70.point a:ℝ):ℂ) := by
  rintro ⟨m,hm,d,hd,he⟩
  exact irr ha hi (n:=n) ⟨m,d⟩ (mem_sigma.mpr ⟨hm,hd⟩) (ofReal_injective he.symm)

theorem pivots (n : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    Pivots n (atAngle a) := by
  apply pivots_off
  · rw [parameter]
    norm_cast
    linarith [(Step70.point_mem ha).2]
  · rw [parameter,← ofReal_ofNat,← ofReal_neg,Ne, ofReal_inj]
    linarith [(Step70.point_mem ha).1]
  rw [parameter]
  exact off_nodes n ha hi

/-- The determinant of the regular representative, used only at regular angles. -/
def Jvalue (n : ℕ) (a : ℝ) : ℂ := by
  classical
  exact if h : Pivots n (atAngle a) then
    (Classical.choose (Classical.choose_spec h.operators) (atAngle a)).det else 0

theorem Jvalue_limit {N : ℂ → FcMat n} (hN : RealAction jdet N)
    (hp : Pivots n (atAngle a)) :
    Tendsto (fun z => (N z).det) (𝓝[≠] atAngle a) (𝓝 (Jvalue n a)) := by
  classical
  let R := Classical.choose (Classical.choose_spec hp.operators)
  have hr : AtCenter (atAngle a) jdet R :=
    (Classical.choose_spec (Classical.choose_spec hp.operators)).2
  rw [Jvalue,dite_eq_left hp]
  apply (Step22.analytic_det hr.2).continuousAt.continuousWithinAt.tendsto.congr'
  exact (hr.1.unique hN (atAngle a)).mono fun _ h => congrArg Matrix.det h

def Jnorm (n : ℕ) (a : ℝ) : ℝ := Real.log ‖Jvalue n a‖ / Near.W n

theorem cleared
    (hp : AtPositive n)
    (hm : ∀ N : ℂ → FcMat n, RealAction jdet N →
      meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) = eOrder n)
    :
    ∃ b : ℝ, 0 < b ∧ ∀ a ∈ Set.Ioo (0:ℝ) 1, Irrational a →
      ‖Jvalue n a‖ * ‖(holes n).eval ((2*Step70.point a:ℝ):ℂ)‖ =
      b * (Near.value n (2*Step70.point a) * |(2*Step70.point a)^2-4|^(endpointPower n).toNat) := by
  obtain ⟨N,hN,hf⟩ := jacobian n
  obtain ⟨b,hb,he⟩ := data_unit hN hf hp (hm N hN)
  refine ⟨b,hb,fun a hα hi => ?_⟩
  have ht := Jvalue_limit hN (pivots n hα hi)
  have ht' := (val_an (holes n) (atAngle a)).continuousAt.continuousWithinAt
    (s:={atAngle a}ᶜ)
  have hh := he _ (pure a) _ (ht.mul ht'.tendsto)
  rw [norm_mul,rhs,Pi.mul_apply,norm_mul,val,val,val,parameter,←Near.value_coe,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Near.value_pos n _),ends,eval_pow,eval_sub,
    eval_pow,eval_X,eval_ofNat,norm_pow,←ofReal_pow,←ofReal_ofNat,←ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

end XXZ.Step65.Ray
end

/-! Passing from the product to logarithms. The scalar not determined
by orders cancels after comparison of two real parameters. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
open Arithmetic Step70

theorem log_holes {x : ℝ} (h : ¬ Node n (x:ℂ)) :
    Real.log ‖(holes n).eval (x:ℂ)‖ = ∑ p ∈ idx n, term n x p := by
  have hf (s) (hs : s ∈ Icc 2 n) (d) (hd : d ∈ Angle.numerators s) :
      x - Angle.node s d ≠ 0 := sub_ne_zero.mpr fun e => h ⟨s,hs,d,hd,by rw [e]⟩
  have he (s) (hs : s ∈ Icc 2 n) :
      (Angle.psi s).eval (x:ℂ) ≠ 0 := by
    rw [Angle.psi,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro d hd
    rw [eval_sub,eval_X,eval_C,←ofReal_sub]
    exact ofReal_ne_zero.mpr (hf s hs d hd)
  rw [holes,eval_prod,norm_prod,Real.log_prod,idx,sum_sigma]
  · refine sum_congr rfl fun s hs => ?_
    rw [eval_pow,norm_pow,Real.log_pow,Angle.psi,eval_prod,norm_prod,Real.log_prod,
      mul_sum]
    · refine sum_congr rfl fun d hd => ?_
      have hh : (kPole n s : ℝ) = Step70.Poles.weight n s := by
        simpa [Step70.Poles.weight] using congrArg (Int.cast : ℤ → ℝ) (pole_cast (n:=n) (mem_Icc.mp hs).1)
      rw [eval_sub,eval_X,eval_C,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hh]
      rfl
    intro d hd
    rw [eval_sub,eval_X,eval_C,←ofReal_sub]
    exact norm_ne_zero_iff.mpr (ofReal_ne_zero.mpr (hf s hs d hd))
  intro s hs
  rw [eval_pow]
  exact norm_ne_zero_iff.mpr (pow_ne_zero _ (he s hs))

def endpointTerm (n : ℕ) (x : ℝ) :=
  (endpointPower n:ℝ)/Near.W n * (Real.log |(2*x)^2-4| - Real.log 4)

def normalized (n : ℕ) (a : ℝ) := Jnorm n a + Step70.Poles.loss n (2*point a) - endpointTerm n (point a)

def calibrated (n : ℕ) : Prop :=
  ∃ b : ℝ, ∀ a ∈ Set.Ioo (0:ℝ) 1, Irrational a → normalized n a = Gfinite n a + b

theorem norm_log
    (hp : AtPositive n)
    (hm : ∀ N : ℂ → FcMat n, RealAction jdet N →
      meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) = eOrder n)
    : calibrated n := by
  obtain ⟨c,hc,he⟩ := cleared hp hm
  refine ⟨(Real.log c + Real.log (Near.value n 0) + endpointPower n*Real.log 4)/Near.W n,?_⟩
  intro a hh hi
  have ht : |(2*point a)^2-4| ≠ 0 := by
    apply abs_ne_zero.mpr
    have hz := point_mem hh
    have e : (2*point a)^2-4 = (2*point a-2)*(2*point a+2) := by ring
    rw [e]
    exact mul_ne_zero (by linarith [hz.2]) (by linarith [hz.1])
  have hf := norm_ne_zero_iff.mpr (holes_unit (off_nodes n hh hi))
  have hv := Near.value_pos n (2*point a)
  have hs := he a hh hi
  have hJ : ‖Jvalue n a‖ ≠ 0 := left_ne_zero_of_mul (hs.symm ▸
    (mul_ne_zero hc.ne' (mul_ne_zero hv.ne' (pow_ne_zero (endpointPower n).toNat ht))))
  have hlog := congrArg Real.log hs
  rw [Real.log_mul hJ hf,log_holes (off_nodes n hh hi),Real.log_mul hc.ne'
    (mul_ne_zero hv.ne' (pow_ne_zero _ ht)),Real.log_mul hv.ne' (pow_ne_zero _ ht),Real.log_pow,
    ← Int.cast_natCast,Int.toNat_of_nonneg (end_nonneg n)] at hlog
  rw [normalized,Jnorm,Step70.Poles.loss,←add_div,hlog,endpointTerm,Gfinite,traceValue,
    Real.log_div hv.ne' (Near.value_pos _ _).ne']
  ring

end XXZ.Step65.Ray
end

/-! Real support from fixed generic values of the Jacobian norm. The
calibration at the free angle and the estimates on discriminant disks
would still be needed for the full limit along moving parameters. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic Angles Step65.Ray

def TypicalJ : Prop := ∀ a ∈ Ioo (0:ℝ) 1, Irrational a →
    (∀ᶠ n : ℕ in atTop, Shift.Avoids n (exp (-(n:ℝ))) (2*point a)) →
    Tendsto (fun n => Jnorm n a) atTop (𝓝 (G a + 2*log (sin (π*a))))

theorem point_limit (h : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hg : Good x) :
    Tendsto (fun n => normalized n (angleOf x)) atTop (𝓝 (G (angleOf x))) := by
  obtain ⟨hi,hv⟩ := hg hx
  rw [←point_angleOf (Ioo_subset_Icc_self hx)] at hv
  have ha := angleOf_mem hx
  have he := h _ ha hi hv
  have hh := Poles.irrational_zero ha hi (j:=id) tendsto_id tendsto_const_nhds one_pos
    (by simpa using hv)
  have ht := Poles.endpoint_value (j:=id) (u:=fun _ => angleOf x) tendsto_id tendsto_const_nhds ha
  simpa only [id_eq,add_zero,add_sub_cancel_right,normalized,endpointTerm] using! (he.add hh).sub ht

theorem pair_limit (hc : ∀ᶠ n in atTop, calibrated n) (h : TypicalJ) : PairLimit := by
  intro x hx hg y hy hh
  apply ((point_limit h hx hg).sub (point_limit h hy hh)).congr'
  filter_upwards [hc] with n hn
  obtain ⟨b,hb⟩ := hn
  rw [hb _ (angleOf_mem hx) (hg hx).1,hb _ (angleOf_mem hy) (hh hy).1,
    Gfinite,Gfinite,point_angleOf (Ioo_subset_Icc_self hx),point_angleOf (Ioo_subset_Icc_self hy)]
  ring

theorem support_J (hc : ∀ᶠ n in atTop, calibrated n) (h : TypicalJ)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ :=
  segment (pair_limit hc h) j hj μ hw

theorem orders_J (hc : ∀ᶠ n in atTop, calibrated n) (h : TypicalJ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  orders (pair_limit hc h) hr

end XXZ.Step70.Relative
end
