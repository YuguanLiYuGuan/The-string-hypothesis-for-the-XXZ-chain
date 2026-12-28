import XXZ.PhaseFourGAngleWeakArrangement
import XXZ.PhaseFourDetGramMahler
import XXZ.PhaseFourFourierActual
import XXZ.PhaseFourDetOrbitTangentUniform

/-! Step 70, step70_det.md §4.1. Polynomial lower bounds after
the map X. Use real parts for different strings or omitted roots,
and the angular distance for different members of the same string. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
/- The coordinate estimate of XXZ.PhaseFourFourierActual.polynomial_bound
also bounds the transfer polynomial, using slot zero of the input. -/
section
open Step65 Step65.Station Step33 Step37 Step37.FcWronskian Det Orbits Step70 Arithmetic.Near Step70.Termwise Step70.Shift Physical Harmonic
variable {n m : ℕ} {a b c B : ℝ} {u : ℕ → ℝ}

theorem transfer_bound (ha : a ∈ Ioo (0:ℝ) 1) (hd : 0 < c)
    (hg : Avoids n (exp (-(c*n))) (2*point a)) (hb : 0 ≤ b) (hu : Uniform n m b)
    (hB : (5*b+1)*Orbits.cost (2*point a) + m*c ≤ B) (s : Physical.Data n a) (i : Word n) :
    ∀ k, ‖(Step37.FcWronskian.T n (s.w i)).coeff k‖ ≤ exp (B*n) := by
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hp := exp_pos (-(c*n))
  obtain ⟨R,K,hh,hr,hR,hk,hK⟩ :=
    hu _ hx _ ⟨hp, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ hg
  have hm' := hK.trans (control_le hx hb hp)
  have hl : Station.control n m (2*point a) (5*b+1) (exp (-(c*n))) ≤ exp (B*n) := by
    rw [Station.control,←exp_nat_mul,←exp_sub,exp_le_exp]
    convert mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) n) using 1
    ring
  have he : param (2*point a) = Ray.atAngle a := by
    rw [param,show 2*point a/2=point a by ring,angleOf_point (Ioo_subset_Icc_self ha)]
  rw [he] at hh
  have hc := hh.coordinate s.frame (Ray.parameter a).symm s.coordinates
  have hw (j) := (hc i j).trans (hm'.trans hl)
  intro k
  rcases lt_trichotomy k n with hk|hk|hk
  · rw [Step37.FcWronskian.T,input_low n 0 _ (⟨k,hk⟩:Fin n),Function.comp_apply]
    exact hw _
  · rw [hk,Step37.FcWronskian.T,input_top,norm_zero]
    positivity
  · rw [Step37.FcWronskian.T,input_high _ _ _ _ hk,norm_zero]
    positivity

theorem sample_transfer_bound (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (s : Physical.Data n (u n)) i k, ‖(Step37.FcWronskian.T n (s.w i)).coeff k‖ ≤ exp (B*n) := by
  obtain ⟨b,hb,m,hb'⟩ := system
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hm : Tendsto (fun n => 2*point (u n)) atTop (𝓝 (2*point a)) :=
    (show Continuous (fun t => 2*point t) by unfold point;fun_prop).continuousAt.tendsto.comp hu
  have hp := Orbits.pos hx
  have hs := (hm.const_sub (2*point a)).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at hs
  have hx₀ : 0 ≤ Orbits.cost (2*point a) := le_trans zero_le_one (one_cost hx)
  refine ⟨(5*b+1)*(2*Orbits.cost (2*point a))+m*c,by positivity,?_⟩
  filter_upwards [hb',ht,hm.eventually (isOpen_Ioo.mem_nhds hx),
    hs.eventually (Iio_mem_nhds (by positivity : 0 < sigma (2*point a)^2))]
    with n hn' ha' hm' hs'
  have ha₁ : u n ∈ Ioo (0:ℝ) 1 := ⟨ha'.1.1,by linarith [ha'.1.2]⟩
  have h₁ := cost_near hx hm' (le_of_lt hs')
  exact fun s i => transfer_bound ha₁ hc ha'.2.2 hb hn'
    (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*b+1)) _) s i

end

open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic Fusion Volume
attribute [local instance] XXZ.Step70.Harmonic.period

variable {a l M K : ℝ} {n q b p t k : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

theorem positive_lift (y : ℂ) :
    ∃ v : ℂ, v.re = abscissa y ∧ Phase.X v = y := by
  let p := pointOf y
  obtain ⟨x,hx⟩ : ∃ x : ℝ, (x:CircleAngle) = p.2 := QuotientAddGroup.mk_surjective _
  let v := (p.1:ℂ) + (x:ℂ)*Complex.I
  have hv : v.re = p.1 := by simp [v]
  have he : Phase.X v = y := by
    have h := point_spec y
    change cylinder p.1 p.2 = y at h
    rw [←hx,cylinder_coe] at h
    exact h
  change ∃ v : ℂ, v.re = |p.1| ∧ Phase.X v = y
  rcases le_total 0 p.1 with h|h
  · exact ⟨v,hv.trans (abs_of_nonneg h).symm,he⟩
  refine ⟨-v,by rw [Complex.neg_re,hv,abs_of_nonpos h],?_⟩
  rw [Phase.X_cosh,Complex.cosh_neg,← Phase.X_cosh,he]

theorem sinh_distance (v : ℂ) :
    ‖(v.im:CircleAngle)‖/4 ≤ ‖Complex.sinh (v/2)‖ := by
  have hp : ‖(v.im:CircleAngle)‖ ≤ π := norm_angle (0,v.im)
  have he := cylinderSinh_norm v.re v.im
  unfold cylinderSinh at he
  rw [Complex.re_add_im,←cos_norm] at he
  let d := ‖(v.im:CircleAngle)‖
  have hd : 0 ≤ d := norm_nonneg _
  have h₁ : d / π ≤ sin (d/2) := by
    simpa using mul_le_sin (x:=d/2) (by positivity) (by change d ≤ π at hp;linarith)
  have h₂ : sin (d/2) ≤ ‖Complex.sinh (v/2)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hh := cos_two_mul_eq_one_sub (d/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hh
    change 2*cosh v.re-2*cos d = _ at he
    linarith [one_le_cosh v.re]
  exact (div_le_div_of_nonneg_left hd pi_pos pi_lt_four.le).trans (h₁.trans h₂)

theorem polynomial_distance {v y : ℂ} (hl : 0 < l) (hv : l/2 ≤ v.re) (hy : 0 ≤ y.re)
    (h : 2/(n:ℝ)^4 ≤ |v.re-y.re| ∨
       4/(n:ℝ)^4 ≤ dist (v.im:CircleAngle) (y.im:CircleAngle)) :
    (1/(n:ℝ)^4)*(l/4) ≤ ‖Phase.X v-Phase.X y‖ := by
  rw [Phase.X_sub,norm_mul]
  have h₁ : 1/(n:ℝ)^4 ≤ ‖Complex.sinh ((v-y)/2)‖ := by
    rcases h with h|h
    · refine le_trans ?_ (sinh_norm_ge _)
      rw [Complex.div_ofNat_re,Complex.sub_re,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (show 1/(n:ℝ)^4 = 2/(n:ℝ)^4/2 by ring).trans_le
        (div_le_div_of_nonneg_right h zero_le_two)
    refine le_trans ?_ (sinh_distance _)
    rw [Complex.sub_im,AddCircle.coe_sub,←dist_eq_norm]
    exact (show 1/(n:ℝ)^4 = 4/(n:ℝ)^4/4 by ring).trans_le
      (div_le_div_of_nonneg_right h (by norm_num))
  refine mul_le_mul h₁ ?_ (by positivity) (norm_nonneg _)
  refine le_trans ?_ (sinh_norm_ge _)
  rw [Complex.div_ofNat_re,Complex.add_re]
  exact le_trans (by linarith : l/4 ≤ (v.re+y.re)/2) (le_abs_self _)

theorem Lifted.lower (h : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (i : Member R k Z) :
    l/2 ≤ (z i).re := by
  linarith [hs.lower i.1,hs.small,(abs_le.mp (h.re i)).1]

theorem Lifted.selected (h : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hl : 0 < l)
    (hd : 3*(1/(n:ℝ)^4) ≤ 1/(n:ℝ)^2) (i j : Member R k Z) (hne : i ≠ j) :
    (1/(n:ℝ)^4)*(l/4) ≤ ‖Phase.X (z i)-Phase.X (z j)‖ := by
  refine polynomial_distance hl (h.lower hs i) (h.pos hs j).le ?_
  by_cases he : i.1 = j.1
  · right
    rcases i with ⟨v,i⟩
    rcases j with ⟨r,j⟩
    change v = r at he
    subst r
    have ha := hs.angular v.1 v.1.isLt i j (fun h => hne (congrArg (Sigma.mk v) h))
    let b := ((R v.1).member a i.val:CircleAngle)
    let c := ((R v.1).member a j.val:CircleAngle)
    let x := ((z ⟨v,i⟩).im:CircleAngle)
    let y := ((z ⟨v,j⟩).im:CircleAngle)
    have hi : dist x b ≤ assignmentError n := h.dist_angle hs ⟨v,i⟩
    have hj : dist y c ≤ assignmentError n := h.dist_angle hs ⟨v,j⟩
    change 10/(n:ℝ)^4 < dist b c at ha
    change 4/(n:ℝ)^4 ≤ dist x y
    rw [show 10/(n:ℝ)^4 = 10*(1/(n:ℝ)^4) by ring] at ha
    rw [show 4/(n:ℝ)^4 = 4*(1/(n:ℝ)^4) by ring]
    linarith [hs.fourth,dist_triangle_left b c x,dist_triangle x y c,
      show (0:ℝ) ≤ 1/(n:ℝ)^4 by positivity]
  left
  have hb := hs.real i.1 j.1 he
  rw [show 2/(n:ℝ)^2 = 2*(1/(n:ℝ)^2) by ring] at hb
  rw [show 2/(n:ℝ)^4 = 2*(1/(n:ℝ)^4) by ring]
  have h₁ := abs_sub_le i.1.2.val (z i).re j.1.2.val
  rw [abs_sub_comm _ (z i).re] at h₁
  linarith [hs.fourth,h.re i,h.re j,abs_sub_le (z i).re (z j).re j.1.2.val,
    show (0:ℝ) ≤ 1/(n:ℝ)^4 by positivity]

theorem Actual.outside (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hi : Isolated n R k Z (Q n (s.w u)) z)
    (hl : 0 < l) (hd : 3*(1/(n:ℝ)^4) ≤ 1/(n:ℝ)^2) (i : Member R k Z) (j : Fin b) :
    (1/(n:ℝ)^4)*(l/4) ≤ ‖Phase.X (z i)-w.r j‖ := by
  obtain ⟨v,hv,he⟩ := positive_lift (w.r j)
  have hv' : 0 ≤ v.re := hv.symm ▸ abs_nonneg _
  rw [←he]
  refine polynomial_distance hl (hz.lower hs i) hv' (.inl ?_)
  have ha := h.away hi i.1 j
  rw [←hv] at ha
  rw [show 2/(n:ℝ)^4 = 2*(1/(n:ℝ)^4) by ring]
  have hb := abs_sub_le i.1.2.val (z i).re v.re
  rw [abs_sub_comm _ (z i).re] at hb
  linarith [hs.fourth,hz.re i]

theorem omitted_coordinate (y : ℂ) : ∃ x θ : ℝ, 0 ≤ x ∧ detX x θ = y := by
  obtain ⟨v,hv,he⟩ := positive_lift y
  exact ⟨v.re,v.im,by rw [hv]; exact abs_nonneg _,by rw [←Phase.X_detX,Complex.re_add_im,he]⟩

theorem Actual.root (h : Actual s u A z) (i : Fin q) :
    w.root i = Phase.X (z (A.member.symm i)) := by
  rw [←h.member,Phase.X,mul_div_cancel_left₀ _ two_ne_zero]
  rfl

theorem euclid_coeff {P : ℂ[X]} {B : ℝ} (hp : P.natDegree ≤ n)
    (h : ∀ j, ‖P.coeff j‖ ≤ exp (B*n)) :
    euclid P ≤ exp ((B+1)*n) := by
  have hs : euclid P ≤ P.sum (fun _ c => ‖c‖) := by
    rw [euclid,Polynomial.sum]
    apply Real.sqrt_le_iff.mpr
    exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  refine hs.trans ((Step65.Orbits.Annulus.sum_of_coeff hp h).trans ?_)
  rw [add_mul B 1,one_mul,add_comm (B*n),exp_add]
  exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

structure Scale (n : ℕ) (a l M K : ℝ) : Prop where
  low : 0 < l
  high : 0 ≤ M
  large : 1 ≤ n
  card : 2*n ≤ K
  angle : ‖(Complex.sinh (atAngle a))⁻¹‖ ≤ K
  angle_ne : Complex.sinh (atAngle a) ≠ 0
  size : 1 + 2*Real.exp (2*M) ≤ K
  away : 4/(l/4) ≤ K
  square : 3*(1/(n:ℝ)^4) ≤ 1/(n:ℝ)^2
  power : K⁻¹ ≤ (1/(n:ℝ)^4)*(l/4)
  weight : ∀ (s : Step65.Physical.Data n a) (i : Word n), ∃ B : ℝ, euclid (Q n (s.w i)) ≤ exp B ∧ exp B ≤ K^n
  coeff : ∀ (s : Step65.Physical.Data n a) (i : Word n) j,
    ‖(Step37.FcWronskian.T n (s.w i)).coeff j‖ ≤ K^n

theorem scale_eventual {α c : ℝ} {β : ℕ → ℝ} (ha : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (hl : 0 < l) (hM : 0 ≤ M) :
    ∀ᶠ n in atTop, Scale n (β n) l M ((n:ℝ)^6) := by
  obtain ⟨B,_,hb⟩ := Step65.Station.sample_bound ha hβ hc ht
  obtain ⟨D,_,hd⟩ := sample_transfer_bound ha hβ hc ht
  have h₂ := (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h₆ := (tendsto_pow_atTop (α:=ℝ) (by decide : (6:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h₀ := (pivots 0 ha hi).sinh_ne
  have hz : Tendsto (fun i => Complex.sinh (atAngle (β i))) atTop
      (𝓝 (Complex.sinh (atAngle α))) :=
    (show Continuous (fun x => Complex.sinh (atAngle x)) by unfold atAngle; fun_prop).continuousAt.tendsto.comp hβ
  have ht' : ∀ᶠ i in atTop, ‖(Complex.sinh (atAngle (β i)))⁻¹‖ < (i:ℝ)^6 := by
    let r := ‖(Complex.sinh (atAngle α))⁻¹‖ + 1
    exact ((hz.inv₀ h₀).norm.eventually_lt_const (show ‖(Complex.sinh (atAngle α))⁻¹‖ < r by
      unfold r; linarith)).and (h₆.eventually (eventually_ge_atTop r)) |>.mono
        (fun _ h => h.1.trans_le h.2)
  filter_upwards [hb,hd,ht',hz.eventually_ne h₀,
    h₆.eventually (eventually_ge_atTop (exp (B+1))),h₆.eventually (eventually_ge_atTop (exp D)),
    h₆.eventually (eventually_ge_atTop (1+2*exp (2*M))),h₆.eventually (eventually_ge_atTop (4/(l/4))),
    h₂.eventually (eventually_ge_atTop 3),h₂.eventually (eventually_ge_atTop (4/l)),
    eventually_ge_atTop 2] with n hb hd hθ hne hb' hd' hs hh hn hl' hn'
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hp' : 0 < (n:ℝ) := by linarith
  change (3:ℝ) ≤ (n:ℝ)^2 at hn
  change 4/l ≤ (n:ℝ)^2 at hl'
  refine ⟨hl,hM,by omega,?_,hθ.le,hne,hs,hh,?_,?_,?_,?_⟩
  · exact (show 2*(n:ℝ) ≤ (n:ℝ)^2 by nlinarith).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)) (by decide : 2 ≤ 6))
  · field_simp
    nlinarith
  · rw [div_le_iff₀ hl] at hl'
    field_simp
    linarith
  · intro s i
    refine ⟨(B+1)*(n:ℝ),euclid_coeff (Q_leading n (s.w i)).2.le (hb s i),?_⟩
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hb' _
  intro s i j
  refine (hd s i j).trans ?_
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hd' _

theorem Actual.regular (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hi : Isolated n R k Z (Q n (s.w u)) z)
    (hc : Scale n a l M K) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M) :
    w.Regular (l/4) M K := by
  obtain ⟨B,hQ,he⟩ := hc.weight s u
  have hS : w.Strip (l/4) M K := by
    refine ⟨by linarith [hc.low],hc.high,?_,?_,by rw [h.angle,pure],by rw [h.angle];exact hc.angle,
      hc.size,hc.away⟩
    · intro i
      exact (div_le_div_of_nonneg_right (hs.lower (A.member.symm i).1) (by norm_num : (0:ℝ) ≤ 4)).trans
        (h.endpoint hz hs i).2.1
    intro i
    exact (h.endpoint hz hs i).2.2.trans (hu (A.member.symm i).1)
  refine ⟨hS,hc.large,hc.card,by rw [h.angle];exact hc.angle_ne,
    (exp_le_exp.mpr (Window.physical_heights h.factor hQ).2).trans he,?_,?_,?_,?_,h.pairs⟩
  · rw [h.transfer]
    exact T_degree_lt _ _
  · rw [h.transfer]
    exact hc.coeff s u
  · intro i j hij
    rw [h.root i,h.root j]
    exact hc.power.trans (hz.selected hs hc.low hc.square _ _ (A.member.symm.injective.ne hij))
  intro i j
  rw [h.root i]
  exact hc.power.trans (h.outside hz hs hi hc.low hc.square _ j)

end XXZ.Step70.Angles.Potential
end
