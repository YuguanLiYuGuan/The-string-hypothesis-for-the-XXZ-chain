import XXZ.PhaseFourSiteFusionContract
import XXZ.PhaseFourStationJet
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Step69_induct §6 and Step70_fusion §1.1. Fix d=M+1 and use the
same two ordered passes for every spectral parameter off the imaginary
axis. The shifted zeros of cosh form a countable set. The argument w and the initial spectral parameter u satisfy
w = 2u+Mη. In particular the scalar here is sinh(w)/(2c₀c_M). -/
noncomputable section
open Complex Filter Finset Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Bethe Step33 Step37 Step37.FcWronskian

variable {n : ℕ} {η u : ℂ} {P : Formula n}

def transfer (n M : ℕ) (η u : ℂ) : FcMat n :=
  (sinh (2*u+M*η) / (2*cosh u*cshift η u M)) • auxTrace M η u 0

theorem amplitude_homogeneous (n M : ℕ) (η : ℂ) (hu : 0 < u.re) :
    amplitude M η u (0:FcSite n) = (2*sinh η) • transfer n M η u := by
  rw [amplitude,transfer,smul_smul,weight,sinh_two_mul]
  congr 1
  have hs := Step60.Fusion.sinh_right hu
  have hc := cosh_right hu
  field_simp

theorem analytic_pass {I : Type} [DecidableEq I] (M : ℕ) (η : ℂ) (l : List I)
    (v : ℂ → I → ℂ) (hv : ∀ i, AnalyticAt ℂ (fun z => v z i) u)
    (w : ℂ → Aux I) (hw : ∀ i x, AnalyticAt ℂ (fun z => w z i x) u) (i : ℕ) (x : I → Bool) :
    AnalyticAt ℂ (fun z => pass M η (v z) l (w z) i x) u := by
  induction l generalizing i x with
  | nil => exact hw i x
  | cons a l ih =>
    simp only [pass,gate]
    split_ifs <;> fun_prop

theorem sinh_off (hu : u.re ≠ 0) : sinh u ≠ 0 := by
  rcases hu.lt_or_gt with h|h
  · simpa using Step60.Fusion.sinh_right (v:=-u) (by simpa)
  exact Step60.Fusion.sinh_right h

theorem cosh_off (hu : u.re ≠ 0) : cosh u ≠ 0 := by
  rcases hu.lt_or_gt with h|h
  · simpa using cosh_right (u:=-u) (by simpa)
  exact cosh_right h

theorem shift_off (hi : η.re=0) (hu : u.re ≠ 0) (k : ℕ) : (shift η u k).re ≠ 0 := by
  simpa [shift,hi] using hu

def domain (η : ℂ) := {z : ℂ | ∀ j, cshift η z j ≠ 0}

theorem domain_connected (η : ℂ) : IsPreconnected (domain η) := by
  have hn : (domain η)ᶜ.Countable := by
    apply (Set.countable_range (fun p : ℕ × ℤ =>
      ((2*(p.2:ℂ)+1)*Real.pi/2)/I - p.1*η)).mono
    intro z hz
    change ¬∀ j, cshift η z j ≠ 0 at hz
    push Not at hz
    obtain ⟨j,hj⟩ := hz
    rw [cshift,←cos_mul_I,cos_eq_zero_iff] at hj
    obtain ⟨k,hk⟩ := hj
    exact ⟨(j,k),by simp only [←hk,mul_div_cancel_right₀ _ I_ne_zero,shift,add_sub_cancel_right]⟩
  simpa using (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hn).2

theorem in_domain (hi : η.re=0) (hu : u.re ≠ 0) : u ∈ domain η :=
  fun j => cosh_off (shift_off hi hu j)

theorem analytic_transfer (M : ℕ) (hn : u ∈ domain η)
    (s t : Word n) : AnalyticAt ℂ (fun z => transfer n M η z s t) u := by
  have ha (j : ℕ) : AnalyticAt ℂ (fun z => cshift η z j) u := by
    unfold cshift shift
    fun_prop
  have h₀ : cosh u ≠ 0 := by simpa [cshift,shift_zero] using hn 0
  have hL (j : ℕ) : AnalyticAt ℂ (fun z => leftD (cshift η z) M j) u :=
    Finset.analyticAt_fun_prod _ fun k _ => (ha _).div (ha _) (hn _)
  have hR (j : ℕ) : AnalyticAt ℂ (fun z => rightD (cshift η z) M j) u :=
    Finset.analyticAt_fun_prod _ fun k _ => (ha _).div (ha _) (hn _)
  have hT (k j : ℕ) (x : Fin (2*n) → Bool) : AnalyticAt ℂ
      (fun z => middle M η z 0 k t j x) u :=
    ((hL j).mul (hR k)).mul (analytic_pass M η (order (2*n)).reverse
      (fun z i => z+(0:FcSite n) i) (fun i => by fun_prop)
      (fun _ => ket k t) (fun _ _ => analyticAt_const) j x)
  simp only [transfer,Matrix.smul_apply,smul_eq_mul,auxTrace]
  apply AnalyticAt.mul
  · exact (show AnalyticAt ℂ (fun z => sinh (2*z+M*η)) u by fun_prop).div
      ((analyticAt_const.mul analyticAt_cosh).mul (ha M)) (mul_ne_zero
        (mul_ne_zero two_ne_zero h₀) (hn M))
  exact Finset.analyticAt_fun_sum _ fun k _ => analytic_pass M η (order (2*n))
    (fun z i => z-(0:FcSite n) i) (fun i => by fun_prop)
    (fun z => middle M η z 0 k t) (hT k) _ (sectorBits s)

set_option maxHeartbeats 900000 in
theorem analytic_products (M : ℕ) (hn : u ∈ domain η) (P : Formula n)
    (s t : Word n) : AnalyticAt ℂ (fun z => products P z M η 0 s t) u := by
  have ht : AnalyticAt ℂ (fun z => total η z M) u := by
    apply Finset.analyticAt_fun_sum
    intro k _
    have h : AnalyticAt ℂ (fun z => shift η z k) u := by unfold shift;fun_prop
    exact (analyticAt_const.mul (analyticAt_sinh.comp h)).div (analyticAt_cosh.comp h)
      (hn k)
  have ha (k : ℕ) (b : ℂ) (B : Fin n → FcMat n) (i j : Word n) :
      AnalyticAt ℂ (fun z => evaluate n n b B (xi η z k) i j) u := by
    simp_rw [←entry_eval,←Polynomial.coe_aeval_eq_eval]
    exact (show AnalyticAt ℂ (fun z => xi η z k) u by unfold xi shift FcWronskian.s;fun_prop).aeval_polynomial _
  simp only [products,Qmat,Tmat,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  exact AnalyticAt.sub (AnalyticAt.add (Finset.analyticAt_fun_sum _ fun _ _ =>
    (ht.mul (ha _ _ _ _ _)).mul (ha _ _ _ _ _)) (Finset.analyticAt_fun_sum _ fun _ _ =>
    (ha _ _ _ _ _).mul (ha _ _ _ _ _))) (Finset.analyticAt_fun_sum _ fun _ _ =>
    (ha _ _ _ _ _).mul (ha _ _ _ _ _))

theorem contour : ∃ᶠ z in 𝓝[≠] (log 4), ‖exp z‖=4 := by
  have ht : Tendsto (fun x : ℝ => log 4+x*I) (𝓝[≠] 0) (𝓝[≠] (log 4)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show ContinuousAt (fun x : ℝ => log 4+x*I) 0 by fun_prop).continuousWithinAt
        (s:={(0:ℝ)}ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ≠ 0 := hx
    simp [this]
  intro h
  obtain ⟨x,hx⟩ := (ht.eventually h).exists
  apply hx
  rw [norm_exp]
  simp [log_re,Real.exp_log (by norm_num : (0:ℝ)<4)]

theorem products_offAxis (hP : UnscaledRead P) (he : Eligible P η 0) (hi : η.re=0)
    (hu : u.re ≠ 0) (M : ℕ) :
    products P u (M+1) η 0 = (2*sinh η) • transfer n M η u := by
  let D := domain η
  have hd := domain_connected η
  have hl : log 4 ∈ D := by
    have hh : ‖exp (log 4)‖=4 := by rw [exp_log (by norm_num),norm_ofNat]
    exact in_domain hi (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (center_bounds hh).1).ne'
  ext i j
  have ha : AnalyticOnNhd ℂ (fun z => products P z (M+1) η 0 i j) D :=
    fun _ hz => analytic_products _ hz P i j
  have hb : AnalyticOnNhd ℂ (fun z => ((2*sinh η) • transfer n M η z) i j) D :=
    fun _ hz => analyticAt_const.mul (analytic_transfer _ hz i j)
  refine ha.eqOn_of_preconnected_of_frequently_eq hb hd hl ?_ (in_domain hi hu)
  apply contour.mono
  intro z hz
  have hp : 0 < z.re := lt_of_lt_of_le (by norm_num) (center_bounds hz).1
  have ht : ∀ i, ‖(0:FcSite n) i‖ ≤ 1/8 := fun i => by norm_num
  rw [(hierarchy hi he.1 ht).products hP he hi ht hz,amplitude_homogeneous _ _ _ hp]

end XXZ.Step61.Site.Fusion
end


/-! The fixed finite transfer on each actual homogeneous column. -/
noncomputable section
open Complex Polynomial Matrix
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian Step65.Det Step65.Ray
variable {n : ℕ} {η u : ℂ} {a : ℝ} {P : Formula n}
  {v : Word n → ℂ} {w : Index n → ℂ}

theorem evaluate_action (k : ℕ) (b y : ℂ) (B : Fin k → FcMat n) (x : Fin k → ℂ)
    (h : ∀ j, B j *ᵥ v = x j • v) :
    evaluate n k b B y *ᵥ v = (input k b x).eval y • v := by
  induction k with
  | zero => rw [evaluate,input,eval_C,smul_mulVec,one_mulVec]
  | succ k ih =>
    rw [evaluate,input,eval_add,eval_mul,eval_X,eval_C,add_mulVec,smul_mulVec,h,
      ih (fun j => B j.succ) (fun j => x j.succ) (fun j => h _),smul_smul,add_smul]

set_option maxHeartbeats 600000 in
theorem products_action (hw : ∀ j, recovered P (η,0) j *ᵥ v = w j • v) (u : ℂ) (j : ℕ) :
    products P u j η 0 *ᵥ v = rhs η u w j • v := by
  have ha (k : ℕ) : Qmat P u k η 0 *ᵥ v = q η u w k • v :=
    evaluate_action n 1 _ _ (w ∘ Sum.inl) (fun k => hw (.inl k))
  have hb (k : ℕ) : Tmat P u k η 0 *ᵥ v = t η u w k • v :=
    evaluate_action n 0 _ _ (w ∘ Sum.inr) (fun k => hw (.inr k))
  rw [products,rhs,sub_mulVec,add_mulVec]
  rw [←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,ha,hb,
    smul_mulVec,mulVec_smul,mulVec_smul,mulVec_smul,ha,hb]
  simp only [smul_smul,add_smul,sub_smul,mul_assoc,mul_comm,mul_left_comm]

theorem transfer_action (hp : Pivots n η) (hi : η.re=0)
    (hw : ∀ j, EvalAt η v (fun p => p.w j) (w j)) (hu : u.re ≠ 0) (M : ℕ) :
    transfer n M η u *ᵥ v = (rhs η u w (M+1)/(2*sinh η)) • v := by
  obtain ⟨P,hr,he⟩ := regular_read n
  have he' := he η hp.sinh_ne (pivot_all hp) 0
  have hh := products_action (Step65.Station.action hr he' hw) u (M+1)
  rw [products_offAxis hr he' hi hu,smul_mulVec] at hh
  apply smul_right_injective _ (mul_ne_zero two_ne_zero hp.sinh_ne)
  dsimp only
  rw [hh,smul_smul,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hp.sinh_ne)]

theorem actual_transfer (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (i : Word n) (hu : u.re ≠ 0) (M : ℕ) :
    transfer n M (atAngle a) u *ᵥ column d.H i (atAngle a) =
      (rhs (atAngle a) u (d.w i) (M+1)/(2*sinh (atAngle a))) • column d.H i (atAngle a) :=
  transfer_action (pivots n ha hi) (Step65.Ray.pure a) (d.coordinates i) hu M

end XXZ.Step61.Site.Fusion
end




