import XXZ.PhaseFourSiteBlocks
import XXZ.PhaseThreePeriodDense
import XXZ.PhaseThreeCycle

/-! Step65_station §1, (3) on individual physical characters.
Cross-multiply the two Wronskians before using the Baxter relation.
The only cancelled Baxter value is removed on a dense set of
spectral parameters and restored by continuity. -/
noncomputable section
open Complex Filter Polynomial Finset
open scoped Topology
namespace XXZ.Step61.Site.Fusion
open Step37 Step37.FcWronskian Step60.Fusion

variable {n : ℕ} {θ : FcSite n} {η u : ℂ} {x : Index n → ℂ} {τ : ℂ → ℂ}

def shift (η u : ℂ) (j : ℕ) := u+j*η
def xi (η u : ℂ) (j : ℕ) := s (shift η u j-η/2)
def weight (η u : ℂ) := 2*sinh η*sinh u/cosh u
def total (η u : ℂ) (k : ℕ) := ∑ j ∈ range k, weight η (shift η u j)
def q (η u : ℂ) (x : Index n → ℂ) (j : ℕ) := (Q n x).eval (xi η u j)
def t (η u : ℂ) (x : Index n → ℂ) (j : ℕ) := (FcWronskian.T n x).eval (xi η u j)
def rhs (η u : ℂ) (x : Index n → ℂ) (j : ℕ) :=
  total η u j * q η u x j * q η u x 0 +
    t η u x j * q η u x 0 - q η u x j * t η u x 0

theorem shift_zero (η u : ℂ) : shift η u 0 = u := by simp [shift]
theorem shift_succ (η u : ℂ) (j : ℕ) : shift η u (j+1) = shift η u j+η := by
  simp only [shift,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
theorem xi_succ (η u : ℂ) (j : ℕ) : xi η u (j+1) = s (shift η u j+η/2) := by
  rw [xi,shift_succ];congr 1;ring

theorem shift_pos (hη : 0 ≤ η.re) (hu : 0 < u.re) (j : ℕ) :
    0 < (shift η u j).re := by
  simp only [shift,add_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg hu (mul_nonneg (Nat.cast_nonneg _) hη)

theorem cosh_right (hu : 0 < u.re) : cosh u ≠ 0 := by
  have h := sinh_right (v:=2*u) (by simp;linarith)
  rw [sinh_two_mul] at h
  exact right_ne_zero_of_mul h

theorem station (hs : sinh η ≠ 0) (hu : 0 < u.re) (h : ScalarEquation n η θ x τ) :
    weight η u * (Q n x).eval (s (u+η/2)) * (Q n x).eval (s (u-η/2)) +
        (FcWronskian.T n x).eval (s (u+η/2)) * (Q n x).eval (s (u-η/2)) -
        (Q n x).eval (s (u+η/2)) * (FcWronskian.T n x).eval (s (u-η/2)) =
      weight η u * sitePower θ u := by
  have h₁ := sinh_right hu
  have h₂ := cosh_right hu
  have hd : s (u+η/2) - s (u-η/2) ≠ 0 := by
    rw [two_shifts];exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂) hs
  have he : sitePower θ u = (site n (cosh η) x).eval (s u) := by
    rw [(fcSiteCoordinates_iff n θ _ _).mp h.1]
    simp only [sitePower,s,eval_prod,eval_sub,eval_X,eval_C]
  have hw : weight η u * (1+s u) = s (u+η/2)-s (u-η/2) := by
    rw [cosh_shift,two_shifts,weight]
    field_simp
  rw [he,site_eval_rapidity _ _ _ _ (sub_ne_zero.mp hd),mul_add,
    ←mul_assoc (weight η u) (1+s u),hw,←mul_div_assoc,mul_div_cancel_left₀ _ hd]
  ring

theorem wronskian (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (h : ScalarEquation n η θ x τ) (j : ℕ) :
    rhs η u x (j+1) * q η u x j - rhs η u x j * q η u x (j+1) =
      (weight η (shift η u j)*sitePower θ (shift η u j)) * q η u x 0 := by
  have he : weight η (shift η u j) * q η u x (j+1) * q η u x j +
      t η u x (j+1) * q η u x j - q η u x (j+1) * t η u x j =
        weight η (shift η u j) * sitePower θ (shift η u j) := by
    simp only [q,t,xi_succ]
    exact station hs (shift_pos hη hu j) h
  simp only [rhs,total,sum_range_succ]
  linear_combination q η u x 0 * he

theorem balanced (hη : 0 ≤ η.re) (hu : 0 < u.re) (θ : FcSite n) :
    numeratorD θ η u * (weight η (u+η)*sitePower θ (u+η)) =
      numeratorA θ η u * (weight η u*sitePower θ u) := by
  have h := cosh_right hu
  have h' := cosh_right (u:=u+η) (by rw [add_re];linarith)
  unfold numeratorA numeratorD weight
  field_simp

theorem recurrence_at (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (h : ScalarEquation n η θ x τ) (j : ℕ) (hq : q η u x (j+1) ≠ 0) :
    numeratorD θ η (shift η u j) * rhs η u x (j+2) =
      τ (shift η u j) * normDen n η (shift η u j) * rhs η u x (j+1) -
        numeratorA θ η (shift η u j) * rhs η u x j := by
  have h₀ := wronskian hη hs hu h j
  have h₁ := wronskian hη hs hu h (j+1)
  rw [shift_succ] at h₁
  have h₂ := balanced hη (shift_pos hη hu j) θ
  have h₃ : τ (shift η u j) * normDen n η (shift η u j) * q η u x (j+1) =
      numeratorA θ η (shift η u j) * q η u x j +
        numeratorD θ η (shift η u j) * q η u x (j+2) := by
    simp only [q,show j+2=j+1+1 by omega,xi_succ,shift_succ,
      show shift η u j+η+η/2=shift η u j+3*η/2 by ring]
    exact h.2 _
  apply mul_right_cancel₀ hq
  linear_combination numeratorD θ η (shift η u j) * h₁ -
    numeratorA θ η (shift η u j) * h₀ +
    q η u x 0 * h₂ - rhs η u x (j+1) * h₃

theorem rhs_one (hs : sinh η ≠ 0) (hu : 0 < u.re) (h : ScalarEquation n η θ x τ) :
    rhs η u x 1 = weight η u * sitePower θ u := by
  unfold rhs q t
  rw [total,sum_range_one,xi_succ η u 0,xi,shift_zero]
  exact station hs hu h

theorem rhs_continuous (hη : 0 ≤ η.re) (hu : 0 < u.re) (x : Index n → ℂ) (j : ℕ) :
    ContinuousAt (fun v => rhs η v x j) u := by
  have hq (j : ℕ) : ContinuousAt (fun v => q η v x j) u := by
    unfold q xi s shift
    fun_prop
  have ht (j : ℕ) : ContinuousAt (fun v => t η v x j) u := by
    unfold t xi s shift
    fun_prop
  have hw : ContinuousAt (fun v => total η v j) u := by
    apply tendsto_finsetSum
    intro k _
    exact (show ContinuousAt (fun v => 2*sinh η*sinh (shift η v k)) u by
      unfold shift;fun_prop).div (by unfold shift;fun_prop) (cosh_right (shift_pos hη hu k))
  exact (((hw.mul (hq j)).mul (hq 0)).add ((ht j).mul (hq 0))).sub ((hq j).mul (ht 0))

theorem recurrence (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (h : ScalarEquation n η θ x τ) (hτ : AnalyticOnNhd ℂ τ Set.univ) (j : ℕ) :
    numeratorD θ η (shift η u j) * rhs η u x (j+2) =
      τ (shift η u j) * normDen n η (shift η u j) * rhs η u x (j+1) -
        numeratorA θ η (shift η u j) * rhs η u x j := by
  have hd : ∃ᶠ v in 𝓝 u, q η v x (j+1) ≠ 0 := by
    simp only [q,xi_succ,shift,show ∀ v : ℂ, v+j*η+η/2 = v+((2*j+1)*η)/2 from
      fun v => by ring]
    exact mem_closure_iff_frequently.mp
      (dense_eval ((2*j+1)*η) _ (Q_leading n x).1.ne_zero u)
  have hd' := hd.and_eventually (continuous_re.continuousAt.eventually (lt_mem_nhds hu))
  have ha : ContinuousAt (fun v => numeratorA θ η (shift η v j)) u := by
    unfold numeratorA sitePower s shift
    fun_prop
  have hb : ContinuousAt (fun v => numeratorD θ η (shift η v j)) u := by
    unfold numeratorD sitePower s shift
    fun_prop
  have hc : ContinuousAt (fun v => normDen n η (shift η v j)) u := by
    unfold normDen shift
    fun_prop
  have ht : ContinuousAt (fun v => τ (shift η v j)) u :=
    (hτ _ trivial).continuousAt.comp (f:=fun v => shift η v j) (by unfold shift;fun_prop)
  have hr := rhs_continuous hη hu x
  exact tendsto_nhds_unique_of_frequently_eq (hb.mul (hr (j+2))).tendsto
    (((ht.mul hc).mul (hr (j+1))).sub (ha.mul (hr j))).tendsto
    (hd'.mono fun _ hv => recurrence_at hη hs hv.2 h _ hv.1)

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1, (3) with all denominators d_j cleared.
This normalization uses the existing right recurrence Step60.Cycle.F. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Step37 Step37.FcWronskian Step60.Fusion

variable {n : ℕ} {θ : FcSite n} {η u : ℂ} {x : Index n → ℂ} {τ : ℂ → ℂ}

def a (η u : ℂ) (θ : FcSite n) (j : ℕ) :=
  numeratorA θ η (shift η u j) / normDen n η (shift η u j)

def d (η u : ℂ) (θ : FcSite n) (j : ℕ) :=
  numeratorD θ η (shift η u j) / normDen n η (shift η u j)

def denominators (η u : ℂ) (θ : FcSite n) (k : ℕ) := ∏ j ∈ range k, d η u θ j

def scalar (η u : ℂ) (θ : FcSite n) (τ : ℂ → ℂ) :=
  Step60.Cycle.F (fun j => τ (shift η u j)) (a η u θ) (d η u θ) 0

theorem den (n : ℕ) (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re) (j : ℕ) :
    normDen n η (shift η u j) ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ hs)
  have h := shift_pos hη hu j
  exact sinh_right (by simp;linarith)

theorem normalized (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (h : ScalarEquation n η θ x τ) (hτ : AnalyticOnNhd ℂ τ Set.univ) (j : ℕ) :
    d η u θ j * rhs η u x (j+2) =
      rhs η u x (j+1) * τ (shift η u j) - a η u θ j * rhs η u x j := by
  have hn := den n hη hs hu j
  apply mul_right_cancel₀ hn
  rw [d,Fusion.a,sub_mul,mul_right_comm (_ / _) _ (normDen _ _ _),
    div_mul_cancel₀ _ hn,mul_right_comm (_ / _) _ (normDen _ _ _),div_mul_cancel₀ _ hn]
  rw [recurrence hη hs hu h hτ]
  ring

theorem scalar_identity (hη : 0 ≤ η.re) (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (h : ScalarEquation n η θ x τ) (hτ : AnalyticOnNhd ℂ τ Set.univ) (k : ℕ) :
    denominators η u θ k * rhs η u x (k+1) =
      (weight η u * sitePower θ u) * scalar η u θ τ k := by
  have hrec := normalized hη hs hu h hτ
  induction k using Nat.twoStepInduction with
  | zero => simp [denominators,scalar,Step60.Cycle.F,rhs_one hs hu h]
  | one =>
    have he : rhs η u x 0 = 0 := by unfold rhs; simp [total,mul_comm]
    simpa only [denominators,prod_range_one,he,rhs_one hs hu h,mul_zero,sub_zero,scalar,
      Step60.Cycle.F] using hrec 0
  | more k hk hl =>
    have hF : scalar η u θ τ (k+2) = scalar η u θ τ (k+1)*τ (shift η u (k+1)) -
        d η u θ k * a η u θ (k+1)*scalar η u θ τ k := by
      rw [scalar,Step60.Cycle.F_step,Nat.zero_add,smul_eq_mul]
    have hp (l) : denominators η u θ (l+1) = denominators η u θ l * d η u θ l :=
      prod_range_succ _ _
    rw [hF,hp, mul_assoc, hrec (k+1),mul_sub,←mul_assoc,hl]
    rw [hp k]
    linear_combination -d η u θ k * a η u θ (k+1) * hk

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1. Transfer identities valid on all positive
rays to the actual ordered matrices, allowing the spectral argument
to depend on the anisotropy. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian Step60.Fusion Bethe Step60.Free.Reflection

variable {n : ℕ} {η : ℂ} {θ : FcSite n}

abbrev Matrices (n : ℕ) := ℂ → FcSite n → FcMat n
abbrev ValuesAt (n : ℕ) := ℂ → FcSite n → (Index n → ℂ) → (ℂ → ℂ) → ℂ

structure Realized (η : ℂ) (θ : FcSite n) (M : Matrices n) (f : ValuesAt n) : Prop where
  sites : ∀ r : ℝ, 0 < r → AnalyticOnNhd ℂ (M r) Set.univ
  entries : ∀ φ, Entries (fun z => M z φ)
  regular : AnalyticAt ℂ (fun z => M z θ) η
  action : ∀ r : ℝ, 0 < r → ∀ φ x τ (v : Word n → ℂ), v ≠ 0 →
    (∀ u, inhomogeneousSectorTransfer (2*n) n r φ u *ᵥ v = τ u • v) →
    ScalarEquation n r φ x τ → M r φ *ᵥ v = f r φ x τ • v

namespace Realized
variable {M N : Matrices n} {f g : ValuesAt n}

theorem add (h : Realized η θ M f) (k : Realized η θ N g) :
    Realized η θ (fun z φ => M z φ + N z φ) (fun z φ x τ => f z φ x τ + g z φ x τ) := by
  refine ⟨fun r hr φ _ => (h.sites r hr φ trivial).add (k.sites r hr φ trivial),
    fun φ i j => (h.entries φ i j).add (k.entries φ i j),h.regular.add k.regular,?_⟩
  intro r hr φ x τ v hv he hx
  rw [add_mulVec,h.action r hr φ x τ v hv he hx,k.action r hr φ x τ v hv he hx,add_smul]

theorem sub (h : Realized η θ M f) (k : Realized η θ N g) :
    Realized η θ (fun z φ => M z φ - N z φ) (fun z φ x τ => f z φ x τ - g z φ x τ) := by
  refine ⟨fun r hr φ _ => (h.sites r hr φ trivial).sub (k.sites r hr φ trivial),
    fun φ i j => (h.entries φ i j).sub (k.entries φ i j),h.regular.sub k.regular,?_⟩
  intro r hr φ x τ v hv he hx
  rw [sub_mulVec,h.action r hr φ x τ v hv he hx,k.action r hr φ x τ v hv he hx,sub_smul]

theorem mul (h : Realized η θ M f) (k : Realized η θ N g) :
    Realized η θ (fun z φ => M z φ * N z φ) (fun z φ x τ => f z φ x τ * g z φ x τ) := by
  refine ⟨fun r hr φ _ => (h.sites r hr φ trivial).mul (k.sites r hr φ trivial),?_,
    h.regular.mul k.regular,?_⟩
  · intro φ i j z
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum fun t _ => ((h.entries φ i t).mul (k.entries φ t j)) z
  intro r hr φ x τ v hv he hx
  rw [←mulVec_mulVec,k.action r hr φ x τ v hv he hx,mulVec_smul,
    h.action r hr φ x τ v hv he hx,smul_smul,mul_comm]

theorem smul (h : Realized η θ M f) (b : ℂ → FcSite n → ℂ)
    (hs : ∀ r : ℝ, 0 < r → AnalyticOnNhd ℂ (b r) Set.univ)
    (he : ∀ φ, Meromorphic (fun z => b z φ))
    (ha : AnalyticAt ℂ (fun z => b z θ) η) :
    Realized η θ (fun z φ => b z φ • M z φ) (fun z φ x τ => b z φ * f z φ x τ) := by
  refine ⟨fun r hr φ _ => (hs r hr φ trivial).smul (h.sites r hr φ trivial),
    fun φ i j => (he φ).mul (h.entries φ i j),ha.smul h.regular,?_⟩
  intro r hr φ x τ v hv ht hx
  rw [smul_mulVec,h.action r hr φ x τ v hv ht hx,smul_smul]

theorem one (η : ℂ) (θ : FcSite n) :
    Realized η θ (fun _ _ => 1) (fun _ _ _ _ => 1) := by
  refine ⟨fun _ _ _ _ => analyticAt_const,fun _ _ _ => Meromorphic.const _,analyticAt_const,?_⟩
  intros
  rw [one_mulVec,one_smul]

theorem const (η : ℂ) (θ : FcSite n) (b : ℂ) :
    Realized η θ (fun _ _ => b • 1) (fun _ _ _ _ => b) := by
  simpa only [mul_one] using (one η θ).smul (fun _ _ => b) (fun _ _ _ _ => analyticAt_const)
    (fun _ => Meromorphic.const _) analyticAt_const

theorem coeff {P : Formula n} (hP : UnscaledRead P) (hη : Eligible P η θ) (i : Index n) :
    Realized η θ (fun z φ => recovered P (z,φ) i) (fun _ _ x _ => x i) := by
  refine ⟨fun r _ => applied_sites _ _,applied_entries _,hη.2 i,?_⟩
  intro r hr φ x τ v hv he hx
  change applied (P i) r φ *ᵥ v = _
  rw [applied_action _ he]
  exact congrArg (fun a : ℂ => a • v) (congrFun (hP.positive hr ⟨v,hv,he⟩ hx) i)

theorem zero (h : Realized η θ M f)
    (h0 : ∀ r : ℝ, 0 < r → ∀ φ x τ, ScalarEquation n r φ x τ →
      AnalyticOnNhd ℂ τ Set.univ → f r φ x τ = 0) : M η θ = 0 := by
  have hreal (r : ℝ) (hr : 0 < r) : M r θ = 0 := by
    obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hr (paired_physical n hr)
    have hs := h.sites r hr
    have hc : IsClosed {φ | M r φ = 0} :=
      isClosed_eq (continuous_iff_continuousAt.mpr fun φ => (hs φ trivial).continuousAt) continuous_const
    have hz : M r =ᶠ[𝓝 0] 0 := by
      refine mem_of_superset hp (closure_minimal ?_ hc)
      rintro φ ⟨v,w,t,hv,hw,hs,ht,he,he'⟩
      apply zero_of_span _ v (fc_joint_basis _ v w hv hw he')
      intro i
      obtain ⟨τ,ha,hb⟩ := physical_equation hr (hv i) (hs i) (ht i) (he i)
      have hn : sinh (r:ℂ) ≠ 0 := by
        rw [←ofReal_sinh,ofReal_ne_zero];exact (Real.sinh_pos_iff.mpr hr).ne'
      rw [h.action r hr φ (w i) τ _ (hv i) hb ha,
        h0 r hr φ _ _ ha (analytic_spectrum hn (hv i) hb),zero_smul]
    exact congrFun (hs.eq_of_eventuallyEq analyticOnNhd_const hz) θ
  have hm (i j : Word n) : ∀ᶠ z in 𝓝[≠] η, M z θ i j = 0 :=
    ray (h.entries θ i j) (fun r hr => by change M r θ i j = 0;rw [hreal r hr];rfl) η
  have hz : ∀ᶠ z in 𝓝[≠] η, M z θ = 0 := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hm i)] with z he
    exact Matrix.ext he
  exact tendsto_nhds_unique (h.regular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono fun _ e => e.symm))

end Realized
end XXZ.Step61.Site.Fusion

end

/-! A spectral value may be shifted by any integer multiple of η.
The regularity along the real rays and at the target suffices. -/
noncomputable section
open Matrix Complex Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian Step60.Fusion Bethe Step60.Free.Reflection

variable {n : ℕ} {η u : ℂ} {θ : FcSite n} {P : Formula n}

private theorem moving_gate {I : Type*} [DecidableEq I] (i j : I) {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (w : ℂ → SpinAmplitudes I) (hw : ∀ x, Meromorphic (fun z => w z x)) (x : I → Bool) :
    Meromorphic (fun z => localR i j z (f z) (w z) x) := by
  have hs : Meromorphic sinh := fun _ => analyticAt_sinh.meromorphicAt
  by_cases h : x i = x j
  · simp only [localR,ite_eq_left h]
    have ha : Meromorphic (fun z => sinh (f z+z)) :=
      fun z => (analyticAt_sinh.comp ((hf z).add analyticAt_id)).meromorphicAt
    exact (ha.div hs).mul (hw x)
  have ha : Meromorphic (fun z => sinh (f z)) :=
    fun z => (analyticAt_sinh.comp (hf z)).meromorphicAt
  simp only [localR,ite_eq_right h,swapSpin]
  exact ((ha.div hs).mul (hw x)).add (hw _)

private theorem moving_row {I : Type*} [DecidableEq I] (i : I) (δ : I → ℂ) (bs : List I)
    {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, Meromorphic (fun z => w z x)) (x : I → Bool) :
    Meromorphic (fun z => inhomogeneousSpinRow i z δ bs (f z) (w z) x) := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let v := fun z => localR i j z (f z+δ j) (w z)
    have hv : ∀ x, Meromorphic (fun z => v z x) :=
      moving_gate i j (f:=fun z => f z+δ j) (fun z => (hf z).add analyticAt_const) w hw
    exact moving_gate i j (f:=fun z => f z-δ j) (fun z => (hf z).sub analyticAt_const)
      (fun z => inhomogeneousSpinRow i z δ bs (f z) (v z)) (ih v hv) x

theorem Realized.moving (hs : sinh η ≠ 0) (θ : FcSite n) (u : ℂ) (j : ℕ) :
    Realized η θ (fun z φ => inhomogeneousSectorTransfer (2*n) n z φ (shift z u j))
      (fun z _ _ τ => τ (shift z u j)) := by
  have h (z : ℂ) : AnalyticAt ℂ (fun t => shift t u j) z := by unfold shift;fun_prop
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ _ he _ => he _⟩
  · intro r hr φ _
    exact applied_sites (n:=n) (.var (.inr (.inr (shift r u j)))) r φ trivial
  · intro φ s t
    have he (b : Bool) := moving_row none (Option.elim' 0 φ)
      ((List.ofFn (id : Fin (2*n) → Fin (2*n))).map some) h
      (fun _ => auxKet b (basisAmplitude t)) (fun _ => Meromorphic.const _) (addAux b (sectorBits s))
    exact (he false).add (he true)
  apply Bethe.matrix_analyticAt_of_entries
  exact Step60.Free.Physical.entry n (η:=id) analyticAt_id hs
    (δ:=fun _ => θ) analyticAt_const (u:=fun z => shift z u j) (h η)

def evaluate (n : ℕ) : (k : ℕ) → ℂ → (Fin k → FcMat n) → ℂ → FcMat n
  | 0,b,_,_ => b • 1
  | k+1,b,B,y => y • evaluate n k b (fun j => B j.succ) y + B 0

theorem Realized.eval (k : ℕ) (b : ℂ)
    {B : Fin k → Matrices n} {x : Fin k → ValuesAt n}
    (h : ∀ j, Realized η θ (B j) (x j))
    (v : ℂ → ℂ) (hv : ∀ z, AnalyticAt ℂ v z) :
    Realized η θ (fun z φ => evaluate n k b (fun j => B j z φ) (v z))
      (fun z φ y τ => (input k b (fun j => x j z φ y τ)).eval (v z)) := by
  induction k with
  | zero => simp only [evaluate,input,eval_C];exact Realized.const _ _ _
  | succ k ih =>
    simp only [evaluate,input,eval_add,eval_mul,eval_X,eval_C]
    have hh := ih (B:=fun j => B j.succ) (x:=fun j => x j.succ) (fun j => h j.succ)
    exact (hh.smul (fun z _ => v z) (fun _ _ _ _ => analyticAt_const)
      (fun _ z => (hv z).meromorphicAt) (hv η)).add (h 0)

def Qmat (P : Formula n) (u : ℂ) (j : ℕ) : Matrices n := fun z φ =>
  evaluate n n 1 (recovered P (z,φ) ∘ Sum.inl) (xi z u j)
def Tmat (P : Formula n) (u : ℂ) (j : ℕ) : Matrices n := fun z φ =>
  evaluate n n 0 (recovered P (z,φ) ∘ Sum.inr) (xi z u j)

theorem Realized.qmat (hP : UnscaledRead P) (hη : Eligible P η θ) (u : ℂ) (j : ℕ) :
    Realized η θ (Qmat P u j) (fun z _ x _ => q z u x j) :=
  Realized.eval n 1 (B:=fun k z φ => recovered P (z,φ) (.inl k))
    (x:=fun k _ _ x _ => x (.inl k)) (fun k => coeff hP hη (.inl k))
    (fun z => xi z u j) (fun _ => by unfold xi s shift;fun_prop)

theorem Realized.tmat (hP : UnscaledRead P) (hη : Eligible P η θ) (u : ℂ) (j : ℕ) :
    Realized η θ (Tmat P u j) (fun z _ x _ => t z u x j) :=
  Realized.eval n 0 (B:=fun k z φ => recovered P (z,φ) (.inr k))
    (x:=fun k _ _ x _ => x (.inr k)) (fun k => coeff hP hη (.inr k))
    (fun z => xi z u j) (fun _ => by unfold xi s shift;fun_prop)

end XXZ.Step61.Site.Fusion

end

/-! Meromorphic normalizing factors of the finite recurrence.
No restriction is imposed on the ordered complex site shifts. -/
noncomputable section
open Complex Matrix Polynomial Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian Step60.Fusion Bethe

variable {n : ℕ} {η u : ℂ} {θ : FcSite n} {P : Formula n} {k : ℕ}

structure Coefficient (η : ℂ) (θ : FcSite n) (b : ℂ → FcSite n → ℂ) : Prop where
  sites : ∀ r : ℝ, 0 < r → AnalyticOnNhd ℂ (b r) Set.univ
  entries : ∀ φ, Meromorphic (fun z => b z φ)
  regular : AnalyticAt ℂ (fun z => b z θ) η

namespace Coefficient
variable {b c : ℂ → FcSite n → ℂ}

theorem mul (hb : Coefficient η θ b) (hc : Coefficient η θ c) :
    Coefficient η θ (fun z φ => b z φ * c z φ) :=
  ⟨fun r hr φ _ => (hb.sites r hr φ trivial).mul (hc.sites r hr φ trivial),
    fun φ => (hb.entries φ).mul (hc.entries φ),hb.regular.mul hc.regular⟩

theorem div (hb : Coefficient η θ b) (hc : Coefficient η θ c)
    (hn : c η θ ≠ 0) (hr : ∀ r : ℝ, 0 < r → ∀ φ, c r φ ≠ 0) :
    Coefficient η θ (fun z φ => b z φ / c z φ) :=
  ⟨fun r hr' φ _ => (hb.sites r hr' φ trivial).div (hc.sites r hr' φ trivial) (hr r hr' φ),
    fun φ => (hb.entries φ).div (hc.entries φ),hb.regular.div hc.regular hn⟩

theorem fixed (θ : FcSite n) (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) :
    Coefficient η θ (fun z _ => f z) :=
  ⟨fun _ _ _ _ => analyticAt_const,fun _ z => (hf z).meromorphicAt,hf η⟩

theorem site (θ : FcSite n) (v : ℂ → ℂ) (hv : ∀ z, AnalyticAt ℂ v z) :
    Coefficient η θ (fun z φ => sitePower φ (v z)) := by
  have hφ (φ : FcSite n) (z : ℂ) : AnalyticAt ℂ (fun w => sitePower φ (v w)) z :=
    Finset.analyticAt_fun_prod _ fun _ _ => ((analyticAt_sinh.comp (hv z)).pow 2).sub analyticAt_const
  refine ⟨?_,fun φ z => (hφ φ z).meromorphicAt,hφ _ _⟩
  intro r _ φ _
  exact Finset.analyticAt_fun_prod _ fun k _ =>
    analyticAt_const.sub ((analyticAt_sinh.comp (Chart.Family.get (a:=id) analyticAt_id k)).pow 2)

theorem w (θ : FcSite n) (hu : 0 < u.re) (j : ℕ) (hc : cosh (shift η u j) ≠ 0) :
    Coefficient η θ (fun z _ => weight z (shift z u j)) := by
  exact (fixed θ (fun z => 2*sinh z*sinh (shift z u j)) (fun _ => by unfold shift;fun_prop)).div
    (fixed θ (fun z => cosh (shift z u j)) (fun _ => by unfold shift;fun_prop)) hc
    (fun _ hr _ => cosh_right (shift_pos (by simpa using hr.le) hu _))

theorem sum (θ : FcSite n) (hu : 0 < u.re)
    (hc : ∀ j < k, cosh (shift η u j) ≠ 0) :
    Coefficient η θ (fun z _ => total z u k) := by
  have h := fun j hj => w θ hu j (hc j (mem_range.mp hj))
  exact ⟨fun r hr φ _ => (range k).analyticAt_fun_sum (fun j hj => (h j hj).sites r hr φ trivial),
    fun φ z => MeromorphicAt.fun_sum (fun j hj => (h j hj).entries φ z),
    (range k).analyticAt_fun_sum (fun j hj => (h j hj).regular)⟩

theorem den_inv (θ : FcSite n) (hu : 0 < u.re)
    (j : ℕ) (hn : normDen n η (shift η u j) ≠ 0) :
    Coefficient η θ (fun z _ => 1 / normDen n z (shift z u j)) := by
  refine (fixed θ (fun _ => 1) (fun _ => analyticAt_const)).div
    (fixed θ (fun z => normDen n z (shift z u j)) (fun _ => by unfold normDen shift;fun_prop)) hn ?_
  intro r hr _
  exact den n (by simpa using hr.le) (sinh_right (by simpa using hr)) hu j

theorem up (θ : FcSite n) (hu : 0 < u.re)
    (j : ℕ) (hn : normDen n η (shift η u j) ≠ 0) :
    Coefficient η θ (fun z φ => Fusion.a z u φ j) := by
  have h := (fixed (η:=η) θ (fun z => 2*sinh (shift z u j+z)*cosh (shift z u j))
    (fun _ => by unfold shift;fun_prop)).mul
    (site θ (fun z => shift z u j+z) (fun _ => by unfold shift;fun_prop))
  simpa only [div_eq_mul_inv,one_mul,Fusion.a,Fusion.d,numeratorA,numeratorD] using h.mul (den_inv θ hu j hn)

theorem down (θ : FcSite n) (hu : 0 < u.re)
    (j : ℕ) (hn : normDen n η (shift η u j) ≠ 0) :
    Coefficient η θ (fun z φ => Fusion.d z u φ j) := by
  have h := (fixed (η:=η) θ (fun z => 2*sinh (shift z u j)*cosh (shift z u j+z))
    (fun _ => by unfold shift;fun_prop)).mul
    (site θ (fun z => shift z u j) (fun _ => by unfold shift;fun_prop))
  simpa only [div_eq_mul_inv,one_mul,Fusion.a,Fusion.d,numeratorA,numeratorD] using h.mul (den_inv θ hu j hn)

theorem product (θ : FcSite n) (hu : 0 < u.re)
    (hn : ∀ j < k, normDen n η (shift η u j) ≠ 0) :
    Coefficient η θ (fun z φ => denominators z u φ k) := by
  have h := fun j hj => down θ hu j (hn j (mem_range.mp hj))
  exact ⟨fun r hr φ _ => (range k).analyticAt_fun_prod (fun j hj => (h j hj).sites r hr φ trivial),
    fun φ z => MeromorphicAt.fun_prod (fun j hj => (h j hj).entries φ z),
    (range k).analyticAt_fun_prod (fun j hj => (h j hj).regular)⟩

end Coefficient

theorem Realized.scale {b : ℂ → FcSite n → ℂ} {M : Matrices n} {f : ValuesAt n}
    (h : Realized η θ M f) (hb : Coefficient η θ b) :
    Realized η θ (fun z φ => b z φ • M z φ) (fun z φ x τ => b z φ * f z φ x τ) :=
  h.smul b hb.sites hb.entries hb.regular

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1, formula (3), on the actual physical space.
The anisotropy can be complex and the sites are arbitrary. -/
noncomputable section
open Complex Matrix Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Step37 Step37.FcWronskian Step60.Fusion Bethe

variable {n k : ℕ} {P : Formula n} {η u : ℂ} {θ : FcSite n}

def fused (u : ℂ) (k : ℕ) : Matrices n := fun z φ =>
  Step60.Cycle.F (fun j => inhomogeneousSectorTransfer (2*n) n z φ (shift z u j))
    (a z u φ) (d z u φ) 0 k

def products (P : Formula n) (u : ℂ) (j : ℕ) : Matrices n := fun z φ =>
  total z u j • Qmat P u j z φ * Qmat P u 0 z φ +
    Tmat P u j z φ * Qmat P u 0 z φ - Qmat P u j z φ * Tmat P u 0 z φ

theorem realized_fused (hs : sinh η ≠ 0) (hu : 0 < u.re)
    (hn : ∀ j < k, normDen n η (shift η u j) ≠ 0) :
    Realized η θ (fused u k) (fun z φ _ τ => scalar z u φ τ k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact Realized.one _ _
  | one => exact Realized.moving hs θ u 0
  | more k hk hl =>
    have hp := (Coefficient.down θ hu k (hn k (by omega))).mul
      (Coefficient.up θ hu (k+1) (hn _ (by omega)))
    have he : fused (n:=n) u (k+2) = fun z φ =>
        fused u (k+1) z φ * inhomogeneousSectorTransfer (2*n) n z φ (shift z u (k+1)) -
          (d z u φ k * a z u φ (k+1)) • fused u k z φ := by
      funext z φ
      rw [fused,Step60.Cycle.F_step,Nat.zero_add]
      rfl
    have hf : (fun z (φ : FcSite n) (_ : Index n → ℂ) τ => scalar z u φ τ (k+2)) =
        fun z φ _ τ => scalar z u φ τ (k+1) * τ (shift z u (k+1)) -
          (d z u φ k * a z u φ (k+1)) * scalar z u φ τ k := by
      funext z φ _ τ
      rw [scalar,Step60.Cycle.F_step,Nat.zero_add,smul_eq_mul]
    rw [he,hf]
    exact ((hl (fun i hi => hn i (by omega))).mul (Realized.moving hs θ u (k+1))).sub
      ((hk (fun i hi => hn i (by omega))).scale hp)

theorem realized_products (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hu : 0 < u.re) (hc : ∀ j < k, cosh (shift η u j) ≠ 0) :
    Realized η θ (products P u k) (fun z _ x _ => rhs z u x k) := by
  have hQ := Realized.qmat hP hη u
  have hT := Realized.tmat hP hη u
  exact ((((hQ k).scale (Coefficient.sum θ hu hc)).mul (hQ 0)).add
    ((hT k).mul (hQ 0))).sub ((hQ k).mul (hT 0))

theorem matrix_identity (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hu : 0 < u.re) (hn : ∀ j < k, normDen n η (shift η u j) ≠ 0)
    (hc : ∀ j ≤ k, cosh (shift η u j) ≠ 0) :
    denominators η u θ k • products P u (k+1) η θ =
      (weight η u * sitePower θ u) • fused u k η θ := by
  have hL := (realized_products hP hη hu (k:=k+1)
    (fun j h => hc j (Nat.le_of_lt_succ h))).scale (Coefficient.product θ hu hn)
  have h₀ : Coefficient η θ (fun z _ => weight z u) := by
    simpa only [shift_zero] using Coefficient.w θ hu 0 (hc 0 (by omega))
  have hR := (realized_fused hη.1 hu hn (θ:=θ)).scale
    (h₀.mul (Coefficient.site θ (fun _ => u) (fun _ => analyticAt_const)))
  apply sub_eq_zero.mp
  apply (hL.sub hR).zero
  intro r hr φ x τ hx ht
  exact sub_eq_zero.mpr (scalar_identity (by simpa using hr.le)
    (sinh_right (by simpa using hr)) hu hx ht k)

theorem formula (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hu : 0 < u.re) (hn : ∀ j < k, normDen n η (shift η u j) ≠ 0)
    (hc : ∀ j ≤ k, cosh (shift η u j) ≠ 0)
    (hd : ∀ j < k, d η u θ j ≠ 0) :
    products P u (k+1) η θ = (weight η u * sitePower θ u / denominators η u θ k) •
      fused u k η θ := by
  have hD : denominators η u θ k ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => hd i (mem_range.mp hi)
  apply smul_right_injective _ hD
  dsimp only
  rw [matrix_identity hP hη hu hn hc,smul_smul,←mul_div_assoc,mul_div_cancel_left₀ _ hD]

end XXZ.Step61.Site.Fusion

end


