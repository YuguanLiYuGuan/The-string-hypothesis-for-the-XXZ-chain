import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! Port from ../lean/XXZ/ (4.19). Only the definitions of transferLoopIntegral
    in TransferWinding and spectrumDiskCount in SpectrumDiskHomotopy are needed.
    The proof is ScalarTQWinding and FusionWronskianRootShell. -/
noncomputable section
namespace XXZ
open Polynomial Metric

/-- Energy roots are counted with algebraic multiplicity. -/
def spectrumDiskCount (p : ℂ[X]) (c : ℂ) (r : ℝ) : ℕ := by
  classical
  exact (p.roots.filter (fun y => y ∈ ball c r)).card

def transferLoopIntegral {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (T : ℝ → A) (a b : ℝ) := ∫ s in a..b, deriv T s * Ring.inverse (T s)

end XXZ
end

noncomputable section
open Complex
namespace XXZ.ScalarTQ

def circle (s : ℝ) : ℂ := 1/2 * exp ((s:ℂ)*I)

@[simp] theorem norm_circle (s : ℝ) : ‖circle s‖ = 1/2 := by
  simp [circle,norm_exp_ofReal_mul_I]

theorem circle_end : circle (2*Real.pi) = circle 0 := by simp [circle,exp_two_pi_mul_I]

def period : ℂ := 2*(Real.pi:ℂ)*I

/-- A smooth logarithm along the lifted angular coordinate records the signed winding number. -/
def Winds (f : ℂ → ℂ) (k : ℤ) : Prop := ∃ F : ℝ → ℂ, ContDiff ℝ 1 F ∧
  (∀ s, f (circle s) = exp (F s)) ∧ F (2*Real.pi)-F 0 = period*k

theorem Winds.congr {f g : ℂ → ℂ} {k : ℤ} (hf : Winds f k)
    (h : ∀ s, f (circle s) = g (circle s)) : Winds g k := by
  obtain ⟨F,hF,he,hk⟩ := hf
  exact ⟨F,hF,fun s => (h s).symm.trans (he s),hk⟩

theorem Winds.smooth {f : ℂ → ℂ} {k : ℤ} (hf : Winds f k) : ContDiff ℝ 1 (fun s => f (circle s)) := by
  obtain ⟨F,hF,he,_⟩ := hf
  exact (funext he).symm ▸ hF.cexp

theorem Winds.nonzero {f : ℂ → ℂ} {k : ℤ} (hf : Winds f k) (s : ℝ) : f (circle s) ≠ 0 := by
  obtain ⟨F,_,he,_⟩ := hf
  rw [he]; exact exp_ne_zero _

theorem Winds.mul {f g : ℂ → ℂ} {k l : ℤ} (hf : Winds f k) (hg : Winds g l) :
    Winds (fun z => f z*g z) (k+l) := by
  obtain ⟨F,hF,eF,kF⟩ := hf
  obtain ⟨G,hG,eG,kG⟩ := hg
  refine ⟨fun s => F s+G s,hF.add hG,fun s => by simp [eF,eG,exp_add],?_⟩
  push_cast; linear_combination kF+kG

theorem Winds.div {f g : ℂ → ℂ} {k l : ℤ} (hf : Winds f k) (hg : Winds g l) :
    Winds (fun z => f z/g z) (k-l) := by
  obtain ⟨F,hF,eF,kF⟩ := hf
  obtain ⟨G,hG,eG,kG⟩ := hg
  refine ⟨fun s => F s-G s,hF.sub hG,fun s => by simp [eF,eG,exp_sub],?_⟩
  push_cast; linear_combination kF-kG

theorem constant {a : ℂ} (ha : a≠0) : Winds (fun _ => a) 0 :=
  ⟨fun _ => log a,contDiff_const,fun _ => (exp_log ha).symm,by simp⟩

theorem Winds.pow {f : ℂ → ℂ} {k : ℤ} (hf : Winds f k) (m : ℕ) :
    Winds (fun z => (f z)^m) ((m:ℤ)*k) := by
  induction m with
  | zero => simpa using constant one_ne_zero
  | succ m ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem winds_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ) (k : ι → ℤ)
    (h : ∀ i ∈ s, Winds (f i) (k i)) : Winds (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant one_ne_zero
  | insert a s ha ih =>
    simpa [ha] using (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem circle_winds : Winds id 1 := by
  refine ⟨fun s : ℝ => log (1/2:ℂ)+(s:ℂ)*I,?_,?_,?_⟩
  · exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · intro s; change _ = exp (_+_); rw [exp_add,exp_log (by norm_num : (1/2:ℂ)≠0)]; rfl
  · simp [period]

theorem winds_slit (f : ℂ → ℂ) (h : ContDiff ℝ 1 (fun s => f (circle s)))
    (hs : ∀ s, f (circle s) ∈ slitPlane) : Winds f 0 := by
  refine ⟨fun s => log (f (circle s)),?_,fun s => (exp_log (slitPlane_ne_zero (hs s))).symm,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    exact ((contDiffAt_log (hs s)).restrict_scalars ℝ).comp s h.contDiffAt
  · simp [circle_end]

/-- Rouché comparison on the contour, in logarithmic form. -/
theorem winds_one_add (f : ℂ → ℂ) (h : ContDiff ℝ 1 (fun s => f (circle s)))
    (hs : ∀ s, ‖f (circle s)‖<1) : Winds (fun z => 1+f z) 0 :=
  winds_slit _ (contDiff_const.add h) (fun s => mem_slitPlane_of_norm_lt_one (hs s))

theorem winds_zpow_sub (p : ℕ) (a : ℂ) (off : ‖a‖ ≠ (1/2:ℝ)^p) :
    Winds (fun z => z^p-a) (if ‖a‖<(1/2:ℝ)^p then (p:ℤ) else 0) := by
  let Z := fun z : ℂ => z^p
  have hz : Winds Z p := by simpa [Z] using circle_winds.pow p
  have normZ (s : ℝ) : ‖Z (circle s)‖=(1/2:ℝ)^p := by simp [Z,norm_pow]
  by_cases hi : ‖a‖<(1/2:ℝ)^p
  · rw [ite_eq_left hi]
    have small (s : ℝ) : ‖-a / Z (circle s)‖<1 := by
      rw [norm_div,norm_neg,normZ,div_lt_one (by positivity)]
      exact hi
    have hw := winds_one_add (fun z => -a/Z z)
      (by simpa only [div_eq_mul_inv] using! contDiff_const.mul (hz.smooth.inv hz.nonzero)) small
    apply (by simpa using hz.mul hw : Winds (fun z => Z z*(1+-a/Z z)) p).congr
    intro s
    change Z (circle s)*(1+-a/Z (circle s))=Z (circle s)-a
    field_simp [hz.nonzero s]
    ring
  · rw [ite_eq_right hi]
    have hx : (1/2:ℝ)^p<‖a‖ := lt_of_le_of_ne (le_of_not_gt hi) off.symm
    have ha : a≠0 := norm_pos_iff.mp (lt_trans (by positivity) hx)
    have small (s : ℝ) : ‖-(Z (circle s))/a‖<1 := by
      rw [norm_div,norm_neg,normZ,div_lt_one (norm_pos_iff.mpr ha)]
      exact hx
    have hw := winds_one_add (fun z => -(Z z)/a) (hz.smooth.neg.div_const a) small
    apply (by simpa using (constant (neg_ne_zero.mpr ha)).mul hw :
      Winds (fun z => -a*(1+ -(Z z)/a)) 0).congr
    intro s
    change -a*(1+ -(Z (circle s))/a)=Z (circle s)-a
    field_simp [ha]
    ring

theorem Winds.integral {f : ℂ → ℂ} {k : ℤ} (hf : Winds f k) :
    transferLoopIntegral (fun s : ℝ => f (circle s)) 0 (2*Real.pi) = period*k := by
  obtain ⟨F,smooth,he,hk⟩ := hf
  have hd : Differentiable ℝ F := smooth.differentiable (by norm_num)
  have integrand (s : ℝ) : deriv (fun t => f (circle t)) s * Ring.inverse (f (circle s)) = deriv F s := by
    rw [funext he, (hd s).hasDerivAt.cexp.deriv,Ring.inverse_eq_inv,he s]
    field_simp
  rw [transferLoopIntegral,funext integrand,intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hd s) ((smooth.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  exact hk

end XXZ.ScalarTQ
end

noncomputable section
namespace XXZ.FusionWronskianRootShell
open Polynomial Complex Metric ScalarTQ
open scoped Classical

private def scale (r : ℝ) : ℂ := 2*(r:ℂ)

def OnCircle (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : Prop :=
  Winds (fun z => f (scale r*z)) k

private theorem norm_scale {r : ℝ} (hr : 0<r) : ‖scale r‖=2*r := by
  simp [scale,Real.norm_eq_abs,abs_of_pos hr]

private theorem circle_norm {r : ℝ} (hr : 0<r) (t : ℝ) : ‖scale r*circle t‖=r := by
  rw [norm_mul,norm_scale hr,norm_circle]; ring

theorem reciprocal_winding {f : ℂ → ℂ} {r : ℝ} (_hr : 0<r) {k : ℤ}
    (w : OnCircle f r k) : OnCircle (fun z => f z⁻¹) r⁻¹ (-k) := by
  obtain ⟨F,reg,act,inc⟩ := w
  refine ⟨fun t => F (2*Real.pi-t),reg.comp (contDiff_const.sub contDiff_id),?_,?_⟩
  · intro t
    have id : (scale r⁻¹*circle t)⁻¹=scale r*circle (2*Real.pi-t) := by
      simp [scale,circle,sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I]
      ring
    exact (congrArg f id).trans (act _)
  · simp only [sub_self,sub_zero,Int.cast_neg]
    linear_combination -inc

private theorem reflected {f : ℂ→ℂ} {r : ℝ} (hr : 0<r) (h : ℕ) (w : OnCircle f r 0) :
    OnCircle (fun z => -(z^h)*f z⁻¹) r⁻¹ h := by
  have rn : scale r⁻¹ ≠ 0 := norm_pos_iff.mp (by rw [norm_scale (inv_pos.mpr hr)]; positivity)
  have mon := ((constant rn).mul circle_winds).pow h
  have neg := (constant (by norm_num : (-1:ℂ)≠0)).mul (mon.mul (reciprocal_winding hr w))
  simpa [OnCircle] using neg

private theorem wind_linear {r : ℝ} (hr : 0<r) (a : ℂ) (off : ‖a‖≠r) :
    OnCircle (fun z => z-a) r (if ‖a‖<r then 1 else 0) := by
  have pos : 0<2*r := by positivity
  have nz := norm_pos_iff.mp ((norm_scale hr).symm ▸ pos)
  have no : ‖a/scale r‖≠(1/2:ℝ)^1 := by
    rw [norm_div,norm_scale hr,pow_one]
    intro e
    exact off (by linarith [(div_eq_iff pos.ne').mp e])
  have lt : ‖a/scale r‖<(1/2:ℝ)^1 ↔ ‖a‖<r := by
    rw [norm_div,norm_scale hr,pow_one,div_lt_iff₀ pos]
    constructor <;> intro h <;> linarith
  have h := (constant nz).mul (winds_zpow_sub 1 (a/scale r) no)
  simp only [pow_one] at lt
  simp only [pow_one,lt,Nat.cast_one,zero_add] at h
  apply h.congr
  intro t
  field_simp [nz]

theorem polynomial_winding {r : ℝ} (hr : 0<r) {P : ℂ[X]} (np : P≠0)
    (free : ∀ z, ‖z‖=r → P.eval z≠0) : OnCircle P.eval r (spectrumDiskCount P 0 r) := by
  classical
  have product (xs : Multiset ℂ) (off : ∀ a∈xs, ‖a‖≠r) :
      OnCircle (fun z => ((xs.map fun a => (X-C a : ℂ[X])).prod).eval z) r
        ((xs.filter (fun a => a∈ball (0:ℂ) r)).card:ℤ) := by
    induction xs using Multiset.induction_on with
    | empty => simpa [OnCircle] using (constant (one_ne_zero : (1:ℂ)≠0))
    | cons a xs ih =>
      have ha := wind_linear hr a (off _ (by simp))
      have hh := ih (fun b hb => off b (by simp [hb]))
      by_cases inside : ‖a‖<r
      · simpa [OnCircle,inside,mem_ball,Multiset.filter_cons,add_comm] using ha.mul hh
      · simpa [OnCircle,inside,mem_ball,Multiset.filter_cons] using ha.mul hh
  have h := (constant (leadingCoeff_ne_zero.mpr np)).mul (product P.roots (by
    intro a ha he
    exact free a he ((mem_roots np).mp ha)))
  have id := (IsAlgClosed.splits P).eq_prod_roots
  change Winds _ _ 
  simp only [zero_add] at h
  apply h.congr
  intro t
  conv_rhs => rw [id]
  simp

/-- The actual inner main term is a rational function which is a unit on
the closed inner disk. Its winding follows without choosing a logarithm. -/
theorem disk_unit {A B : ℂ[X]} {r R : ℝ} (hr : 0<r) (sub : r≤R)
    (unit : ∀ z, ‖z‖≤R → A.eval z≠0 ∧ B.eval z≠0) :
    OnCircle (fun z => A.eval z/B.eval z) r 0 := by
  have one (P : ℂ[X]) (u : ∀ z, ‖z‖≤R → P.eval z≠0) : OnCircle P.eval r 0 := by
    have np : P≠0 := by
      intro e
      simpa [e] using u 0 (by simpa using hr.le.trans sub)
    have cnt : spectrumDiskCount P 0 r=0 := by
      apply Multiset.card_eq_zero.mpr
      apply Multiset.filter_eq_nil.mpr
      intro z hz entry
      have small : ‖z‖<r := by simpa [mem_ball] using entry
      exact u z (small.le.trans sub) (isRoot_of_mem_roots hz)
    simpa [cnt] using polynomial_winding hr np (fun z hz => u z (hz ▸ sub))
  simpa [OnCircle] using (one A (fun z hz => (unit z hz).1)).div (one B (fun z hz => (unit z hz).2))

/-- After common poles are cleared, V is the actual comparison term on this
circle. Its winding may differ between the inner and reciprocal circles. -/
def Comparison (N D : ℂ[X]) (r : ℝ) (k : ℤ) : Prop :=
  (∀ z, ‖z‖=r → D.eval z≠0) ∧ ∃ V : ℂ→ℂ, OnCircle V r k ∧
    ∀ z, ‖z‖=r → ‖(N.eval z/D.eval z)/V z-1‖<1

set_option maxHeartbeats 500000 in
theorem signed_count {r : ℝ} (hr : 0<r) {N D : ℂ[X]} {k : ℤ}
    (row : Comparison N D r k) :
    (∀ z, ‖z‖=r → N.eval z≠0) ∧ (spectrumDiskCount N 0 r:ℤ)-spectrumDiskCount D 0 r=k := by
  rcases row with ⟨den,V,ref,near⟩
  have num z (hz : ‖z‖=r) : N.eval z≠0 := by
    intro e
    simpa [e] using near z hz
  have non (P : ℂ[X]) (h : ∀ z, ‖z‖=r → P.eval z≠0) : P≠0 := by
    intro e
    simpa [e] using h (scale r*circle 0) (circle_norm hr _)
  let f := fun z => N.eval (scale r*z)/D.eval (scale r*z)
  let g := fun z => V (scale r*z)
  have wf := (polynomial_winding hr (non N num) num).div (polynomial_winding hr (non D den) den)
  have w := wf.div ref
  have z0 : Winds (fun z => f z/g z) 0 := by
    apply winds_slit _ w.smooth
    intro t
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball,dist_eq_norm]
    exact near _ (circle_norm hr t)
  have eq := w.integral.symm.trans z0.integral
  have np : period≠0 := by simp [period,Real.pi_ne_zero,Complex.I_ne_zero]
  rw [Int.cast_zero,mul_zero,mul_eq_zero] at eq
  have z := eq.resolve_left np
  exact ⟨num,sub_eq_zero.mp (by exact_mod_cast z)⟩

def shell (P : ℂ[X]) (a b : ℝ) : Multiset ℂ :=
  P.roots.filter (fun z => a<‖z‖ ∧ ‖z‖<b)

private theorem shell_count {P : ℂ[X]} {a b : ℝ} (ab : a<b)
    (off : ∀ z, ‖z‖=a → P.eval z≠0) :
    (shell P a b).card+spectrumDiskCount P 0 a=spectrumDiskCount P 0 b := by
  classical
  have h (xs : Multiset ℂ) (bound : ∀ z∈xs, ‖z‖≠a) :
      (xs.filter (fun z => a<‖z‖ ∧ ‖z‖<b)).card+
        (xs.filter (fun z => z∈ball (0:ℂ) a)).card=
        (xs.filter (fun z => z∈ball (0:ℂ) b)).card := by
    induction xs using Multiset.induction_on with
    | empty => simp
    | cons z xs ih =>
      have prev := ih (fun x hx => bound x (by simp [hx]))
      have ne := bound z (by simp)
      rcases lt_or_gt_of_ne ne with v|v
      · simp [mem_ball] at prev ⊢
        simp [v,(v.trans ab),not_lt_of_ge v.le]
        omega
      · by_cases w : ‖z‖<b <;> simp [mem_ball] at prev ⊢ <;>
          simp [v,not_lt_of_ge v.le,w,prev]
        omega
  apply h
  intro z hz e
  exact off z e ((Polynomial.isRoot_of_mem_roots hz))

/-- Both comparisons are made with the physical normalized row Z=N/D.
The middle annulus must have no poles in this representation. -/
structure FourCircles (N D : ℂ[X]) (s : ℝ) (h : ℕ) : Prop where
  positive : 0<s
  width : 2*s<1
  inner : ∀ r, r=s ∨ r=2*s → Comparison N D r 0
  outer : ∀ r, r=s⁻¹ ∨ r=(2*s)⁻¹ → Comparison N D r h
  no_poles : ∀ z∈D.roots, s<‖z‖ → ‖z‖<s⁻¹ → False

/-- For the physical inversion law, only the comparisons with the inner
main term are needed. The outer main term is its reflected monomial multiple. -/
theorem four_of_inversion {N D : ℂ[X]} {s : ℝ} {h : ℕ}
    (hs : 0<s) (width : 2*s<1)
    (inner : ∀ r, r=s ∨ r=2*s → Comparison N D r 0)
    (outside : ∀ z, ‖z‖=s⁻¹ ∨ ‖z‖=(2*s)⁻¹ → D.eval z≠0)
    (law : ∀ z, ‖z‖=s⁻¹ ∨ ‖z‖=(2*s)⁻¹ →
       N.eval z/D.eval z= -(z^h)*(N.eval z⁻¹/D.eval z⁻¹))
    (poles : ∀ z∈D.roots, s<‖z‖ → ‖z‖<s⁻¹ → False) :
    FourCircles N D s h := by
  refine ⟨hs,width,inner,?_,poles⟩
  have one (r : ℝ) (hr : r=s ∨ r=2*s) : Comparison N D r⁻¹ h := by
    have pr : 0<r := by rcases hr with rfl|rfl <;> positivity
    obtain ⟨_,V,ref,near⟩ := inner r hr
    have bd (z : ℂ) (hz : ‖z‖=r⁻¹) : ‖z‖=s⁻¹ ∨ ‖z‖=(2*s)⁻¹ := by
      rcases hr with rfl|rfl <;> simp [hz]
    refine ⟨fun z hz => outside z (bd z hz),_,reflected pr h ref,?_⟩
    intro z hz
    have nz : z≠0 := norm_pos_iff.mp (hz ▸ inv_pos.mpr pr)
    have rev : ‖z⁻¹‖=r := by rw [norm_inv,hz,inv_inv]
    rw [law z (bd z hz),mul_div_mul_left _ _ (neg_ne_zero.mpr (pow_ne_zero _ nz))]
    exact near z⁻¹ rev
  rintro _ (rfl|rfl)
  · exact one s (Or.inl rfl)
  · exact one (2*s) (Or.inr rfl)

/-- The same multiset occurs on both annuli, and its cardinality is the
prescribed winding difference. No assumption is made on the distances
between roots or on their multiplicities. -/
theorem root_shell {N D : ℂ[X]} {s : ℝ} {h : ℕ} (row : FourCircles N D s h) :
    shell N s s⁻¹=shell N (2*s) (2*s)⁻¹ ∧
    (shell N s s⁻¹).card=h := by
  have pos := row.positive
  have width := row.width
  have p2 : 0<2*s := by positivity
  have lt : s<2*s := by linarith
  have gt : 1<(2*s)⁻¹ := (one_lt_inv₀ p2).mpr width
  have incl := (inv_lt_inv₀ p2 pos).2 lt
  have inner (a b : ℝ) (ra : a=s ∨ a=2*s) (rb : b=s⁻¹ ∨ b=(2*s)⁻¹) :
      (shell N a b).card=h := by
    have sa : s≤a := ra.elim (by rintro rfl; rfl) (by rintro rfl; exact lt.le)
    have bs : b≤ s⁻¹ := rb.elim (by rintro rfl; rfl) (by rintro rfl; exact incl.le)
    have ab : a<b := by rcases ra with rfl|rfl <;> rcases rb with rfl|rfl <;> linarith
    have ia := row.inner a ra
    have oa := row.outer b rb
    obtain ⟨na,ca⟩ := signed_count (pos.trans_le sa) ia
    obtain ⟨_,cb⟩ := signed_count ((pos.trans_le sa).trans ab) oa
    have z : shell D a b=0 := Multiset.filter_eq_nil.mpr (by
      rintro x mem ⟨left,right⟩
      exact row.no_poles x mem (sa.trans_lt left) (right.trans_le bs))
    have dx := shell_count ab ia.1
    have nx := shell_count ab na
    rw [z,Multiset.card_zero,zero_add] at dx
    omega
  have big := inner s s⁻¹ (Or.inl rfl) (Or.inl rfl)
  have small := inner (2*s) (2*s)⁻¹ (Or.inr rfl) (Or.inr rfl)
  refine ⟨(Multiset.eq_of_le_of_card_le ?_ (big.trans small.symm).le).symm,big⟩
  apply Multiset.monotone_filter_right
  exact fun z hz => ⟨lt.trans hz.1,hz.2.trans incl⟩

/-- The monic factor to be used in the next row has the prescribed degree
and all its roots, with multiplicity, lie strictly inside the narrower shell. -/
theorem factor {N D : ℂ[X]} {s : ℝ} {h : ℕ} (row : FourCircles N D s h) :
    ∃ J : ℂ[X], J.Monic ∧ J.natDegree=h ∧ J.roots=shell N s s⁻¹ ∧
      ∀ a∈J.roots, 2*s<‖a‖ ∧ ‖a‖<(2*s)⁻¹ := by
  let m := shell N s s⁻¹
  let J := (m.map fun a => X-C a).prod
  have roots : J.roots=m := roots_multiset_prod_X_sub_C m
  have mon : J.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  obtain ⟨e,size⟩ := root_shell row
  refine ⟨J,mon,?_,roots,?_⟩
  · rw [(IsAlgClosed.splits J).natDegree_eq_card_roots,roots]
    exact size
  · intro a ha
    rw [roots,show m=shell N (2*s) (2*s)⁻¹ from e] at ha
    exact (Multiset.mem_filter.mp ha).2

end XXZ.FusionWronskianRootShell
