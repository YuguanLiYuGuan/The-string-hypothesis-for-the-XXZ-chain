import XXZ.PhaseFourGAngleWeakRegular
import XXZ.PhaseFourGAngleWeakTruncate
import XXZ.PhaseFourFluxRead
import XXZ.PhaseFourSiteJacApprox

/-! Step 70, step70_det §§4–5. Both the actual lifted abscissas
and the original real centres can use the same labels. A label is
the row number and position within the string. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic Fusion Volume Volume.Slice

variable {α a l M K C ε : ℝ} {n q b p t k j : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

abbrev Label (R : ℕ → DetRow) (k : ℕ) := Σ j : Fin k, Fin (R j).len

def label (A : Arranged w R k Z) (i : Fin q) : Label R k :=
  ⟨(A.member.symm i).1.1,(A.member.symm i).2⟩

theorem label_ne (A : Arranged w R k Z) {i t : Fin q}
    (h : label A i = label A t) (hne : i ≠ t) :
    (arrangedLayout A).x i ≠ (arrangedLayout A).x t := by
  intro he
  apply hne
  apply A.member.symm.injective
  refine Window.mark_ext ?_ (congrArg (fun y : Label R k => y.2.val) h)
  let x := A.member.symm i
  let y := A.member.symm t
  have hr : x.1.1 = y.1.1 := congrArg (fun u : Label R k => u.1) h
  change x.1.2.val = y.1.2.val at he
  change x.1 = y.1
  have aux (a b : StringIndex k Z) (h₁ : a.1 = b.1) (h₂ : a.2.val = b.2.val) : a = b := by
    rcases a with ⟨i,x⟩
    rcases b with ⟨j,y⟩
    change i = j at h₁
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h₂)
  exact aux _ _ hr he

def RowSpacing (Z : ℕ → Finset ℝ) (k n : ℕ) (C : ℝ) : Prop :=
  ∀ j < k, Spaced (Z j) (fun _ => ()) id (n*C)

theorem RowSpacing.marks (h : RowSpacing Z k n C) (A : Arranged w R k Z) (hc : 0 < C) :
    ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, label A i = label A j → i ≠ j →
      1/C ≤ n*|(arrangedLayout A).x i-(arrangedLayout A).x j| := by
  intro i _ j _ hL hne
  have hr : (A.member.symm i).1.1 = (A.member.symm j).1.1 := congrArg (fun u : Label R k => u.1) hL
  have hi : (arrangedLayout A).x i ∈ Z (A.member.symm i).1.1 := (A.member.symm i).1.2.property
  have hj : (arrangedLayout A).x j ∈ Z (A.member.symm i).1.1 := by
    rw [hr]
    exact (A.member.symm j).1.2.property
  have ht := h _ (A.member.symm i).1.1.isLt _ hi _ hj rfl (label_ne A hL hne)
  rw [div_le_iff₀ hc,mul_right_comm]
  exact ht

theorem RowSpacing.original (h : RowSpacing Z k n C) (A : Arranged w R k Z) (hc : 0 < C)
    (hn : 0 < n) :
    Spaced Finset.univ (label A) (arrangedLayout A).x (2*n/(1/C)) := by
  refine Spaced.of_centers (Nat.cast_pos.mpr hn) (by positivity) (h.marks A hc) ?_
  intro i _
  rw [sub_self,abs_zero,mul_zero]
  positivity

theorem Actual.spaced (h : Actual s u A z) (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hS : RowSpacing Z k n C) (hc : 0 < C) (hn : 0 < n)
    (he : n*assignmentError n ≤ (1/C)/4) :
    Spaced Finset.univ (label A) (fun i => (2*w.v i).re) (2*n/(1/C)) := by
  refine Spaced.of_centers (Nat.cast_pos.mpr hn) (by positivity) (hS.marks A hc) ?_
  intro i _
  rw [h.member]
  exact (mul_le_mul_of_nonneg_left (hz.re (A.member.symm i)) (Nat.cast_nonneg _)).trans he

theorem close_sinh (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Complex.sinh z‖ ≤ 2*‖z‖ := by
  have h₁ := Complex.norm_exp_sub_one_le hz
  have h₂ := Complex.norm_exp_sub_one_le (x := -z) (by rwa [norm_neg])
  rw [norm_neg] at h₂
  rw [Complex.sinh,norm_div,show Complex.exp z - Complex.exp (-z) =
    (Complex.exp z - 1) - (Complex.exp (-z) - 1) by ring]
  rw [Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp z - 1) (Complex.exp (-z) - 1)]

theorem close_X {v y : ℂ} {e : ℝ} (hv : 0 ≤ v.re) (hy : 0 ≤ y.re)
    (hv' : v.re ≤ 2*M) (hy' : y.re ≤ 2*M) (he : e ≤ 1) (hh : ‖v-y‖ ≤ e) :
    ‖Phase.X v-Phase.X y‖ ≤ e*exp (2*M) := by
  rw [Phase.X_sub,norm_mul]
  have ha : ‖(v-y)/2‖ ≤ 1 := by
    rw [norm_div]; norm_num; linarith
  refine mul_le_mul ((close_sinh _ ha).trans ?_) ((sinh_norm_le _).trans ?_)
    (norm_nonneg _) ((norm_nonneg _).trans hh)
  · rw [norm_div]; norm_num; linarith
  rw [Complex.div_ofNat_re,Complex.add_re,abs_of_nonneg (by positivity),exp_le_exp]
  linarith


def slotAngle (a : ℝ) (u : Label R k) : ℝ := (R u.1).member a u.2.val

structure SampleScale (R : ℕ → DetRow) (k n : ℕ) (α a M C ε : ℝ) (j : ℕ) : Prop where
  positive : 0 < n
  spacing : 0 < C
  small : n*assignmentError n ≤ (1/C)/4
  angle : ∀ u : Label R k, assignmentError n + |slotAngle a u - slotAngle α u| ≤ 1 ∧
    (assignmentError n + |slotAngle a u - slotAngle α u|)*exp (2*M) ≤ ε*Slice.cutoff j/2

theorem sample_eventual {β : ℕ → ℝ} (R : ℕ → DetRow) (k : ℕ) (hβ : Tendsto β atTop (𝓝 α))
    (M : ℝ) (hc : 0 < C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ n in atTop, SampleScale R k n α (β n) M C ε j := by
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)*assignmentError n) atTop (𝓝 0) := by
    simpa using assignmentError_limit 1
  have h₀ : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa using assignmentError_limit 0
  have h₂ : ∀ᶠ n : ℕ in atTop, ∀ u : Label R k,
      assignmentError n + |slotAngle (β n) u - slotAngle α u| ≤ 1 ∧
      (assignmentError n + |slotAngle (β n) u - slotAngle α u|)*exp (2*M) ≤ ε*Slice.cutoff j/2 := by
    refine eventually_all.mpr fun u => ?_
    have hu : Tendsto (fun n => slotAngle (β n) u) atTop (𝓝 (slotAngle α u)) :=
      (show Continuous (fun t => slotAngle t u) by unfold slotAngle DetRow.member; fun_prop).continuousAt.tendsto.comp hβ
    have hl := h₀.add (hu.sub_const (slotAngle α u)).abs
    simp only [sub_self,abs_zero,add_zero] at hl
    have hm := hl.mul_const (exp (2*M))
    rw [zero_mul] at hm
    have hj := cutoff_pos j
    exact (hl.eventually_lt_const zero_lt_one).mono (fun _ h => h.le) |>.and
      ((hm.eventually_lt_const (show 0 < ε*Slice.cutoff j/2 by positivity)).mono fun _ h => h.le)
  filter_upwards [eventually_gt_atTop 0,
    h₁.eventually_lt_const (by positivity : 0 < (1/C)/4),h₂] with n hn h₁ h₂
  exact ⟨hn,hc,h₁.le,h₂⟩


theorem Actual.limit_distance (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (hc : SampleScale R k n α a M C ε j) (i : Fin q) :
    ‖w.root i - detX ((arrangedLayout A).x i) ((arrangedLayout A).angle α i)‖ ≤ ε*Slice.cutoff j/2 := by
  let r := A.member.symm i
  let x := r.1.2.val
  let y := fun a : ℝ => (x:ℂ)+(slotAngle a (label A i):ℂ)*Complex.I
  have h₁ : ‖z r-y a‖ ≤ assignmentError n := by
    rw [←dist_eq_norm]
    exact (hz r).2
  have h₂ : ‖y a - y α‖ = |slotAngle a (label A i) - slotAngle α (label A i)| := by
    unfold y
    rw [add_sub_add_left_eq_sub,←sub_mul,norm_mul,Complex.norm_I,mul_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hp : 0 < x := (h.endpoint hz hs i).1
  have hM : x ≤ M := hu _
  have hh : (z r).re ≤ 2*M := by
    change (z (A.member.symm i)).re ≤ _
    rw [←h.member]
    norm_num [Complex.mul_re]
    exact (h.endpoint hz hs i).2.2.trans hM
  have hy : (y α).re = x := by simp [y]
  rw [h.root]
  obtain ⟨he,hf⟩ := hc.angle (label A i)
  refine le_trans (close_X (hz.pos hs r).le (hp.le.trans hy.ge) hh ?_ he ?_) hf
  · change (y α).re ≤ 2*M
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub (z r) (y a) (y α)).trans (add_le_add h₁ h₂.le)

theorem Actual.sample (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (hS : RowSpacing Z k n C) (hc : SampleScale R k n α a M C ε j) :
    Nonempty ((arrangedLayout A).Sample (Label R k) (1/C) (M+2) α j ε) := by
  refine ⟨label A,fun i => (2*w.v i).re,fun i => (2*w.v i).im,?_,
    h.spaced hz hS hc.spacing hc.positive hc.small,?_,h.limit_distance hz hs hu hc,?_⟩
  · intro i
    rw [h.member]
    exact (hz.pos hs _).le
  · intro i
    rw [h.root,h.member,←Phase.X_detX,Complex.re_add_im]
  intro i t ψ
  have hb (i : Fin q) (θ : ℝ) : ‖detX ((arrangedLayout A).x i) θ‖ ≤ exp M :=
    (le_max_right _ _).trans ((rootScale_bound (h.endpoint hz hs i).1.le θ).trans
      (exp_le_exp.mpr (hu _)))
  refine (norm_sub_le _ _).trans ((add_le_add (hb i _) (hb t _)).trans ?_)
  rw [exp_add,←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 2]) (exp_pos _).le

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_det §§4–5. The shifted and unshifted ideal sites
at the actual angle remain far from the unused roots. Estimate the
movement of a shifted site by the same error as its parent member. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic Fusion Volume Volume.Slice

variable {α a l M K C ε : ℝ} {n q b p t k j : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

def shift (a : ℝ) (e : Bool) : ℝ := if e then 2*(π*a) else -(2*(π*a))

theorem Actual.close (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z) :
    A.Close (fun i => (i.2.val:ℂ)) (fun i => (R i.1).phase*Complex.I) (assignmentError n/2) := by
  intro i x
  rw [h.coordinate,h.angle,←ideal_coordinate a (⟨i,x⟩:Member R k Z),←sub_div,norm_div]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num,←dist_eq_norm]
  exact div_le_div_of_nonneg_right (hz _).2 zero_le_two

theorem Actual.site (h : Actual s u A z) (i : Fin q) (e : Bool) :
    Step68.Shift.z w.η (w.v i) e =
      Phase.X (z (A.member.symm i) + shift a e*Complex.I) := by
  rw [← h.member,h.angle]
  unfold shift atAngle Phase.X Step68.Shift.z Step68.Shift.base
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;>
    congr 2 <;> ring

theorem tail_sync (a : ℝ) (A : Arranged w R k Z) (i : Fin q) (e : Bool) :
    (arrangedLayout A).tailSync a i e =
      Phase.X (ideal a (A.member.symm i) + shift a e*Complex.I) := by
  unfold Layout.tailSync
  rw [←Phase.X_detX]
  change Phase.X ((A.member.symm i).1.2.val + ((if e then
    (R (A.member.symm i).1.1).member a (A.member.symm i).2.val + 2*(π*a)
    else (R (A.member.symm i).1.1).member a (A.member.symm i).2.val - 2*(π*a) : ℝ):ℂ)*Complex.I) = _
  unfold shift ideal
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> congr 1 <;> ring


theorem Actual.shift_movement (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (he : assignmentError n ≤ 1) (i : Fin q) (e : Bool) :
    ‖Step68.Shift.z w.η (w.v i) e - (arrangedLayout A).tailSync a i e‖ ≤
      assignmentError n * exp (2*M) := by
  rw [h.site,tail_sync]
  have h₁ : 0 < (arrangedLayout A).x i := (h.endpoint hz hs i).1
  have h₂ : (arrangedLayout A).x i ≤ M := hu (A.member.symm i).1
  have h₃ : (z (A.member.symm i)).re ≤ 2*M := by
    rw [←h.member]
    norm_num [Complex.mul_re]
    exact (h.endpoint hz hs i).2.2.trans h₂
  refine close_X ?_ ?_ ?_ ?_ he ?_
  · simpa using (hz.pos hs (A.member.symm i)).le
  · simpa [ideal] using (show 0 ≤ (A.member.symm i).1.2.val from h₁.le)
  · simpa using h₃
  · simpa [ideal] using (show (A.member.symm i).1.2.val ≤ 2*M from
      (show (arrangedLayout A).x i ≤ 2*M by linarith))
  rw [add_sub_add_right_eq_sub,←dist_eq_norm]
  exact (hz _).2

theorem Actual.ideal_distance (h : Actual s u A z)
    (hs : Separated n R k Z a l) (hi : Isolated n R k Z (Q n (s.w u)) z)
    (hc : Scale n a l M ((n:ℝ)^6)) (i : Fin q) (θ : ℝ) (j : Fin b) :
    1/(n:ℝ)^6 ≤ ‖detX ((arrangedLayout A).x i) θ-w.r j‖ := by
  obtain ⟨v,hv,he⟩ := positive_lift (w.r j)
  have hv' : 0 ≤ v.re := hv.symm ▸ abs_nonneg _
  rw [one_div,←he,←Phase.X_detX]
  refine hc.power.trans (polynomial_distance hc.low ?_ hv' (.inl ?_))
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact (half_le_self hc.low.le).trans (hs.lower (A.member.symm i).1)
  have ha := h.away hi (A.member.symm i).1 j
  rw [←hv] at ha
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  change 2/(n:ℝ)^4 ≤ |(A.member.symm i).1.2.val-v.re|
  rw [show 2/(n:ℝ)^4 = 2*(1/(n:ℝ)^4) by ring]
  linarith [hc.square,show (0:ℝ) ≤ 1/(n:ℝ)^4 by positivity]

def TailScale (n : ℕ) (M : ℝ) : Prop :=
  assignmentError n ≤ 1 ∧ assignmentError n * exp (2*M) ≤
    (1/(n:ℝ))*((1/(n:ℝ)^6)/2)

theorem tails_eventual (M : ℝ) : ∀ᶠ n in atTop, TailScale n M := by
  have h₀ : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa using assignmentError_limit 0
  have h₇ := (assignmentError_limit 7).mul_const (exp (2*M))
  rw [zero_mul] at h₇
  filter_upwards [eventually_gt_atTop 0,h₀.eventually_lt_const zero_lt_one,
    h₇.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn h₀ h₇
  refine ⟨h₀.le,?_⟩
  field_simp
  linarith

theorem Actual.tails (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hi : Isolated n R k Z (Q n (s.w u)) z)
    (hc : Scale n a l M ((n:ℝ)^6)) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (ht : TailScale n M) :
    (arrangedLayout A).Tails a 6 := by
  refine ⟨fun i j => h.ideal_distance hs hi hc i _ j,fun i e =>
    ⟨(h.shift_movement hz hs hu ht.1 i e).trans ht.2, ?_⟩⟩
  exact h.ideal_distance hs hi hc i _

end XXZ.Step70.Angles.Potential
end
