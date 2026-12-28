import XXZ.PhaseFourGAngleWeakSample
import XXZ.PhaseFourGAngleWeakLower

/-! Step 70, step70_det §§4–5. Compare both the shifted evaluations
and the half-shifted height to their values at the limiting angle.
Uniformity follows from the finite set of row and position labels. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Harmonic Fusion Volume Volume.Slice

variable {α a l M K C ε : ℝ} {n q b p t k j : ℕ} {w : Window n q b p t}
  {R : ℕ → DetRow} {Z : ℕ → Finset ℝ}
  {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w R k Z} {z : Member R k Z → ℂ}

def offset (a : ℝ) (m : ℝ) (e : Bool) := if e then m*(π*a) else -(m*(π*a))
def shiftedAngle (a m : ℝ) (u : Label R k) (e : Bool) :=
  slotAngle a u + offset a m e
def readingError (n : ℕ) (a α m : ℝ) (u : Label R k) (e : Bool) :=
  assignmentError n + |shiftedAngle a m u e - shiftedAngle α m u e|

structure ReadScale (R : ℕ → DetRow) (k n : ℕ) (α a l M ε : ℝ) (j : ℕ) : Prop where
  low : 0 < l
  pos : 0 < ε
  height : ∀ u : Label R k, ∀ e, readingError n a α 1 u e ≤ 1 ∧
    readingError n a α 1 u e * exp (2*M) ≤ ε*(l/4)^2
  moved : ∀ u : Label R k, ∀ e, readingError n a α 2 u e ≤ 1 ∧
    readingError n a α 2 u e * exp (2*M) ≤ ε*Slice.cutoff j/2


theorem readings_small {β : ℕ → ℝ} (R : ℕ → DetRow) (k : ℕ) (hβ : Tendsto β atTop (𝓝 α))
    (m M : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Label R k, ∀ e, readingError n (β n) α m u e ≤ 1 ∧
      readingError n (β n) α m u e * exp (2*M) ≤ ε := by
  have h₀ : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa using assignmentError_limit 0
  refine eventually_all.mpr fun u => eventually_all.mpr fun e => ?_
  have hu : Tendsto (fun n => shiftedAngle (β n) m u e) atTop (𝓝 (shiftedAngle α m u e)) :=
    (show Continuous (fun t => shiftedAngle t m u e) by
      unfold shiftedAngle slotAngle offset DetRow.member
      cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop).continuousAt.tendsto.comp hβ
  have hl := h₀.add (hu.sub_const (shiftedAngle α m u e)).abs
  simp only [sub_self,abs_zero,add_zero] at hl
  have hm := hl.mul_const (exp (2*M))
  rw [zero_mul] at hm
  filter_upwards [hl.eventually_lt_const zero_lt_one,hm.eventually_lt_const hε] with n hn hn'
  exact ⟨hn.le,hn'.le⟩

theorem read_eventual {β : ℕ → ℝ} (R : ℕ → DetRow) (k : ℕ) (hβ : Tendsto β atTop (𝓝 α))
    (M : ℝ) (hl : 0 < l) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ n in atTop, ReadScale R k n α (β n) l M ε j := by
  have hj := cutoff_pos j
  filter_upwards [readings_small R k hβ 1 M (by positivity : 0 < ε*(l/4)^2),
    readings_small R k hβ 2 M (by positivity : 0 < ε*Slice.cutoff j/2)] with n h₁ h₂
  exact ⟨hl,hε,h₁,h₂⟩

theorem Actual.read_distance (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (i : Fin q) (e : Bool) (m : ℝ) (he : readingError n a α m (label A i) e ≤ 1) :
    ‖Phase.X (z (A.member.symm i) + offset a m e*Complex.I) -
      detX ((arrangedLayout A).x i) (shiftedAngle α m (label A i) e)‖ ≤
      readingError n a α m (label A i) e * exp (2*M) := by
  let r := A.member.symm i
  let x := r.1.2.val
  let y := fun a : ℝ => (x:ℂ)+(shiftedAngle a m (label A i) e:ℂ)*Complex.I
  let v := z r + offset a m e*Complex.I
  have h₁ : ‖v-y a‖ ≤ assignmentError n := by
    have eq : y a = ideal a r + offset a m e*Complex.I := by
      unfold y shiftedAngle slotAngle ideal label
      push_cast
      dsimp only [r,x]
      ring
    rw [eq,show v = z r + offset a m e*Complex.I from rfl,add_sub_add_right_eq_sub,←dist_eq_norm]
    exact (hz r).2
  have h₂ : ‖y a - y α‖ = |shiftedAngle a m (label A i) e - shiftedAngle α m (label A i) e| := by
    unfold y
    rw [add_sub_add_left_eq_sub,←sub_mul,norm_mul,Complex.norm_I,mul_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hp : 0 < x := (h.endpoint hz hs i).1
  have hM : x ≤ M := hu r.1
  have hh : (z r).re ≤ 2*M := by
    change (z (A.member.symm i)).re ≤ _
    rw [←h.member]
    norm_num [Complex.mul_re]
    exact (h.endpoint hz hs i).2.2.trans hM
  have hy : (y α).re = x := by simp [y]
  have hv : v.re = (z r).re := by simp [v]
  exact close_X ((hz.pos hs r).le.trans hv.ge) (hp.le.trans hy.ge) (hv.le.trans hh)
    (show (y α).re ≤ 2*M by linarith) he
    ((norm_sub_le_norm_sub_add_norm_sub v (y a) (y α)).trans (add_le_add h₁ h₂.le))


theorem Actual.move (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (hc : ReadScale R k n α a l M ε j) (i : Fin q) (e : Bool) :
    ‖Step68.Shift.z w.η (w.v i) e - (arrangedLayout A).tailSync α i e‖ ≤ ε*Slice.cutoff j/2 := by
  obtain ⟨he,hf⟩ := hc.moved (label A i) e
  have eq : (arrangedLayout A).tailSync α i e =
      detX ((arrangedLayout A).x i) (shiftedAngle α 2 (label A i) e) := by
    cases e <;> simp [Layout.tailSync,Layout.angle,shiftedAngle,slotAngle,label,arrangedLayout,
      arrangedChain,offset,sub_eq_add_neg]
  rw [h.site,eq]
  exact (h.read_distance hz hs hu i e 2 he).trans hf

theorem Actual.midpoint (h : Actual s u A z) (i : Fin q) (e : Bool) :
    Step68.Shift.y w.η (w.v i) e =
      Phase.X (z (A.member.symm i) + offset a 1 e*Complex.I) := by
  rw [←h.member,h.angle]
  unfold offset atAngle Phase.X Step68.Shift.y Step68.Shift.base
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;>
    congr 2 <;> ring

theorem X_lower {v : ℂ} (hl : 0 < l) (hv : l/2 ≤ v.re) : (l/4)^2 ≤ ‖Phase.X v‖ := by
  rw [Phase.X,norm_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (sinh_norm_ge _)) _
  rw [Complex.div_ofNat_re]
  exact le_trans (by linarith : l/4 ≤ v.re/2) (le_abs_self _)

theorem Actual.height (h : Actual s u A z)
    (hz : Lifted n R k Z a (Q n (s.w u)) z)
    (hs : Separated n R k Z a l) (hu : ∀ i : StringIndex k Z, i.2.val ≤ M)
    (hc : ReadScale R k n α a l M ε j) (i : Fin q) (e : Bool) :
    |log ‖Step68.Shift.y w.η (w.v i) e‖ -
      logAt ((arrangedLayout A).phase α i e) ((arrangedLayout A).x i)| ≤ ε := by
  obtain ⟨he,hf⟩ := hc.height (label A i) e
  have eq : (arrangedLayout A).phase α i e = shiftedAngle α 1 (label A i) e := by
    cases e <;> simp [Layout.phase,Layout.angle,shiftedAngle,slotAngle,label,arrangedLayout,
      arrangedChain,offset,sub_eq_add_neg]
  let v := z (A.member.symm i) + offset a 1 e*Complex.I
  let y := (((arrangedLayout A).x i):ℂ) + shiftedAngle α 1 (label A i) e*Complex.I
  have hv : l/2 ≤ v.re := by simpa [v] using hz.lower hs (A.member.symm i)
  have hy : l/2 ≤ y.re := by
    have ha : l ≤ (arrangedLayout A).x i := hs.lower (A.member.symm i).1
    simpa [y] using (half_le_self hc.low.le).trans ha
  have hδ : 0 < (l/4)^2 := by have := hc.low; positivity
  have hb : |‖Phase.X v‖-‖Phase.X y‖| ≤ ε*(l/4)^2 :=
    (abs_norm_sub_norm_le _ _).trans ((h.read_distance hz hs hu i e 1 he).trans hf)
  have hv' := X_lower hc.low hv
  have hy' := X_lower hc.low hy
  rw [h.midpoint,eq,logAt,abs_sub_le_iff]
  exact ⟨log_step hδ hy' (hδ.trans_le hv') hc.pos.le ((le_abs_self _).trans hb),
    log_step hδ hv' (hδ.trans_le hy') hc.pos.le
      ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans hb))⟩

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_det §4.1. An actual shifted member is at polynomial
distance from every unused root and every member other than the
designated neighbour. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray Assignment Assignment.Discs Harmonic Fusion Volume
open Contour Contour.Extension
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a l M B c K : ℝ} {n q b p t k j : ℕ} {w : Window n q b p t}
  {Z : ℕ → Finset ℝ} {s : Step65.Physical.Data n a} {u : Word n}
  {A : Arranged w (ordinaryRow α) k Z} {z : Member (ordinaryRow α) k Z → ℂ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

def movedIndex (v r : ℕ) (e : Bool) := if e then v+(r+2) else v+r

theorem moved_vertex (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (j r : ℕ) (a : ℝ) (e : Bool) :
    let t := atRow hα hi j
    vertexAngle t a (movedIndex t.v r e) = (ordinaryRow α j).member a r + shift a e := by
  rw [←vertex_member hα hi j r a]
  dsimp only
  unfold movedIndex shift vertexAngle Phase.evalAngle
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring


theorem Witness.moved_angle (h : Witness hα hi s u l B c z)
    (p : StringIndex k Z) (i j : Fin (stringSize (ordinaryRow α) p)) (e : Bool)
    (hne : ¬ Window.adjacent (d:=stringSize (ordinaryRow α) (k:=k) (Z:=Z)) ⟨p,i⟩ e ⟨p,j⟩) :
    4/(n:ℝ)^4 ≤ dist (((z ⟨p,i⟩).im + shift a e:ℝ):CircleAngle) ((z ⟨p,j⟩).im:CircleAngle) := by
  let t := atRow hα hi p.1
  let r := movedIndex t.v i.val e
  let v := t.v+(j.val+1)
  have hu : t.u = stringSize (ordinaryRow α) p := (atRow_data hα hi p.1).1
  have hi' : i.val < t.u := hu.symm ▸ i.isLt
  have hj' : j.val < t.u := hu.symm ▸ j.isLt
  have hr : r ≤ t.u+2*t.v+1 := by
    unfold r movedIndex
    split <;> omega
  have hv : v ≤ t.u+2*t.v+1 := by unfold v; omega
  have hne' : r ≠ v := by
    intro he
    refine hne ⟨rfl,?_⟩
    change if e then i.val + 1 = j.val else j.val + 1 = i.val
    unfold r v movedIndex at he
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;> omega
  have hd := h.vertices _ p.1.isLt r hr v hv hne'
  let b := ((ordinaryRow α p.1).member a i.val + shift a e:ℝ)
  let d := (ordinaryRow α p.1).member a j.val
  rw [show vertexAngle t a r = b from moved_vertex hα hi _ _ _ _,
      show vertexAngle t a v = d from vertex_member hα hi _ _ _] at hd
  let x := (((z ⟨p,i⟩).im + shift a e:ℝ):CircleAngle)
  let y := ((z ⟨p,j⟩).im:CircleAngle)
  have hx : dist x (b:CircleAngle) ≤ assignmentError n := by
    unfold x b
    rw [AddCircle.coe_add,AddCircle.coe_add,dist_add_right]
    exact h.lifted.dist_angle h.separated ⟨p,i⟩
  have hy : dist y (d:CircleAngle) ≤ assignmentError n := h.lifted.dist_angle h.separated ⟨p,j⟩
  rw [show 10/(n:ℝ)^4 = 10*(1/(n:ℝ)^4) by ring] at hd
  rw [show 4/(n:ℝ)^4 = 4*(1/(n:ℝ)^4) by ring]
  linarith [h.separated.fourth,dist_triangle_left (b:CircleAngle) (d:CircleAngle) x,
    dist_triangle x y (d:CircleAngle),show (0:ℝ) ≤ 1/(n:ℝ)^4 by positivity]

theorem Actual.shifted (h : Actual s u A z)
    (hw : Witness hα hi s u l B c z) (hc : Scale n a l M K) :
    A.Shifted K := by
  have hs := hw.separated
  have hz := hw.lifted
  have low (i : Member (ordinaryRow α) k Z) (e : Bool) :
      l/2 ≤ (z i + shift a e*Complex.I).re := by simpa using hz.lower hs i
  constructor
  · intro i e j
    obtain ⟨v,hv,he⟩ := positive_lift (w.r j)
    have hv' : 0 ≤ v.re := hv.symm ▸ abs_nonneg _
    rw [h.site,←he]
    refine hc.power.trans (polynomial_distance hc.low (low _ _) hv' (.inl ?_))
    let r := A.member.symm i
    have ha := h.away hw.isolated r.1 j
    rw [←hv] at ha
    have hb := abs_sub_le r.1.2.val (z r).re v.re
    rw [abs_sub_comm _ (z r).re] at hb
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,sub_zero,add_zero]
    rw [show 2/(n:ℝ)^4 = 2*(1/(n:ℝ)^4) by ring]
    linarith [hs.fourth,hz.re r,hc.square]
  intro i e j _ hne
  rw [h.site,h.root,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine hc.power.trans (polynomial_distance hc.low (low _ _) (hz.pos hs _).le ?_)
  by_cases he : i.1 = j.1
  · right
    rcases i with ⟨r,i⟩
    rcases j with ⟨s,j⟩
    change r = s at he
    subst s
    simpa using hw.moved_angle r i j e hne
  left
  have hb := hs.real i.1 j.1 he
  rw [show 2/(n:ℝ)^2 = 2*(1/(n:ℝ)^2) by ring] at hb
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  rw [show 2/(n:ℝ)^4 = 2*(1/(n:ℝ)^4) by ring]
  have h₁ := abs_sub_le i.1.2.val (z i).re j.1.2.val
  rw [abs_sub_comm _ (z i).re] at h₁
  linarith [hs.fourth,hz.re i,hz.re j,abs_sub_le (z i).re (z j).re j.1.2.val,hc.square,
    show (0:ℝ) ≤ 1/(n:ℝ)^4 by positivity]

end XXZ.Step70.Angles.Potential
end
