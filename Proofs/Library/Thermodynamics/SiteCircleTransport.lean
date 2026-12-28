import XXZ.PhaseFourSiteCircleAction
import XXZ.FcPermuteCycle

/-! Simple reflections numbered from the right boundary. -/
noncomputable section
open Complex Matrix Equiv
namespace XXZ.Step61.Site.Station
open Bethe

variable {L M i j : ℕ} {η : ℂ} {r : ℝ}

def endSite (i : ℕ) (hi : i < L) : Fin L := ⟨L-1-i,by omega⟩

theorem end_ne {hi : i < L} {hj : j < L} (hne : i ≠ j) :
    endSite i hi ≠ endSite j hj := by
  simp only [endSite,ne_eq,Fin.mk.injEq]
  omega

def gen (L M : ℕ) (h : Radius η r) : ℕ → Perm (Space L M)
  | 0 => if h0 : 0 < L then sign M (endSite 0 h0) else 1
  | i+1 => if hi : i+1 < L then exchange M (endSite (i+1) hi) (endSite i (by omega)) h else 1

theorem relations (L M : ℕ) (h : Radius η r) : Signed.Relations L (gen L M h) := by
  constructor
  · intro i
    cases i <;> rw [gen] <;> split <;> simp [square_sign,square_ex]
  · intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      rw [gen]
      split
      · cases i with
        | zero =>
          rw [gen,dite_eq_left (by omega)]
          exact sign_far _ _ (end_ne (by omega)) (end_ne (by omega))
        | succ i =>
          rw [gen,dite_eq_left (by omega)]
          exact exchange_far _ _ (end_ne (by omega)) (end_ne (by omega))
            (end_ne (by omega)) (end_ne (by omega))
      exact Commute.one_right _
  · intro i hi hL
    cases i with
    | zero => omega
    | succ i =>
      simp only [gen,dite_eq_left hL,dite_eq_left (show i+1<L by omega)]
      exact (exchange_braid _ _ (end_ne (by omega)) (end_ne (by omega)) (end_ne (by omega))).symm
  intro hL
  simp only [gen,dite_eq_left hL,dite_eq_left (show 0<L by omega)]
  exact reflect _ _ (end_ne (by omega))

end XXZ.Step61.Site.Station

end

/-! Transfer-matrix intertwining and analytic dependence, closed
under composition of the signed permutations. -/
noncomputable section
open Complex Matrix Equiv Filter
open scoped Classical Matrix.Norms.Operator Topology ComplexConjugate
namespace XXZ.Step61.Site.Station
open Bethe

variable {L M : ℕ} {η : ℂ} {r : ℝ}

def act (F : Perm (Space L M)) (x : Nodes L) := (F (x,1)).1

def mat (F : Perm (Space L M)) (x : Nodes L) := (F (x,1)).2

def starSites (x : Nodes L) := fun i => conj (x i)

theorem star_small {x : Nodes L} (hx : Small r x) : Small r (starSites x) :=
  fun i => by simpa [starSites] using hx i

structure Good (η : ℂ) (r : ℝ) (F : Perm (Space L M)) : Prop where
  apply : ∀ x A, F (x,A) = (act F x,mat F x*A)
  zero : act F 0 = 0 ∧ mat F 0 = 1
  small : ∀ x, Small r x → Small r (act F x)
  star : ∀ x, act F (starSites x) = starSites (act F x)
  adj : ∀ x, Small r x → (mat F (starSites x))ᴴ * mat F x = 1
  comm : ∀ x, Small r x → ∀ u, inhomogeneousSectorTransfer L M η (act F x) u * mat F x =
    mat F x * inhomogeneousSectorTransfer L M η x u
  analytic : ∀ (d : ℂ → Nodes L) (t : ℂ), Small r (d t) → AnalyticAt ℂ d t →
    AnalyticAt ℂ (fun z => act F (d z)) t ∧ AnalyticAt ℂ (fun z => mat F (d z)) t

variable {F G : Perm (Space L M)}

theorem Good.act_mul (hF : Good η r F) (G : Perm (Space L M)) (x : Nodes L) :
    act (F*G) x = act F (act G x) := by
  have e := congrArg Prod.fst (hF.apply (act G x) (mat G x))
  exact e

theorem Good.mat_mul (hF : Good η r F) (G : Perm (Space L M)) (x : Nodes L) :
    mat (F*G) x = mat F (act G x) * mat G x :=
  congrArg Prod.snd (hF.apply (act G x) (mat G x))

theorem Good.one : Good η r (1 : Perm (Space L M)) := by
  constructor
  · intro x A
    simp [act,mat]
  · exact ⟨rfl,rfl⟩
  · exact fun _ hx => hx
  · exact fun _ => rfl
  · simp [mat]
  · simp [act,mat]
  exact fun _ _ _ ha => ⟨ha,analyticAt_const⟩

theorem Good.mul (hF : Good η r F) (hG : Good η r G) : Good η r (F*G) := by
  constructor
  · intro x A
    rw [Perm.mul_apply,hG.apply,hF.apply,hF.act_mul,hF.mat_mul,mul_assoc]
  · rw [hF.act_mul,hF.mat_mul,hG.zero.1,hG.zero.2,mul_one]
    exact hF.zero
  · intro x hx
    rw [hF.act_mul]
    exact hF.small _ (hG.small _ hx)
  · intro x
    rw [hF.act_mul,hF.act_mul,hG.star,hF.star]
  · intro x hx
    rw [hF.mat_mul,hF.mat_mul,hG.star,conjTranspose_mul,mul_assoc,←mul_assoc _ _ (mat G x),
      hF.adj _ (hG.small _ hx),one_mul,hG.adj _ hx]
  · intro x hx u
    rw [hF.act_mul,hF.mat_mul,←mul_assoc,hF.comm _ (hG.small _ hx),mul_assoc,
      hG.comm _ hx,←mul_assoc]
  intro d t hx ha
  obtain ⟨hs,hm⟩ := hG.analytic d t hx ha
  obtain ⟨hq,hp⟩ := hF.analytic _ t (hG.small _ hx) hs
  simp only [hF.act_mul,hF.mat_mul]
  exact ⟨hq,hp.mul hm⟩

theorem Good.pow (hF : Good η r F) (k : ℕ) : Good η r (F^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Good.one
  | succ k ih => rw [pow_succ]; exact ih.mul hF

theorem good_sign (M : ℕ) (a : Fin L) (ha : a.val + 1 = L) :
    Good η r (sign M a) := by
  constructor
  · intro x A
    simp [act,mat,sign_apply]
  · refine ⟨?_,rfl⟩
    change turn a 0 = 0
    simp [turn]
  · exact fun x hx => (turn_small a x).mpr hx
  · intro x
    funext i
    by_cases hi : i=a <;> simp [act,sign_apply,turn,hi,starSites]
  · simp [mat,sign_apply]
  · intro x hx u
    simp [act,mat,sign_apply,turn,inhomogeneousSectorTransfer_last_sign M a ha]
  intro d t _ ha
  refine ⟨analyticAt_pi_iff.mpr ?_,analyticAt_const⟩
  intro i
  by_cases hi : i=a
  · subst i
    simp only [act,sign_apply,turn_apply]
    exact (analyticAt_pi_iff.mp ha a).neg
  simpa [act,sign_apply,turn,hi] using analyticAt_pi_iff.mp ha i

theorem regular_checked (M : ℕ) (a b : Fin L) (h : Radius η r) {t : ℂ} {v : ℂ → ℂ}
    (hv : AnalyticAt ℂ v t) (hn : ‖v t‖ < 2*r) :
    AnalyticAt ℂ (fun z => checkedR M a b η (v z)) t := by
  have ha : AnalyticAt ℂ (fun z => sinh (v z + η) / sinh η) t :=
    (analyticAt_sinh.comp (hv.add (analyticAt_const (v := η)))).div_const
  have hb : AnalyticAt ℂ (fun z => sinh (v z) / sinh η) t :=
    (analyticAt_sinh.comp hv).div_const
  apply matrix_analyticAt_of_entries
  intro s q
  simp only [checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv (div_ne_zero (h.bound _ hn) h.hs)).mul
  by_cases e : sectorBits s a = sectorBits s b
  · simp only [ite_eq_left e]
    exact ha.mul analyticAt_const
  · simp only [ite_eq_right e]
    exact (hb.mul analyticAt_const).add analyticAt_const

theorem good_exchange (M : ℕ) (a b : Fin L) (hab : a.val + 1 = b.val) (h : Radius η r) :
    Good η r (exchange M a b h) := by
  have hm (x : Nodes L) (hx : Small r x) :
      mat (exchange M a b h) x = checkedR M a b η (x b - x a) := by
    simp [mat,ex_apply,hx]
  have he (x : Nodes L) : act (exchange M a b h) x = x ∘ swap a b := rfl
  constructor
  · intro x A
    by_cases hx : Small r x <;> simp [act,mat,ex_apply,hx]
  · refine ⟨rfl,?_⟩
    rw [hm _ (fun i => by simpa using h.pos)]
    simp [checkedR_zero _ _ _ h.hs]
  · exact fun x hx => (swap_small a b x).mpr hx
  · exact fun _ => rfl
  · intro x hx
    rw [hm _ (star_small hx),hm _ hx]
    unfold starSites
    rw [←map_sub,crossed _ _ _ h.imag]
    exact checked_inv _ _ _ h.hs (h.bound _ (hx.sub a b))
      (h.bound _ (by rw [norm_neg]; exact hx.sub a b))
  · intro x hx u
    rw [he,hm _ hx]
    exact inhomogeneousSectorTransfer_adjacent M hab h.hs x u
  intro d t hx ha
  refine ⟨analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mp ha (swap a b i)),?_⟩
  have hs : ∀ᶠ z in 𝓝 t, Small r (d z) :=
    eventually_all.mpr fun i =>
      (analyticAt_pi_iff.mp ha i).continuousAt.norm.eventually (gt_mem_nhds (hx i))
  exact (regular_checked M a b h ((analyticAt_pi_iff.mp ha b).sub (analyticAt_pi_iff.mp ha a))
    (hx.sub a b)).congr (hs.mono fun z hz => (hm _ hz).symm)

theorem good_gen (L M : ℕ) (h : Radius η r) (k : ℕ) : Good η r (gen L M h k) := by
  cases k with
  | zero =>
    rw [gen]
    split
    · exact good_sign _ _ (by simp only [endSite]; omega)
    exact Good.one
  | succ k =>
    rw [gen]
    split
    · exact good_exchange _ _ _ (by simp only [endSite]; omega) h
    exact Good.one

theorem good_cycle (L M : ℕ) (h : Radius η r) (k : ℕ) :
    Good η r (Signed.cycle (gen L M h) k) := by
  induction k with
  | zero => exact Good.one
  | succ k ih => exact ih.mul (good_gen L M h k)

theorem good_reverse (L M : ℕ) (h : Radius η r) (k : ℕ) :
    Good η r (Signed.reverse (gen L M h) k) := by
  induction k with
  | zero => exact Good.one
  | succ k ih => exact (good_cycle L M h (k+1)).mul ih

end XXZ.Step61.Site.Station

end

/-! The site maps of the two signed permutations. -/
noncomputable section
open Complex Matrix Equiv
open scoped Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site.Station
open Bethe Step37

variable {L M k : ℕ} {η : ℂ} {r : ℝ}

theorem act_cycle (M : ℕ) (h : Radius η r) (hk : k < L) (x : Nodes L) :
    act (Signed.cycle (gen L M h) (k+1)) x = fcShiftCycle (endSite k hk) x := by
  induction k generalizing x with
  | zero =>
    rw [Signed.cycle,Signed.cycle,one_mul,gen,dite_eq_left hk,
      fcShiftCycle_last _ (by simp only [endSite]; omega)]
    rfl
  | succ k ih =>
    have hl : k < L := by omega
    have e : (endSite (k+1) hk).val + 1 = (endSite k hl).val := by
      simp only [endSite]
      omega
    rw [Signed.cycle,(good_cycle L M h _).act_mul,ih hl,gen,dite_eq_left hk,fcShiftCycle_step e]
    rfl

theorem act_reverse (M : ℕ) (h : Radius η r) (hk : k ≤ L) (x : Nodes L) (j : Fin L) :
    act (Signed.reverse (gen L M h) k) x j =
      if hj : j.val + k < L then x j else -x ⟨2*L-k-1-j.val,by omega⟩ := by
  induction k generalizing j with
  | zero =>
    rw [dite_eq_left (by omega)]
    rfl
  | succ k ih =>
    have hl : k < L := hk
    rw [Signed.reverse,(good_cycle L M h _).act_mul,act_cycle M h hl,fcShiftCycle]
    by_cases hj : j.val + (k+1) < L
    · rw [dite_eq_left hj,ite_eq_left (show j < endSite k hl by
        simp only [Fin.lt_def,endSite]; omega),ih hl.le,dite_eq_left (by omega)]
    rw [dite_eq_right hj,ite_eq_right (show ¬j < endSite k hl by
      simp only [Fin.lt_def,endSite]; omega)]
    by_cases ht : j.val + 1 < L
    · rw [dite_eq_left ht,ih hl.le,dite_eq_right (by dsimp; omega)]
      congr 2
      apply Fin.ext
      dsimp
      omega
    rw [dite_eq_right ht,ih hl.le,dite_eq_left (by simp only [endSite]; omega)]
    congr 2
    apply Fin.ext
    simp only [endSite]
    omega

theorem act_cycle_start (M : ℕ) (h : Radius η r) (p : Fin L) (x : Nodes L) :
    act (Signed.cycle (gen L M h) (L-p.val)) x = fcShiftCycle p x := by
  have hk : L-p.val-1 < L := by omega
  have e : endSite _ hk = p := Fin.ext (by simp only [endSite]; omega)
  have ht := act_cycle M h hk x
  rwa [e,show L-p.val-1+1=L-p.val by omega] at ht

end XXZ.Step61.Site.Station

end
