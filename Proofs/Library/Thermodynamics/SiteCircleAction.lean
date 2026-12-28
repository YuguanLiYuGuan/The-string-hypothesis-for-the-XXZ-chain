import XXZ.PhaseFourSiteCircleBraid

/-! Realize the signed permutations on the inhomogeneities and on
an arbitrary sector. Outside the open polydisc only the permutation
acts, so no value of a normalized matrix at a pole is needed. -/
noncomputable section
open Complex Matrix Equiv
open scoped Classical ComplexConjugate
namespace XXZ.Step61.Site.Station
open Bethe

abbrev Nodes (L : ℕ) := Fin L → ℂ
abbrev EndMat (L M : ℕ) := Matrix (Sector L M) (Sector L M) ℂ
abbrev Space (L M : ℕ) := Nodes L × EndMat L M

structure Radius (η : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  hs : sinh η ≠ 0
  imag : conj η = -η
  bound : ∀ v : ℂ, ‖v‖ < 2*r → sinh (v+η) ≠ 0

variable {L M : ℕ} {η : ℂ} {r : ℝ} {a b c d : Fin L}

def Small (r : ℝ) (x : Nodes L) := ∀ i, ‖x i‖ < r

theorem Small.sub {x : Nodes L} (hx : Small r x) (a b : Fin L) :
    ‖x b - x a‖ < 2*r := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans_lt (add_lt_add (hx _) (hx _))

theorem swap_small (a b : Fin L) (x : Nodes L) : Small r (x ∘ swap a b) ↔ Small r x :=
  by
    constructor
    · intro h i
      simpa using h (swap a b i)
    exact fun h i => h _

def turn (a : Fin L) (x : Nodes L) := Function.update x a (-x a)

theorem turn_small (a : Fin L) (x : Nodes L) : Small r (turn a x) ↔ Small r x := by
  apply forall_congr'
  intro i
  by_cases h : i = a <;> simp [turn,h]

theorem turn_apply (a : Fin L) (x : Nodes L) : turn a x a = -x a := by simp [turn]

theorem turn_ne (h : a ≠ b) (x : Nodes L) : turn b x a = x a := by simp [turn,h]

def sign (M : ℕ) (a : Fin L) : Perm (Space L M) :=
  Function.Involutive.toPerm (fun x => (turn a x.1,x.2)) (by
    rintro ⟨x,A⟩
    refine Prod.ext ?_ rfl
    change turn a (turn a x) = x
    funext i
    by_cases h : i=a <;> simp [turn,h])

def changeAt (M : ℕ) (a b : Fin L) (η : ℂ) (r : ℝ) (z : Space L M) : Space L M :=
  (z.1 ∘ swap a b, if Small r z.1 then checkedR M a b η (z.1 b - z.1 a) * z.2 else z.2)

def exchange (M : ℕ) (a b : Fin L) (h : Radius η r) : Perm (Space L M) :=
  Function.Involutive.toPerm (changeAt M a b η r) (by
    rintro ⟨x,A⟩
    refine Prod.ext (funext fun i => congrArg x (swap_apply_self _ _ i)) ?_
    simp only [changeAt,swap_small,Function.comp_apply,swap_apply_left,swap_apply_right]
    split_ifs with hx
    · have hd := hx.sub a b
      rw [← mul_assoc,←neg_sub (x b) (x a),checked_inv _ _ _ h.hs (h.bound _ hd)
        (h.bound _ (by rwa [norm_neg])),one_mul]
    rfl)

theorem sign_apply (M : ℕ) (a : Fin L) (x : Space L M) :
    sign M a x = (turn a x.1,x.2) := rfl

theorem ex_apply (M : ℕ) (a b : Fin L) (h : Radius η r) (x : Space L M) :
    exchange M a b h x = (x.1 ∘ swap a b,
      if Small r x.1 then checkedR M a b η (x.1 b - x.1 a) * x.2 else x.2) := rfl

theorem square_sign (M : ℕ) (a : Fin L) : sign M a * sign M a = 1 := by
  exact inv_mul_cancel (sign M a)

theorem square_ex (M : ℕ) (a b : Fin L) (h : Radius η r) :
    exchange M a b h * exchange M a b h = 1 := by
  exact inv_mul_cancel (exchange M a b h)

theorem exchange_braid (M : ℕ) (h : Radius η r) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    exchange M a b h * exchange M b c h * exchange M a b h =
      exchange M b c h * exchange M a b h * exchange M b c h := by
  ext1 z
  obtain ⟨x,A⟩ := z
  simp only [Perm.mul_apply,ex_apply,swap_small]
  refine Prod.ext ?_ ?_
  · funext i
    by_cases ha : i = a
    · simp [ha,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
    by_cases hb : i = b
    · simp [hb,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
    by_cases hc : i = c
    · simp [hc,swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm]
    simp [swap_apply_of_ne_of_ne ha hb,swap_apply_of_ne_of_ne hb hc]
  split_ifs with hx
  · simp only [Function.comp_apply,swap_apply_left,swap_apply_right,
      swap_apply_of_ne_of_ne ab ac,swap_apply_of_ne_of_ne ac.symm bc.symm,←mul_assoc]
    have he := braid M ab ac bc h.hs (x c - x a) (x b - x a)
    rw [sub_sub_sub_cancel_right] at he
    rw [he]
  rfl

theorem exchange_far (M : ℕ) (h : Radius η r) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) : Commute (exchange M a b h) (exchange M c d h) := by
  unfold Commute SemiconjBy
  ext1 z
  obtain ⟨x,A⟩ := z
  simp only [Perm.mul_apply,ex_apply,swap_small]
  refine Prod.ext ?_ ?_
  · funext i
    by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;> by_cases hd : i=d <;>
      simp_all [Function.comp_def,Equiv.swap_apply_def,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]
  split_ifs
  · simp only [Function.comp_apply,swap_apply_of_ne_of_ne ac ad,swap_apply_of_ne_of_ne bc bd,
      swap_apply_of_ne_of_ne ac.symm bc.symm,swap_apply_of_ne_of_ne ad.symm bd.symm,←mul_assoc]
    rw [far M ac ad bc bd]
  rfl

theorem sign_far (M : ℕ) (h : Radius η r) (ac : a ≠ c) (bc : b ≠ c) :
    Commute (sign M c) (exchange M a b h) := by
  unfold Commute SemiconjBy
  ext1 z
  obtain ⟨x,A⟩ := z
  simp only [Perm.mul_apply,ex_apply,sign_apply,turn_small,turn_ne ac,turn_ne bc]
  refine Prod.ext ?_ rfl
  funext i
  by_cases hi : i=c
  · simp [hi,turn_apply,swap_apply_of_ne_of_ne ac.symm bc.symm]
  have hn : swap a b i ≠ c := by
    by_cases ha : i=a
    · simpa [ha] using bc
    by_cases hb : i=b
    · simpa [hb] using ac
    rwa [swap_apply_of_ne_of_ne ha hb]
  simp only [turn_ne hi,Function.comp_apply,turn_ne hn]

theorem reflect (M : ℕ) (h : Radius η r) (ab : a ≠ b) :
    sign M b * exchange M a b h * sign M b * exchange M a b h =
      exchange M a b h * sign M b * exchange M a b h * sign M b := by
  ext1 z
  obtain ⟨x,A⟩ := z
  simp only [Perm.mul_apply,ex_apply,sign_apply,turn_small,swap_small]
  refine Prod.ext ?_ ?_
  · funext i
    by_cases ha : i=a
    · simp [ha,turn_apply,turn_ne ab]
    by_cases hb : i=b
    · simp [hb,turn_apply,turn_ne ab]
    simp [turn_ne hb,swap_apply_of_ne_of_ne ha hb]
  simp only [Function.comp_apply,turn_apply,turn_ne ab,swap_apply_left,swap_apply_right]
  split_ifs
  · rw [← mul_assoc,← mul_assoc,same]
    congr 3 <;> ring
  rfl

end XXZ.Step61.Site.Station

end

