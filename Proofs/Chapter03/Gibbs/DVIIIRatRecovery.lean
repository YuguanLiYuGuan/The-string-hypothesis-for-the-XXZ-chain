import AnnalsGibbs.DVIIIRatLocal

/-! Rational trace recovery with the same word length 3M as ProductRecovery. The projections retain the actual powers of the scalar determinant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

def Silent (η v : ℂ) (k : ℕ) : EndSpace M → Prop :=
  Nat.rec (motive := fun _ => EndSpace M → Prop) (fun G => G.trace = 0)
    (fun _ P G => P G ∧ ∀ a b, P (localAction η v G a b)) k

theorem silent_zero (η v : ℂ) (G : EndSpace M) : Silent η v 0 G = (G.trace = 0) := rfl

theorem silent_succ (η v : ℂ) (G : EndSpace M) (k : ℕ) :
    Silent η v (k+1) G = (Silent η v k G ∧ ∀ a b, Silent η v k (localAction η v G a b)) := rfl

theorem Silent.linear (h : Silent η v k G) (h' : Silent η v k H) (c d : ℂ) :
    Silent η v k (c • G+d • H) := by
  induction k generalizing G H with
  | zero =>
    rw [silent_zero] at h h' ⊢
    rw [trace_add,trace_smul,trace_smul,h,h',smul_zero,smul_zero,add_zero]
  | succ k ih =>
    rw [silent_succ] at h h' ⊢
    refine ⟨ih h.1 h'.1,fun a b => ?_⟩
    rw [localAction_linear]
    exact ih (h.2 a b) (h'.2 a b)

theorem Silent.weaken {l : ℕ} (h : Silent η v k G) (hl : l ≤ k) : Silent η v l G := by
  induction hl with
  | refl => exact h
  | step _ ih => rw [silent_succ] at h;exact ih h.1


theorem gap_ne (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hk : 0<k) (hM : k≤M) : gap M η k ≠ 0 :=
  mul_ne_zero (hp _ hk (by omega)) (hp _ (by omega) (by omega))

theorem copy_prefix (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v M G) (hk : k ≤ M) :
    ∃ H : EndSpace M, Silent η v (M-k) H ∧
      ∀ i : Fin (M+1), i.val≤k → H i i = G 0 0 := by
  induction k with
  | zero =>
    exact ⟨G,h,fun i hi => by rw [show i=0 from Fin.ext (show i.val=0 by omega)]⟩
  | succ k ih =>
    obtain ⟨H,hs,he⟩ := ih (by omega)
    have hn := gap_ne hp (by omega : 0<k+1) hk
    rw [show M-k=M-(k+1)+1 by omega,silent_succ] at hs
    let c := (scalar M η v + gap M η (k+1)) / gap M η (k+1)
    let d := -(gap M η (k+1))⁻¹
    refine ⟨_,hs.1.linear (hs.2 false false) c d,?_⟩
    intro i hi
    have hh : (lowerIndex i).val ≤ k := by unfold lowerIndex;dsimp;omega
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,action_up,he _ hh]
    simp only [smul_eq_mul,c,d]
    rcases hi.eq_or_lt with h'|h'
    · rw [h'];field_simp;ring
    rw [he _ (by omega)]
    field_simp
    ring

theorem leading (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v M G) : G 0 0 = 0 := by
  obtain ⟨H,hh,he⟩ := copy_prefix hp h le_rfl
  rw [Nat.sub_self,silent_zero,Matrix.trace] at hh
  have h₀ (i : Fin (M+1)) : Matrix.diag H i=G 0 0 := he i (by omega)
  simp only [h₀,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (by omega : M+1 ≠ 0))

theorem diagonal (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v (M+k) G) (hk : k≤M) :
    G ⟨k,by omega⟩ ⟨k,by omega⟩ = 0 := by
  induction k generalizing G with
  | zero => exact leading hp h
  | succ k ih =>
    rw [←Nat.add_assoc,silent_succ] at h
    let i : Fin (M+1) := ⟨k,by omega⟩
    have h₁ : G i i = 0 := ih h.1 (by omega)
    have h₂ : localAction η v G true true i i=0 := ih (h.2 true true) (by omega)
    rw [action_down,h₁,mul_zero,zero_sub,neg_eq_zero] at h₂
    have hn := gap_ne hp (by dsimp [i];omega : 0<M-i.val) (by omega)
    have he : higherIndex i=⟨k+1,by omega⟩ := Fin.ext (min_eq_left hk)
    rw [he] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left hn

theorem diagonal_all (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v (2*M) G) (i : Fin (M+1)) :
    G i i = 0 := diagonal hp (h.weaken (by omega : M+i.val ≤ 2*M)) (by omega)

def Shifts (η v : ℂ) := ∀ j, S η v j ≠ 0

theorem shift_succ (h : Shifts η v) (k : ℕ) : S η (v+η) k ≠ 0 := by
  have hh := h (k+1)
  rw [S,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc,add_right_comm] at hh
  exact hh

theorem lower (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : i.val=j.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show i=j from Fin.ext e]
    exact diagonal_all hp h _
  | succ k ih =>
    rw [←Nat.add_assoc,silent_succ] at h
    have hh (i j : Fin (M+1)) (he : i.val=j.val+(k+1))
        (h₀ : incoming η (j,false) = 0 ∨ G (lowerIndex i) (lowerIndex j)=0) :
        G i j = 0 := by
      have hv' := ih (h.2 true false) (lowerIndex i) j (by simp [lowerIndex];omega)
      rw [action_lower,show higherIndex (lowerIndex i)=i from
        Fin.ext (by simp [lowerIndex,higherIndex];omega)] at hv'
      have hz : S η (v+η) (M-(M-(lowerIndex i).val)) * incoming η (j,false) *
          G (lowerIndex i) (lowerIndex j) = 0 := by
        rcases h₀ with h₀|h₀ <;> simp [h₀]
      rw [hz,neg_zero,zero_add] at hv'
      have hs : S η v j.val ≠ 0 := hv _
      exact (mul_eq_zero.mp hv').resolve_left (mul_ne_zero
        (hp _ (by simp [lowerIndex];omega) (by omega)) hs)
    induction j using Fin.induction generalizing i with
    | zero => exact hh i 0 e (.inl (by simp [incoming,depth]))
    | succ j hj =>
      apply hh i j.succ e
      right
      have h₁ : lowerIndex j.succ = j.castSucc := by ext;simp [lowerIndex]
      rw [h₁]
      exact hj (lowerIndex i) (by simp [lowerIndex] at *;omega)

theorem upper (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : j.val=i.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show j=i from Fin.ext e]
    exact diagonal_all hp h _
  | succ k ih =>
    rw [←Nat.add_assoc,silent_succ] at h
    have hh (i j : Fin (M+1)) (he : j.val=i.val+(k+1))
        (h₀ : p η i.val = 0 ∨ G (lowerIndex i) (lowerIndex j)=0) :
        G i j = 0 := by
      have hv' := ih (h.2 false true) i (lowerIndex j) (by simp [lowerIndex];omega)
      rw [action_upper,show higherIndex (lowerIndex j)=j from
        Fin.ext (by simp [lowerIndex,higherIndex];omega)] at hv'
      have hz : p η i.val * S η v (M-(lowerIndex j).val) * G (lowerIndex i) (lowerIndex j) = 0 := by
        rcases h₀ with h₀|h₀ <;> simp [h₀]
      rw [hz,add_zero,neg_eq_zero] at hv'
      have hs : S η (v+η) (M-i.val) ≠ 0 := shift_succ hv _
      have hn : incoming η (lowerIndex j,true) ≠ 0 := by
        simp only [incoming,depth,ite_true,lowerIndex]
        rw [ite_eq_right (by omega : M-(j.val-1)≠0)]
        exact hp _ (by omega) (by omega)
      exact (mul_eq_zero.mp hv').resolve_left (mul_ne_zero hs hn)
    induction i using Fin.induction generalizing j with
    | zero => exact hh 0 j e (.inl (p_zero η))
    | succ i hi' =>
      apply hh i.succ j e
      right
      have h₁ : lowerIndex i.succ = i.castSucc := by ext;simp [lowerIndex]
      rw [h₁]
      exact hi' (lowerIndex j) (by simp [lowerIndex] at *;omega)

theorem recover (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hv : Shifts η v)
    (h : Silent η v (3*M) G) : G=0 := by
  ext i j
  rcases le_total j.val i.val with hij|hij
  · exact lower hp hv (h.weaken (by omega : 2*M+(i.val-j.val)≤3*M)) i j (by omega)
  exact upper hp hv (h.weaken (by omega : 2*M+(j.val-i.val)≤3*M)) i j (by omega)


def pt (M : ℕ) (x t : ℝ) : ℂ := ((x:ℂ) + t*I - (M+1:ℂ)*I)/2

theorem pt_shifts (M : ℕ) {x : ℝ} (t : ℝ) (hx : x ≠ 0) :
    Shifts I (pt M x t) := by
  intro j h
  have he := congrArg Complex.re h
  simp [S,pt] at he
  exact hx he

theorem p_ne (k : ℕ) (hk : 0 < k) : p I k ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') I_ne_zero

theorem physical_recovery {x t : ℝ} (hx : x ≠ 0)
    (h : Silent I (pt M x t) (3*M) G) : G = 0 :=
  recover (fun j hj _ => p_ne j hj) (pt_shifts M t hx) h

#print axioms silent_zero
#print axioms silent_succ
#print axioms Silent.linear
#print axioms Silent.weaken
#print axioms gap_ne
#print axioms copy_prefix
#print axioms leading
#print axioms diagonal
#print axioms diagonal_all
#print axioms shift_succ
#print axioms lower
#print axioms upper
#print axioms recover
#print axioms pt_shifts
#print axioms p_ne
#print axioms physical_recovery
end XXZ.AnnalsGibbs.Product.Rational
end