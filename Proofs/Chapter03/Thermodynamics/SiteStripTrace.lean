import XXZ.PhaseFourSiteStripProjection

/-! Step 69 §4. Use the diagonal and the two neighboring
diagonals of the conjugation in (9). -/
noncomputable section
open Matrix Complex
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k : ℕ} {η v : ℂ}

def incoming (η : ℂ) (q : State M) :=
  if depth q = 0 then 0 else p η (M+1-depth q)

theorem incoming_eq (η : ℂ) (q r : State M) :
    p η (depth r) * (if opposite r=q then 1 else 0) =
      incoming η q * (if opposite q=r then 1 else 0) := by
  by_cases h : depth q=0
  · rw [incoming,ite_eq_left h,zero_mul]
    by_cases g : depth r=0
    · rw [g,p_zero,zero_mul]
    have he := (opposite_spec r g).1
    have hr := depth_le r
    rw [ite_eq_right (show opposite r≠q by intro e;rw [e,h] at he;omega),mul_zero]
  rw [incoming,ite_eq_right h]
  by_cases g : opposite q=r
  · subst r
    rw [(opposite_spec q h).1,(opposite_spec q h).2]
    simp
  rw [ite_eq_right g,mul_zero]
  by_cases hr : depth r=0
  · rw [hr,p_zero,zero_mul]
  have e : opposite r≠q := by rintro rfl;exact g (opposite_spec r hr).2
  rw [ite_eq_right e,mul_zero]

theorem L_transpose_apply (η v : ℂ) (f : State M → ℂ) (q : State M) :
    ((L M η v)ᵀ *ᵥ f) q =
      S η v (M-depth q) * f q + incoming η q * f (opposite q) := by
  simp only [Matrix.mulVec,dotProduct,L,Matrix.transpose_apply,Matrix.of_apply,incoming_eq η q]
  simp [add_mul,Finset.sum_add_distrib]

theorem inverse_block (η v : ℂ) (G : EndSpace M) (i j : State M) :
    (spinLift G * (-L M η (-v-M*η))) i j =
      S η v (depth j) * spinLift G i j - incoming η j * spinLift G i (opposite j) := by
  have hh : S η (-v-M*η) (M-depth j) = -S η v (depth j) := by
    rw [S,S,Nat.cast_sub (depth_le j),←sinh_neg];congr 1;ring
  rw [Matrix.mul_neg,Matrix.neg_apply]
  change -((spinLift G * L M η (-v-M*η))ᵀ j i) = _
  rw [Matrix.transpose_mul]
  change -(((L M η (-v-M*η))ᵀ *ᵥ fun q => spinLift G i q) j)=_
  rw [L_transpose_apply,hh]
  ring

theorem localAction_entry (η v : ℂ) (G : EndSpace M) (i j : State M) :
    localAction η v G i.2 j.2 i.1 j.1 =
      S η (v+η) (M-depth i) * (S η v (depth j) * spinLift G i j -
        incoming η j * spinLift G i (opposite j)) +
      p η (depth i) * (S η v (depth j) * spinLift G (opposite i) j -
        incoming η j * spinLift G (opposite i) (opposite j)) := by
  let A := spinLift G * (-L M η (-v-M*η))
  rw [localAction,Matrix.of_apply,Prod.mk.eta,Prod.mk.eta,Matrix.mul_assoc]
  change (L M η (v+η) *ᵥ (fun r => A r j)) i = _
  rw [L_apply]
  simp only [A,inverse_block]

def gap (M : ℕ) (η : ℂ) (k : ℕ) := p η k * p η (M+1-k)

theorem S_product (η v : ℂ) (hk : k≤M) :
    S η (v+η) (M-k) * S η v k = scalar M η v + gap M η k := by
  have h := determinant η (v+η) hk
  rw [add_sub_cancel_right,show S η (v+η) M=S η v (M+1) by unfold S;congr 1;push_cast;ring] at h
  unfold scalar gap
  rw [mul_comm _ (S η v k)]
  exact sub_eq_iff_eq_add.mp h

def lowerIndex (i : Fin (M+1)) : Fin (M+1) := ⟨i.val-1,by omega⟩
def higherIndex (i : Fin (M+1)) : Fin (M+1) := ⟨min (i.val+1) M,by omega⟩

theorem action_up (η v : ℂ) (G : EndSpace M) (i : Fin (M+1)) :
    localAction η v G false false i i =
      (scalar M η v + gap M η i.val)*G i i - gap M η i.val*G (lowerIndex i) (lowerIndex i) := by
  have h := localAction_entry η v G (i,false) (i,false)
  simp [depth,incoming,opposite,spinLift,←mul_assoc] at h
  rw [S_product η v (show i.val≤M by omega)] at h
  rw [h,sub_eq_add_neg]
  by_cases e : i=0 <;> simp [e,p_zero,gap,lowerIndex]

theorem action_down (η v : ℂ) (G : EndSpace M) (i : Fin (M+1)) :
    localAction η v G true true i i =
      (scalar M η v + gap M η (M-i.val))*G i i - gap M η (M-i.val)*G (higherIndex i) (higherIndex i) := by
  have h := localAction_entry η v G (i,true) (i,true)
  simp [depth,incoming,opposite,spinLift,←mul_assoc] at h
  rw [S_product η v (show M-i.val≤M by omega)] at h
  rw [h,sub_eq_add_neg]
  by_cases e : M-i.val=0 <;> simp [e,p_zero,gap,higherIndex]

theorem localAction_linear (η v : ℂ) (a b : Bool) (c d : ℂ) (G H : EndSpace M) :
    localAction η v (c • G+d • H) a b =
      c • localAction η v G a b + d • localAction η v H a b := by
  have he : spinLift (c • G+d • H) = c • spinLift G+d • spinLift H := by
    ext i j;simp [spinLift];split <;> simp
  ext i j
  simp only [localAction,he,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,Matrix.of_apply,
    Matrix.add_apply,Matrix.smul_apply]

/-- All traces in (11) of length at most the indicated integer vanish. -/
def Silent (η v : ℂ) : ℕ → EndSpace M → Prop
  | 0, G => G.trace = 0
  | l+1, G => Silent η v l G ∧ ∀ a b, Silent η v l (localAction η v G a b)

variable {G H : EndSpace M}

theorem Silent.linear (h : Silent η v k G) (h' : Silent η v k H) (c d : ℂ) :
    Silent η v k (c • G+d • H) := by
  induction k generalizing G H with
  | zero =>
    rw [Silent] at h h' ⊢
    rw [trace_add,trace_smul,trace_smul,h,h',smul_zero,smul_zero,add_zero]
  | succ k ih =>
    rw [Silent] at h h' ⊢
    refine ⟨ih h.1 h'.1,fun a b => ?_⟩
    rw [localAction_linear]
    exact ih (h.2 a b) (h'.2 a b)

theorem Silent.weaken {l : ℕ} (h : Silent η v k G) (hl : l ≤ k) : Silent η v l G := by
  induction hl with
  | refl => exact h
  | step _ ih => rw [Silent] at h;exact ih h.1


end XXZ.Step61.Site.Fusion.Spin
end

/-! The factors I+N₊/bⱼ² of step 69 §4 can be applied in
order 1,…,M. After j steps the first j+1 entries are constant.
This also works when some of the bⱼ² are equal. -/
noncomputable section
open Matrix Complex
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k : ℕ} {η v : ℂ} {G : EndSpace M}

theorem gap_ne (hp : Regular M η) (hk : 0<k) (hM : k≤M) : gap M η k ≠ 0 :=
  mul_ne_zero (hp _ hk (by omega)) (hp _ (by omega) (by omega))

theorem Silent.prefix (hp : Regular M η) (h : Silent η v M G) (hk : k ≤ M) :
    ∃ H : EndSpace M, Silent η v (M-k) H ∧
      ∀ i : Fin (M+1), i.val≤k → H i i = G 0 0 := by
  induction k with
  | zero =>
    exact ⟨G,h,fun i hi => by rw [show i=0 from Fin.ext (show i.val=0 by omega)]⟩
  | succ k ih =>
    obtain ⟨H,hs,he⟩ := ih (by omega)
    have hn := gap_ne hp (by omega : 0<k+1) hk
    rw [show M-k=M-(k+1)+1 by omega,Silent] at hs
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

theorem Silent.leading (hp : Regular M η) (h : Silent η v M G) : G 0 0 = 0 := by
  obtain ⟨H,hh,he⟩ := h.prefix hp le_rfl
  rw [Nat.sub_self,Silent,Matrix.trace] at hh
  have h₀ (i : Fin (M+1)) : Matrix.diag H i=G 0 0 := he i (by omega)
  simp only [h₀,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (by omega : M+1 ≠ 0))

theorem Silent.diagonal (hp : Regular M η) (h : Silent η v (M+k) G) (hk : k≤M) :
    G ⟨k,by omega⟩ ⟨k,by omega⟩ = 0 := by
  induction k generalizing G with
  | zero => exact h.leading hp
  | succ k ih =>
    rw [←Nat.add_assoc,Silent] at h
    let i : Fin (M+1) := ⟨k,by omega⟩
    have h₁ : G i i = 0 := ih h.1 (by omega)
    have h₂ : localAction η v G true true i i=0 := ih (h.2 true true) (by omega)
    rw [action_down,h₁,mul_zero,zero_sub,neg_eq_zero] at h₂
    have hn := gap_ne hp (by dsimp [i];omega : 0<M-i.val) (by omega)
    have he : higherIndex i=⟨k+1,by omega⟩ := Fin.ext (min_eq_left hk)
    rw [he] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left hn

end XXZ.Step61.Site.Fusion.Spin
end

/-! For Re v ≠ 0 every Sⱼ is nonzero. For the lower and upper
diagonals in (11) one can use the first and last entries,
respectively, as pivots throughout. -/
noncomputable section
open Matrix Complex
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k : ℕ} {η v : ℂ} {G : EndSpace M}

theorem action_lower (η v : ℂ) (G : EndSpace M) (i j : Fin (M+1)) :
    localAction η v G true false i j =
      -(S η (v+η) (M-(M-i.val)) * incoming η (j,false) * G i (lowerIndex j)) +
      p η (M-i.val) * S η v j.val * G (higherIndex i) j := by
  have h := localAction_entry η v G (i,true) (j,false)
  simp [depth,opposite,spinLift] at h
  rw [h]
  unfold higherIndex lowerIndex
  ring

theorem action_upper (η v : ℂ) (G : EndSpace M) (i j : Fin (M+1)) :
    localAction η v G false true i j =
      -(S η (v+η) (M-i.val) * incoming η (j,true) * G i (higherIndex j)) +
      p η i.val * S η v (M-j.val) * G (lowerIndex i) j := by
  have h := localAction_entry η v G (i,false) (j,true)
  simp [depth,opposite,spinLift] at h
  rw [h]
  unfold higherIndex lowerIndex
  ring

theorem Silent.diagonal_all (hp : Regular M η) (h : Silent η v (2*M) G) (i : Fin (M+1)) :
    G i i = 0 := (h.weaken (by omega : M+i.val ≤ 2*M)).diagonal hp (by omega)

theorem Silent.lower (hp : Regular M η) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : i.val=j.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show i=j from Fin.ext e]
    exact h.diagonal_all hp _
  | succ k ih =>
    rw [←Nat.add_assoc,Silent] at h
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
      have hs : S η v j.val ≠ 0 := sinh_off (by simp [hi,hv])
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

theorem Silent.upper (hp : Regular M η) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : j.val=i.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show j=i from Fin.ext e]
    exact h.diagonal_all hp _
  | succ k ih =>
    rw [←Nat.add_assoc,Silent] at h
    have hh (i j : Fin (M+1)) (he : j.val=i.val+(k+1))
        (h₀ : p η i.val = 0 ∨ G (lowerIndex i) (lowerIndex j)=0) :
        G i j = 0 := by
      have hv' := ih (h.2 false true) i (lowerIndex j) (by simp [lowerIndex];omega)
      rw [action_upper,show higherIndex (lowerIndex j)=j from
        Fin.ext (by simp [lowerIndex,higherIndex];omega)] at hv'
      have hz : p η i.val * S η v (M-(lowerIndex j).val) * G (lowerIndex i) (lowerIndex j) = 0 := by
        rcases h₀ with h₀|h₀ <;> simp [h₀]
      rw [hz,add_zero,neg_eq_zero] at hv'
      have hs : S η (v+η) (M-i.val) ≠ 0 := sinh_off (by simp [hi,hv])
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

theorem Silent.zero (hp : Regular M η) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (3*M) G) : G=0 := by
  ext i j
  rcases le_total j.val i.val with hij|hij
  · exact (h.weaken (by omega : 2*M+(i.val-j.val)≤3*M)).lower hp hi hv i j (by omega)
  exact (h.weaken (by omega : 2*M+(j.val-i.val)≤3*M)).upper hp hi hv i j (by omega)

end XXZ.Step61.Site.Fusion.Spin
end


