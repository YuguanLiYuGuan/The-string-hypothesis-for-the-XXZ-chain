import AnnalsGibbs.ProductPass

/-!
Section 3, Lemma 3.1. Adapt the project's diagonal and off-diagonal
arguments from XXZ.PhaseFourSiteStripTrace (Silent.prefix through
Silent.zero). The pivots use only p η j with 1 ≤ j ≤ M. In particular
the trace test also works at the terminal dimension D=M+1, even when
p η (M+1) vanishes. We test the actual normalized products.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Recovery
open Matrix Complex
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 750000
variable {M k : ℕ} {η v : ℂ} {G : EndSpace M}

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

theorem leading (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v M G) : G 0 0 = 0 := by
  obtain ⟨H,hh,he⟩ := copy_prefix hp h le_rfl
  rw [Nat.sub_self,Silent,Matrix.trace] at hh
  have h₀ (i : Fin (M+1)) : Matrix.diag H i=G 0 0 := he i (by omega)
  simp only [h₀,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (by omega : M+1 ≠ 0))

theorem diagonal (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v (M+k) G) (hk : k≤M) :
    G ⟨k,by omega⟩ ⟨k,by omega⟩ = 0 := by
  induction k generalizing G with
  | zero => exact leading hp h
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

theorem diagonal_all (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (h : Silent η v (2*M) G) (i : Fin (M+1)) :
    G i i = 0 := diagonal hp (h.weaken (by omega : M+i.val ≤ 2*M)) (by omega)

theorem lower (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : i.val=j.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show i=j from Fin.ext e]
    exact diagonal_all hp h _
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

theorem upper (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (2*M+k) G) (i j : Fin (M+1)) (e : j.val=i.val+k) : G i j=0 := by
  induction k generalizing G i j with
  | zero =>
    rw [show j=i from Fin.ext e]
    exact diagonal_all hp h _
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

theorem recover (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (h : Silent η v (3*M) G) : G=0 := by
  ext i j
  rcases le_total j.val i.val with hij|hij
  · exact lower hp hi hv (h.weaken (by omega : 2*M+(i.val-j.val)≤3*M)) i j (by omega)
  exact upper hp hi hv (h.weaken (by omega : 2*M+(j.val-i.val)≤3*M)) i j (by omega)


theorem silent_of_traces
    (h : ∀ n ≤ k, ∀ x y : Bits n, (word M η v x y G).trace = 0) :
    Silent η v k G := by
  induction k generalizing G with
  | zero => exact h 0 le_rfl (fun _ => false) (fun _ => false)
  | succ k ih =>
    rw [Silent]
    refine ⟨ih (fun n hn => h n (by omega)),fun a b => ih ?_⟩
    intro n hn x y
    have he := h (n+1) (by omega) (Fin.cons a x) (Fin.cons b y)
    rw [word_cons,LinearMap.comp_apply] at he
    exact he

theorem normalized_recovery
    (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (h : ∀ n ≤ 3*M, ∀ x y : Bits n, (action M η v x y G).trace = 0) :
    G = 0 := by
  have hg : scalar M η v ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hv])) (sinh_off hv)
  apply recover hp hi hv
  apply silent_of_traces
  intro n hn x y
  have he := h n hn x y
  rw [action,trace_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (pow_ne_zero n hg))

theorem strip_recovery {a x t : ℝ} (b : Bool)
    (ha : ∀ j : ℕ, 0 < j → j ≤ M → Real.sin (j*a) ≠ 0) (hx : x ≠ 0)
    (h : ∀ n ≤ 3*M, ∀ u w : Bits n, (action M (MetricForm.Line.anisotropy a)
      (MetricForm.Line.point M b a x t) u w G).trace = 0) :
    G = 0 := by
  apply normalized_recovery _ _ _ h
  · intro j hj hj'
    rw [MetricForm.Line.p_value]
    exact mul_ne_zero (ofReal_ne_zero.mpr (ha j hj hj')) I_ne_zero
  · simp [MetricForm.Line.anisotropy]
  · rw [MetricForm.Line.point_re]
    exact div_ne_zero hx two_ne_zero

theorem strict {Q : EndSpace M → ℝ} (hc : Conservation η v Q)
    (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (hg : G ≠ 0) (ht : G.trace = 0) :
    paths η v Q (3*M) G < factor M η v ^ (3*M) * Q G :=
  lt_of_le_of_ne (hc.bound _ _) fun he => hg (recover hp hi hv (hc.equality hi hv he ht))

theorem positive {Q : EndSpace M → ℝ} (hc : Conservation η v Q)
    (hp : ∀ j, 0 < j → j ≤ M → p η j ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (hq : ∀ X, 0 ≤ Q X) (hg : G ≠ 0) : 0 < Q G :=
  lt_of_le_of_ne (hq G) fun he => hg (recover hp hi hv (hc.silent hq he.symm (3*M)))

#print axioms strict
#print axioms positive
#print axioms gap_ne
#print axioms copy_prefix
#print axioms leading
#print axioms diagonal
#print axioms diagonal_all
#print axioms lower
#print axioms upper
#print axioms recover
#print axioms silent_of_traces
#print axioms normalized_recovery
#print axioms strip_recovery
end XXZ.AnnalsGibbs.Product.Recovery
end
