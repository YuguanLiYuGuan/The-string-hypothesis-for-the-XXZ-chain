import XXZ.PhaseFourSiteStripCross

/-! Step 69 §3 (8). Move one auxiliary spin from the first
symmetric tensor to the second. The restriction to each count
of down spins has the bidiagonal entries of (8). -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin

variable {I : Type} [DecidableEq I] {M k l : ℕ} {η v : ℂ}

def merge (M : ℕ) (η : ℂ) (f : Space I) : Aux I := fun l y =>
  p η (M+1-l) * f false l y + p η l * f true (l-1) y

theorem diag_prev (η v : ℂ) (hl : l ≤ M+1) :
    p η (M+1-l) * (S η v (M-l)*S η v (M+1) + p η l*sinh η) =
    p η (M+1-l) * (S η v (M+1-l)*S η v M) := by
  rcases hl.eq_or_lt with h|h
  · simp [h,p_zero]
  have he := diag η v (show M-l ≤ M by omega)
  rw [show M-(M-l)=l by omega,show M-l+1=M+1-l by omega] at he
  rw [he]

theorem off_prev (η v : ℂ) (hl : l ≤ M+1) :
    p η l * (S η v (l-1)*sinh η + p η (M+1-l)*S η v (M+1)) =
    p η l * (p η (M+1-l+1)*S η v M) := by
  by_cases h : l=0
  · simp [h,p_zero]
  have he := off η v (show M+1-l ≤ M by omega)
  rw [show M-(M+1-l)=l-1 by omega] at he
  rw [he]

theorem merge_gate (η v : ℂ) (i : I) (f : Space I) (hl : l ≤ M+1) (x : I → Bool) :
    merge M η (fresh η (v+M*η) i (old M η v i f)) l x =
      S η v M * gate (M+1) η v i (merge M η f) l x := by
  cases hx : x i
  · rw [gate_up η v i _ hl hx]
    simp only [merge,fresh_eq,old_eq,hx,update_self,update_idem,
      (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,Bool.false_eq_true,
      ite_false,ite_true]
    have h := diag_prev η v hl
    have g := off_prev η v hl
    by_cases hh : l = 0
    · simp only [hh,p_zero,zero_mul,add_zero,Nat.sub_zero] at h ⊢
      ring
    rw [show M-(l-1)=M+1-l by omega,show M+1-(l-1)=M+1-l+1 by omega,
      show l-1+1=l by omega]
    linear_combination f false l x * h + f false (l-1) (update x i true) * g
  rw [gate_down η v i _ hl hx]
  simp only [merge,fresh_eq,old_eq,hx,update_self,update_idem,
    (update_eq_self_iff (f:=x) (a:=i)).mpr hx.symm,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,ite_true,Nat.add_sub_cancel,Nat.add_sub_add_right]
  rcases hl.eq_or_lt with h|h
  · simp [h,p_zero]
    ring
  have hh := diag η v (show l-1≤M by omega)
  have g := off η v (show l≤M by omega)
  rw [show M+1-l=M-l+1 by omega]
  by_cases hz : l=0
  · simp only [hz,p_zero,zero_mul,zero_add,add_zero,Nat.sub_zero] at hh g ⊢
    linear_combination
      p η (M+1) * f true 0 (update x i false) * g
  rw [show M-(l-1)=M-l+1 by omega,show l-1+1=l by omega] at hh ⊢
  linear_combination p η l * f true (l-1) x * hh +
    p η (M-l+1) * f true l (update x i false) * g


abbrev Double (I : Type) := ℕ → Aux I

def firstGate (M : ℕ) (η v : ℂ) (i : I) (f : Double I) : Double I := fun k l x =>
  gate M η v i (fun j => f j l) k x

def secondGate (M : ℕ) (η v : ℂ) (i : I) (f : Double I) : Double I :=
  fun k => gate M η v i (f k)

def project (M : ℕ) (η : ℂ) (f : Double I) : Double I := fun k =>
  merge M η (fun b => f (k+b.toNat))

omit [DecidableEq I] in
theorem project_apply (M : ℕ) (η : ℂ) (f : Double I) (k l : ℕ) (x : I → Bool) :
    project M η f k l x =
      p η (M+1-l)*f k l x + p η l*f (k+1) (l-1) x := by simp [project,merge]

set_option maxHeartbeats 420000 in
theorem project_gate (η v : ℂ) (i : I) (f : Double I) (hk : k≤M) (hl : l≤M+2)
    (hs : S η v (M+1) ≠ 0) (x : I → Bool) :
    project (M+1) η (firstGate (M+1) η (v+η) i (secondGate (M+1) η v i f)) k l x =
    firstGate M η (v+η) i (secondGate (M+2) η v i (project (M+1) η f)) k l x := by
  let g := secondGate (M+1) η v i f
  let F := fun k' => fresh η (v+(M+1:ℕ)*η) i (old (M+1) η v i (fun b => f (k'+b.toNat)))
  have hf (b : Bool) (l' : ℕ) (x' : I → Bool) :
      gate M η (v+η) i (fun k' => F k' b l') k x' =
        S η v (M+1) * firstGate (M+1) η (v+η) i g (k+b.toNat) l' x' := by
    have h := symmetric η (v+η) i (fun j => g j l') b hk x'
    rw [joint,old,show v+η+M*η=v+(M+1:ℕ)*η by push_cast;ring,
      show S η (v+η) M=S η v (M+1) by rw [S,S];congr 1;push_cast;ring] at h
    have hh : (fun k' => F k' b l') =
        fresh η (v+(M+1:ℕ)*η) i (inc (fun j => g j l')) b := by
      funext r y
      simp only [F,fresh,inc,g,secondGate,old]
    rw [hh]
    exact h
  have hg (k' : ℕ) (y : I → Bool) :
      merge (M+1) η (F k') l y =
        S η v (M+1) * secondGate (M+2) η v i (project (M+1) η f) k' l y :=
    merge_gate η v i (fun b => f (k'+b.toNat)) hl y
  apply mul_left_cancel₀ hs
  rw [project_apply]
  change S η v (M+1) * (p η (M+1+1-l) * firstGate (M+1) η (v+η) i g k l x +
      p η l*firstGate (M+1) η (v+η) i g (k+1) (l-1) x) = _
  have e₁ := hf false l x
  have e₂ := hf true (l-1) x
  simp only [Bool.toNat_false,Nat.add_zero] at e₁
  simp only [Bool.toNat_true] at e₂
  rw [mul_add,mul_left_comm (S η v (M+1)),mul_left_comm (S η v (M+1)) (p η l),
    ←e₁,←e₂,firstGate]
  have he : S η v (M+1) • (fun k' => secondGate (M+2) η v i (project (M+1) η f) k' l) =
      (fun k' y => merge (M+1) η (F k') l y) :=
    funext fun k' => funext fun y => (hg k' y).symm
  have heq := congrArg (fun z => gate M η (v+η) i z k x) he
  simp only [gate_smul,Pi.smul_apply,smul_eq_mul] at heq
  rw [heq]
  simp only [merge,gate]
  split_ifs <;> ring

end XXZ.Step61.Site.Fusion.Spin
end

/-! The map Π of (8) has full row rank. Adjoin the coefficient
at (0,M). The resulting square map is injective by triangular
elimination on each antidiagonal. -/
noncomputable section
open Complex Function Module
namespace XXZ.Step61.Site.Fusion.Spin
variable {M : ℕ} {η : ℂ}

abbrev Before (M : ℕ) := Fin (M+1) × Fin (M+1) → ℂ
abbrev After (M : ℕ) := Fin M × Fin (M+2) → ℂ

def coeff (f : Before M) (k l : ℕ) :=
  f (⟨min k M,by omega⟩,⟨min l M,by omega⟩)

def projection (M : ℕ) (η : ℂ) : Before M →ₗ[ℂ] After M where
  toFun f q := p η (M+1-q.2.val) * coeff f q.1.val q.2.val +
    p η q.2.val * coeff f (q.1.val+1) (q.2.val-1)
  map_add' f g := by funext q; simp [coeff];ring
  map_smul' b f := by funext q; simp [coeff];ring

theorem projection_zero {f : Before M} (h : projection M η f = 0)
    (hp : ∀ j, 0<j → j≤M+1 → p η j ≠ 0)
    (hz : coeff f 0 M = 0) : f=0 := by
  have he (k l : ℕ) (hk : k<M) (hl : l≤M+1) :
      p η (M+1-l)*coeff f k l + p η l*coeff f (k+1) (l-1) = 0 :=
    congrFun h (⟨k,hk⟩,⟨l,by omega⟩)
  have lo (l k : ℕ) (hkl : k+l<M) : coeff f k l = 0 := by
    induction l generalizing k with
    | zero =>
      have H := he k 0 (by omega) (by omega)
      rw [p_zero,zero_mul,add_zero] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
    | succ l ih =>
      have H := he k (l+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel,ih (k+1) (by omega),mul_zero,add_zero] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
  have up (k l : ℕ) (h₁ : k≤M) (h₂ : l≤M) (h₃ : M≤k+l) : coeff f k l = 0 := by
    induction k generalizing l with
    | zero => rwa [show l=M by omega]
    | succ k ih =>
      have H := he k (l+1) (by omega) (by omega)
      have h₄ : p η (M+1-(l+1))*coeff f k (l+1)=0 := by
        rcases h₂.eq_or_lt with e|e
        · simp [e,p_zero]
        rw [ih (l+1) (by omega) (by omega) (by omega),mul_zero]
      rw [Nat.add_sub_cancel,h₄,zero_add] at H
      exact (mul_eq_zero.mp H).resolve_left (hp _ (by omega) (by omega))
  funext q
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := q
  have H : coeff f k l = 0 := (lt_or_ge (k+l) M).elim (lo l k) (up k l (by omega) (by omega))
  unfold coeff at H
  have e₁ : (⟨min k M,by omega⟩ : Fin (M+1)) = ⟨k,hk⟩ := Fin.ext (min_eq_left (by omega))
  have e₂ : (⟨min l M,by omega⟩ : Fin (M+1)) = ⟨l,hl⟩ := Fin.ext (min_eq_left (by omega))
  rw [e₁,e₂] at H
  exact H

def augmented (M : ℕ) (η : ℂ) : Before M →ₗ[ℂ] (ℂ × After M) where
  toFun f := (coeff f 0 M,projection M η f)
  map_add' f g := by simp [coeff]
  map_smul' b f := by simp [coeff]

theorem projection_rank (hp : ∀ j, 0<j → j≤M+1 → p η j ≠ 0) :
    Surjective (projection M η) ∧ finrank ℂ (LinearMap.ker (projection M η))=1 := by
  have hi : Injective (augmented M η) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    exact projection_zero (congrArg Prod.snd hf) hp (congrArg Prod.fst hf)
  have he : finrank ℂ (Before M) = 1+finrank ℂ (After M) := by
    simp [Before,After]
    ring
  have hs : Surjective (augmented M η) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod,Module.finrank_self,he])).mp hi
  have hs' : Surjective (projection M η) := by
    intro f
    obtain ⟨g,hg⟩ := hs (0,f)
    exact ⟨g,congrArg Prod.snd hg⟩
  have hd := (projection M η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs',finrank_top,he] at hd
  exact ⟨hs',by omega⟩

end XXZ.Step61.Site.Fusion.Spin
end



/-! Step 69 §3 (9). Keep the original normalization of the
first auxiliary basis. The products (-1)^k t_k t_{M-k} are
specified by the recurrence in the paper, up to a common
nonzero scalar. -/
noncomputable section
open Complex Function Matrix
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k l : ℕ} {η v : ℂ}

def wt (M : ℕ) (η : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => -wt M η k * p η (k+1)/p η (M-k)

abbrev EndSpace (M : ℕ) := Matrix (Fin (M+1)) (Fin (M+1)) ℂ

def Regular (M : ℕ) (η : ℂ) := ∀ j, 0<j → j≤M+1 → p η j ≠ 0

theorem regular_angle {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) (M : ℕ) :
    Regular M (Step65.Ray.atAngle a) := (Step65.Ray.pivots (M+1) ha hi).nonzero

theorem wt_ne (hp : Regular M η) (hk : k≤M) : wt M η k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [wt]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ih (by omega)))
      (hp _ (by omega) (by omega))) (hp _ (by omega) (by omega))

theorem wt_succ (hp : Regular M η) (hk : k<M) :
    p η (M-k) * wt M η (k+1) = -wt M η k * p η (k+1) := by
  rw [wt,mul_div_cancel₀ _ (hp _ (by omega) (by omega))]

def pack (M : ℕ) (η : ℂ) : EndSpace M →ₗ[ℂ] Before M where
  toFun A q := A q.1 q.2.rev * wt M η q.2.rev.val
  map_add' f g := by funext q; simp [add_mul]
  map_smul' b f := by funext q; simp [mul_assoc]

theorem pack_bijective (hp : Regular M η) : Bijective (pack M η) := by
  constructor
  · intro A B he
    ext i j
    have ht := congrFun he (i,j.rev)
    simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Fin.rev_rev] at ht
    exact mul_right_cancel₀ (wt_ne hp (show j.val≤M by omega)) ht
  intro f
  refine ⟨Matrix.of fun i j => f (i,j.rev)/wt M η j.val,?_⟩
  funext q
  obtain ⟨i,j⟩ := q
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Fin.rev_rev,
    div_mul_cancel₀ _ (wt_ne hp (show j.rev.val≤M by omega))]

theorem coeff_of_le (f : Before M) (hk : k≤M) (hl : l≤M) :
    coeff f k l = f (⟨k,by omega⟩,⟨l,by omega⟩) := by
  apply congrArg f
  exact Prod.ext (Fin.ext (min_eq_left hk)) (Fin.ext (min_eq_left hl))

theorem pack_identity {k l : ℕ} (hk : k≤M) (hl : l≤M) (η : ℂ) :
    coeff (pack M η 1) k l = if k=M-l then wt M η k else 0 := by
  rw [coeff_of_le _ hk hl]
  change (1:EndSpace M) ⟨k,by omega⟩ (⟨l,by omega⟩:Fin (M+1)).rev *
      wt M η (⟨l,by omega⟩:Fin (M+1)).rev.val = _
  rw [Matrix.one_apply]
  simp only [Fin.ext_iff,Fin.val_rev,Nat.add_sub_add_right]
  by_cases h : k=M-l <;> simp [h]

theorem projection_identity (hp : Regular M η) :
    projection M η (pack M η 1) = 0 := by
  funext q
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := q
  change p η (M+1-l)*coeff (pack M η 1) k l +
    p η l * coeff (pack M η 1) (k+1) (l-1) = 0
  by_cases h : l = M+1
  · rw [h,Nat.sub_self,p_zero,zero_mul,pack_identity (by omega) (by omega),ite_eq_right (by omega)]
    ring
  rw [pack_identity (by omega) (by omega),pack_identity (by omega) (by omega)]
  by_cases h' : l = 0
  · rw [h',p_zero,zero_mul,ite_eq_right (by omega)]
    ring
  by_cases e : k=M-l
  · rw [ite_eq_left e,ite_eq_left (by omega),show M+1-l=k+1 by omega,
      show l=M-k by omega,wt_succ hp hk]
    ring
  rw [ite_eq_right e,ite_eq_right (by omega)]
  ring

theorem projection_kernel (hp : Regular M η) (G : EndSpace M) :
    projection M η (pack M η G) = 0 ↔ ∃ b : ℂ, G=b • (1:EndSpace M) := by
  constructor
  · intro h
    let b := coeff (pack M η G) 0 M
    refine ⟨b,(pack_bijective hp).1 ?_⟩
    apply sub_eq_zero.mp
    refine projection_zero (η:=η) ?_ hp ?_
    · rw [map_sub,map_smul,map_smul,h,projection_identity hp,smul_zero,sub_zero]
    rw [map_smul]
    have h₁ : coeff (pack M η 1) 0 M = 1 := by rw [pack_identity (by omega) le_rfl];simp [wt]
    change b - b*coeff (pack M η 1) 0 M = 0
    rw [h₁,mul_one,sub_self]
  rintro ⟨b,rfl⟩
  rw [map_smul,map_smul,projection_identity hp,smul_zero]

end XXZ.Step61.Site.Fusion.Spin
end




/-! The second copy of the local gate is the transpose in
the auxiliary index of the inverse of the first one, in the
basis fixed by the kernel. -/
noncomputable section
open Complex Matrix
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k l : ℕ} {η v : ℂ}

theorem wt_up (hp : Regular M η) (hk : k≤M) (hl : l≤M) :
    wt M η (M-l) * (if k-1=l then p η k else 0) =
      -wt M η (M-k) * (if M-l-1=M-k then p η (M-l) else 0) := by
  by_cases h : k=l+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show M-l=M-k+1 by omega]
    have hh := wt_succ hp (show M-k<M by omega)
    rw [show M-(M-k)=k by omega] at hh
    linear_combination hh
  by_cases h₁ : k=0
  · by_cases h₂ : M=l
    · simp [h₁,h₂,p_zero]
    rw [ite_eq_right (by omega : M-l-1≠M-k),h₁]
    simp [p_zero]
  by_cases h₂ : M=l
  · rw [ite_eq_right (by omega : k-1≠l),h₂]
    simp [p_zero]
  rw [ite_eq_right (by omega : k-1≠l),ite_eq_right (by omega : M-l-1≠M-k)]
  ring

theorem wt_down (hp : Regular M η) (hk : k≤M) (hl : l≤M) :
    wt M η (M-l) * (if min (k+1) M=l then p η (M-k) else 0) =
      -wt M η (M-k) * (if min (M-l+1) M=M-k then p η (M-(M-l)) else 0) := by
  by_cases h : l=k+1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),show M-(M-l)=l by omega,
      show M-k=M-l+1 by omega]
    have hh := wt_succ hp (show M-l<M by omega)
    rw [show M-(M-l)=l by omega] at hh
    linear_combination hh
  have h₁ : (if min (k+1) M=l then p η (M-k) else 0) = 0 := by
    split
    · rw [show M-k=0 by omega,p_zero]
    rfl
  have h₂ : (if min (M-l+1) M=M-k then p η (M-(M-l)) else 0) = 0 := by
    split
    · rw [show M-(M-l)=0 by omega,p_zero]
    rfl
  rw [h₁,h₂,mul_zero,mul_zero]

theorem L_dual (hp : Regular M η) (v : ℂ) (i j : Fin (M+1)) (a b : Bool) :
    wt M η j.rev.val * L M η v (i,a) (j,b) =
      -wt M η i.rev.val * L M η (-v-M*η) (j.rev,a) (i.rev,b) := by
  obtain ⟨k,hk⟩ := i
  obtain ⟨l,hl⟩ := j
  have he (r : ℕ) (hr : r≤M) : S η (-v-M*η) (M-r) = -S η v r := by
    rw [S,S,Nat.cast_sub hr,←sinh_neg]
    congr 1
    ring
  have h₁ : S η (-v-M*η) k = -S η v (M-k) := by
    simpa [show M-(M-k)=k by omega] using he (M-k) (by omega)
  have h₂ := he k (by omega)
  cases a <;> cases b <;>
    simp [L,depth,opposite,Fin.ext_iff]
  · by_cases h : k=l
    · subst l
      simp [h₁,show M-(M-k)=k by omega]
    simp [h,show M-l≠M-k by omega]
  · simpa using wt_up (k:=k) (l:=l) hp (by omega) (by omega)
  · simpa using wt_down (k:=k) (l:=l) hp (by omega) (by omega)
  by_cases h : k=l
  · subst l
    simp [h₂,show M-(M-k)=k by omega]
  simp [h,show M-l≠M-k by omega]




abbrev Pairs (M N : ℕ) := Fin (M+1) × Fin (N+1) → ℂ

def coupled (M N : ℕ) (η v : ℂ) (G : Pairs M N) (a b : Bool) : Pairs M N := fun q =>
  ∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (q.1,a) (k,c) *
    ∑ l : Fin (N+1), L N η v (q.2,c) (l,b) * G (k,l)

theorem collapse (N : ℕ) (η v : ℂ) (F : Aux Unit) (k : Fin (N+1)) (a : Bool) :
    gate N η v () F k.val (fun _ => a) =
      ∑ b : Bool, ∑ l : Fin (N+1), L N η v (k,a) (l,b) * F l.val (fun _ => b) := by
  have he (b : Bool) : Function.update (fun _ : Unit => a) () b = fun _ => b := by
    funext x;cases x;rfl
  have h := L_gate N η v () (fun _ => a) F (k,a)
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,he] at h
  rw [←h,Finset.sum_comm]

theorem coupled_eq {N : ℕ} {G : Pairs M N} {b : Bool} {F : Double Unit}
    (hF : ∀ i : Fin (M+1), ∀ j : Fin (N+1), ∀ c : Bool,
      F i.val j.val (fun _ => c) = if c=b then G (i,j) else 0)
    (η v : ℂ) (k : Fin (M+1)) (l : Fin (N+1)) (a : Bool) :
    firstGate M η (v+η) () (secondGate N η v () F) k.val l.val (fun _ => a) =
      coupled M N η v G a b (k,l) := by
  have h (i : Fin (M+1)) (c : Bool) :
      secondGate N η v () F i.val l.val (fun _ => c) =
        ∑ j : Fin (N+1), L N η v (l,c) (j,b) * G (i,j) := by
    rw [secondGate,collapse,Finset.sum_comm]
    simp [hF]
  rw [firstGate,collapse]
  simp only [h,coupled]

def doubleIn (G : Before M) (b : Bool) : Double Unit :=
  fun i j x => if x () = b then coeff G i j else 0

theorem doubleIn_eq (G : Before M) (b : Bool) (i j : Fin (M+1)) (c : Bool) :
    doubleIn G b i.val j.val (fun _ => c) = if c=b then G (i,j) else 0 := by
  have he (l : Fin (M+1)) : (⟨min l.val M,by omega⟩:Fin (M+1))=l := Fin.ext
    (min_eq_left (by omega))
  simp only [doubleIn,coeff,he]

theorem projection_coupled (M : ℕ) (η v : ℂ) (G : Before (M+1))
    (a b : Bool) (hs : S η v (M+1) ≠ 0) :
    projection (M+1) η (coupled (M+1) (M+1) η v G a b) =
      coupled M (M+2) η v (projection (M+1) η G) a b := by
  let F := doubleIn G b
  let P := project (M+1) η F
  let U := firstGate (M+1) η (v+η) () (secondGate (M+1) η v () F)
  let Y := coupled (M+1) (M+1) η v G a b
  have hF (i : Fin (M+1)) (j : Fin (M+2+1)) (c : Bool) :
      P i.val j.val (fun _ => c) = if c=b then projection (M+1) η G (i,j) else 0 := by
    simp only [P,project_apply,F,doubleIn,projection,LinearMap.coe_mk,AddHom.coe_mk]
    split <;> ring
  have hY (k l : ℕ) (hk : k≤M+1) (hl : l≤M+1) :
      U k l (fun _ => a) = coeff Y k l := by
    rw [coeff_of_le _ hk hl]
    exact coupled_eq (doubleIn_eq G b) η v ⟨k,by omega⟩ ⟨l,by omega⟩ a
  funext q
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := q
  rw [←coupled_eq hF η v _ _ a]
  have e := project_gate η v () F (show k≤M by omega) (show l≤M+2 by omega) hs (fun _ => a)
  change _ = firstGate M η (v+η) () (secondGate (M+2) η v () P) k l (fun _ => a)
  rw [←e,project_apply]
  change p η (M+2-l)*coeff Y k l + p η l*coeff Y (k+1) (l-1) =
    p η (M+2-l)*U k l (fun _ => a) + p η l*U (k+1) (l-1) (fun _ => a)
  rw [hY (k+1) _ (by omega) (by omega)]
  by_cases h : l=M+2
  · rw [h,Nat.sub_self,p_zero,zero_mul,zero_mul]
  rw [hY k _ (by omega) (by omega)]

def spinLift (G : EndSpace M) : Matrix (State M) (State M) ℂ :=
  Matrix.of fun q r => if q.2=r.2 then G q.1 r.1 else 0

def localAction (η v : ℂ) (G : EndSpace M) (a b : Bool) : EndSpace M :=
  Matrix.of fun k l =>
    (L M η (v+η) * spinLift G * (-L M η (-v-M*η))) (k,a) (l,b)

theorem localAction_apply (η v : ℂ) (G : EndSpace M) (a b : Bool) (i j : Fin (M+1)) :
    localAction η v G a b i j =
      ∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (i,a) (k,c) *
        ∑ l : Fin (M+1), G k l * -L M η (-v-M*η) (l,c) (j,b) := by
  rw [localAction,Matrix.of_apply,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_comm]
  simp [Matrix.mul_apply,spinLift,Fintype.sum_prod_type]

theorem dual_action (hp : Regular M η) (v : ℂ) (G : EndSpace M) (a b : Bool) :
    coupled M M η v (pack M η G) a b = pack M η (localAction η v G a b) := by
  funext q
  obtain ⟨i,j⟩ := q
  change (∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (i,a) (k,c) *
    ∑ l : Fin (M+1), L M η v (j,c) (l,b) * (G k l.rev * wt M η l.rev.val)) =
      localAction η v G a b i j.rev * wt M η j.rev.val
  rw [localAction_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc,Finset.sum_mul]
  apply congrArg (L M η (v+η) (i,a) (k,c) * ·)
  refine Fintype.sum_equiv (Fin.revPerm (n:=M+1)) _ _ fun l => ?_
  change _ = G k l.rev * -L M η (-v-M*η) (l.rev,c) (j.rev,b) * wt M η j.rev.val
  linear_combination G k l.rev * L_dual hp v j l c b

def scalar (M : ℕ) (η v : ℂ) := S η v (M+1)*sinh v

theorem scalar_eq (M : ℕ) (η v : ℂ) :
    -L M η (-v-M*η) * L M η (v+η) =
      scalar M η v • (1 : Matrix (State M) (State M) ℂ) := by
  rw [Matrix.neg_mul,show -v-M*η=reflected M η (v+η) by unfold reflected;ring,
    L_inverse,neg_smul,neg_neg,add_sub_cancel_right,scalar,
    show S η (v+η) M=S η v (M+1) by unfold S;congr 1;push_cast;ring]

theorem localAction_conjugation (hv : v.re≠0) (hi : η.re=0)
    (G : EndSpace M) (a b : Bool) (i j : Fin (M+1)) :
    localAction η v G a b i j = scalar M η v *
      (L M η (v+η) * spinLift G * (L M η (v+η))⁻¹) (i,a) (j,b) := by
  have hu : IsUnit (L M η (v+η)) := L_unit
    (sinh_off (by simp [hi,hv])) (sinh_off (by simpa using hv))
  have hh := congrArg (· * (L M η (v+η))⁻¹) (scalar_eq M η v)
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
    Matrix.mul_one,smul_mul_assoc,Matrix.one_mul] at hh
  rw [localAction,Matrix.of_apply,hh,mul_smul_comm,Matrix.smul_apply,smul_eq_mul]

end XXZ.Step61.Site.Fusion.Spin
end


/-! The local action for the two adjacent orders is the
quotient by the scalar matrices, before changing the auxiliary
basis to the one used for the Hermitian form. -/
noncomputable section
open Complex Matrix
namespace XXZ.Step61.Site.Fusion.Spin
variable {M : ℕ} {η v : ℂ}

def quotientMap (M : ℕ) (η : ℂ) : EndSpace M →ₗ[ℂ] After M :=
  (projection M η).comp (pack M η)

theorem quotientMap_surjective (hp : Regular M η) : Function.Surjective (quotientMap M η) :=
  (projection_rank hp).1.comp (pack_bijective hp).2

theorem quotientMap_kernel (hp : Regular M η) (G : EndSpace M) :
    quotientMap M η G = 0 ↔ ∃ b : ℂ, G=b • (1:EndSpace M) :=
  projection_kernel hp G

theorem quotientMap_intertwines (hp : Regular (M+1) η) (hi : η.re=0) (hv : v.re≠0)
    (a b : Bool) (G : EndSpace (M+1)) :
    quotientMap (M+1) η (localAction η v G a b) =
      coupled M (M+2) η v (quotientMap (M+1) η G) a b := by
  rw [quotientMap,LinearMap.comp_apply,LinearMap.comp_apply,←dual_action hp,
    projection_coupled M η v _ a b (sinh_off (by simp [hi,hv]))]

end XXZ.Step61.Site.Fusion.Spin
end


