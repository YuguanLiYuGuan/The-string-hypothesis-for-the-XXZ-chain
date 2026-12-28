import XXZ.PhaseFourSiteStripProjection

/-! Step 69 §2 (6). The neighboring two auxiliary spins enter the
product in the order L_M(v−η)L_M(v). Their symmetric subspace is
the kernel of the fundamental matrix at −η. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin
variable {I : Type} [DecidableEq I] {M : ℕ} {η v : ℂ} {i j : I} {f : Aux I}

def slices (j : I) (f : Aux I) : Space I := fun b k x => f k (update x j b)

def SymmetricPair (M : ℕ) (i j : I) (f : Aux I) :=
  ∀ l ≤ M, ∀ x, f l x = f l (x ∘ Equiv.swap i j)

theorem slices_old (hj : i ≠ j) (M : ℕ) (η v : ℂ) (f : Aux I) :
    slices j (gate M η v i f) = old M η v i (slices j f) := by
  funext b k x
  have hu (a b : Bool) : update (update x j a) i b = update (update x i b) j a :=
    update_comm hj.symm _ _ _
  simp only [slices,old,gate,update_of_ne hj,hu]

theorem slices_bridge (M : ℕ) (η v : ℂ) (j : I) (f : Aux I) :
    Eqv M (slices j (gate M η v j f)) (bridge M η v (slices j f)) := by
  intro b k hk x
  cases b
  · rw [slices,gate_up _ _ _ _ hk (update_self j false x)]
    simp [slices,bridge]
  rw [slices,gate_down _ _ _ _ hk (update_self j true x)]
  simp [slices,bridge]

theorem kernel_pair (hj : i ≠ j) (hs : sinh η ≠ 0) :
    Eqv M (fresh η (-η) i (slices j f)) 0 ↔ SymmetricPair M i j f := by
  have he (b : Bool) (l : ℕ) (x : I → Bool) :
      fresh η (-η) i (slices j f) b l x = 0 ↔
        f l (update x j b) = f l ((update x j b) ∘ Equiv.swap i j) := by
    have h : update x j b ∘ Equiv.swap i j = update (update x i b) j (x i) := by
      funext k
      by_cases h : k=i
      · simp [h,hj]
      by_cases h' : k=j
      · simp [h',hj]
      simp [Equiv.swap_apply_def,h,h']
    rw [h,fresh]
    by_cases e : x i = b
    · subst b
      simp [slices]
    rw [ite_eq_right e,sinh_neg,neg_mul,neg_add_eq_zero]
    exact mul_right_inj' hs
  constructor
  · intro h k hk x
    simpa using (he (x j) k x).mp (h (x j) k hk x)
  exact fun h b k hk x => (he b k x).mpr (h k hk _)

theorem SymmetricPair.advance (h : SymmetricPair M i j f) (hj : i ≠ j)
    (hs : sinh η ≠ 0) (v : ℂ) :
    SymmetricPair M i j (gate M η (v-η) j (gate M η v i f)) := by
  have hz := (kernel_pair hj hs).mpr h
  have ht := ((slices_bridge M η (v-η) j (gate M η v i f)).fresh η (-η) i)
  rw [slices_old hj] at ht
  refine (kernel_pair hj hs).mp (ht.trans ?_)
  have he := (hz.bridge η (v-η)).old η v i
  intro b l hl x
  rw [sub_eq_add_neg,←move η v (-η) i _ hl]
  rw [sub_eq_add_neg] at he
  rw [he b l hl]
  simp [old,bridge,gate]



theorem SymmetricPair.step (h : SymmetricPair M i j f) {u : I} (hi : u ≠ i) (hj : u ≠ j)
    (η v : ℂ) : SymmetricPair M i j (gate M η v u f) := by
  intro k hk x
  have hp : Equiv.swap i j u = u := Equiv.swap_apply_of_ne_of_ne hi hj
  have hu (b : Bool) :
      update (x ∘ Equiv.swap i j) u b = update x u b ∘ Equiv.swap i j := by
    funext a
    by_cases e : a = u
    · simp [e,hp]
    have hn : Equiv.swap i j a ≠ u :=
      fun z => e ((Equiv.swap i j).injective (z.trans hp.symm))
    simp [e,hn]
  have he : (x ∘ Equiv.swap i j) u = x u := by simp only [Function.comp_apply,hp]
  rw [gate,gate,he,hu,hu,h k hk x]
  split_ifs
  · rw [h (k+1) (by omega)]
  · rfl
  · rw [h (k-1) (by omega)]
  · rfl

theorem SymmetricPair.preserve (h : SymmetricPair M i j f)
    (η : ℂ) (t : I → ℂ) (a : List I) (hi : i ∉ a) (hj : j ∉ a) :
    SymmetricPair M i j (pass M η t a f) := by
  induction a with
  | nil => exact h
  | cons u a ih =>
    rw [List.mem_cons,not_or] at hi hj
    exact (ih hi.2 hj.2).step (Ne.symm hi.1) (Ne.symm hj.1) η (t u)

open Bethe
variable {N : ℕ}

def descending (η r : ℂ) (i : Fin N) := r - i.val*η
def ascending (η w : ℂ) (i : Fin N) := w + i.val*η

def swapPass (M : ℕ) (η r : ℂ) (f : Aux (Fin N)) : Aux (Fin N) :=
  pass M η (descending η r) (List.ofFn id).reverse f

private theorem split_at (i : Fin N) :
    (List.ofFn (id : Fin N → Fin N)).drop i.val =
      i :: (List.ofFn id).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons
    (show i.val < (List.ofFn (id : Fin N → Fin N)).length by simp)]
  simp

theorem SymmetricPair.swapPass {f : Aux (Fin N)} {i j : Fin N} (h : SymmetricPair M i j f)
    (hij : i.val+1 = j.val) (hs : sinh η ≠ 0) (r : ℂ) :
    SymmetricPair M i j (Spin.swapPass M η r f) := by
  let a := (List.ofFn (id : Fin N → Fin N)).take i.val
  let b := (List.ofFn (id : Fin N → Fin N)).drop (j.val+1)
  have he : List.ofFn id = a ++ i::j::b := by
    have h₀ := List.take_append_drop i.val (List.ofFn (id : Fin N → Fin N))
    rw [split_at i,hij,split_at j] at h₀
    exact h₀.symm
  have hd : (a++i::j::b).Nodup := he ▸ List.nodup_ofFn.mpr Function.injective_id
  obtain ⟨-,ht,dis⟩ := List.nodup_append.mp hd
  obtain ⟨hn,hb⟩ := List.nodup_cons.mp ht
  have ia : i ∉ a := fun h => dis i h i (by simp) rfl
  have ja : j ∉ a := fun h => dis j h j (by simp) rfl
  have ib : i ∉ b := fun h => hn (List.mem_cons_of_mem _ h)
  have jb : j ∉ b := (List.nodup_cons.mp hb).1
  have hh := h.preserve η (descending η r) a.reverse (by simpa using ia) (by simpa using ja)
  have ht := hh.advance (by omega) hs (descending η r i)
  have he' : descending η r j = descending η r i - η := by
    rw [descending,descending,←hij,Nat.cast_add,Nat.cast_one]; ring
  have h₁ := ht.preserve η (descending η r) b.reverse (by simpa using ib) (by simpa using jb)
  rw [Spin.swapPass,he,List.reverse_append,List.reverse_cons,List.reverse_cons,
    pass_append,pass_append,pass_append]
  change SymmetricPair M i j (pass M η (descending η r) b.reverse
    (gate M η (descending η r j) j (gate M η (descending η r i) i
      (pass M η (descending η r) a.reverse f))))
  rw [he']
  exact h₁

/-- The basis is indexed by the number of down spins. -/
def Symmetric (M : ℕ) (f : Aux (Fin N)) :=
  ∀ k ≤ M, ∀ x y, numberDown x = numberDown y → f k x = f k y

theorem Symmetric.pair {f : Aux (Fin N)} (h : Symmetric M f) (i j : Fin N) :
    SymmetricPair M i j f := fun k hk x => h k hk x _ (numberDown_swap i j x).symm

theorem perm_down {x y : Fin N → Bool} (h : numberDown x = numberDown y) :
    ∃ p : Equiv.Perm (Fin N), y = x ∘ p := by
  have ht : Fintype.card {i // y i = true} = Fintype.card {i // x i = true} := by
    simpa [Fintype.card_subtype,numberDown,Finset.sum_boole] using h.symm
  have hf := Fintype.card_compl_eq_card_compl (fun i => y i=true) (fun i => x i=true) ht
  have he (b : Bool) : Fintype.card {i // y i = b} = Fintype.card {i // x i = b} := by
    cases b
    · simpa using hf
    exact ht
  let e (b : Bool) : {i // y i=b} ≃ {i // x i=b} := Fintype.equivOfCardEq (he b)
  exact ⟨Equiv.ofFiberEquiv e,funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem Symmetric.swapPass {f : Aux (Fin N)} (h : Symmetric M f) (hs : sinh η ≠ 0) (r : ℂ) :
    Symmetric M (Spin.swapPass M η r f) := by
  intro k hk x y he
  obtain ⟨p,rfl⟩ := perm_down he
  clear he
  cases N with
  | zero => rw [show x ∘ p = x from funext fun i => Fin.elim0 i]
  | succ n =>
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hp using Submonoid.closure_induction generalizing x with
    | one => rfl
    | mul a b _ _ ha hb => exact (ha x).trans (hb (x ∘ a))
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ((h.pair i.castSucc i.succ).swapPass rfl hs r) k hk x

end XXZ.Step61.Site.Fusion.Spin
end

/-! Step 69 §2 (7). Multiplying the fundamental factors of the
second auxiliary spin in the order w,w+η,... gives one L matrix,
with the same scalar on both sides of the Yang–Baxter equation. -/
noncomputable section
open Complex Function Finset
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe
variable {N : ℕ}

theorem down_card (x : Fin N → Bool) : numberDown x ≤ N := by
  simpa [numberDown,Fintype.card_subtype,sum_boole] using
    Fintype.card_subtype_le (fun i => x i = true)

def down (x : Fin N → Bool) : Fin (N+1) := ⟨numberDown x,(down_card x).trans_lt (by omega)⟩

theorem down_snoc (x : Fin N → Bool) (b : Bool) :
    numberDown (Fin.snoc x b : Fin (N+1) → Bool) = numberDown x + b.toNat := by
  rw [numberDown,Fin.sum_univ_castSucc]
  cases b <;> simp [numberDown]

theorem down_surjective (N : ℕ) : Surjective (@down N) := by
  intro l
  obtain ⟨s,_,h⟩ := Finset.exists_subset_card_eq
    (show l.val ≤ (univ : Finset (Fin N)).card by rw [card_univ,Fintype.card_fin]; omega)
  refine ⟨fun i => decide (i ∈ s),Fin.ext ?_⟩
  simp [down,numberDown,h]

theorem fresh_append (η : ℂ) (t : Fin N → ℂ) (a b : List (Fin N)) (f : Space (Fin N)) :
    freshPass η t (a++b) f = freshPass η t a (freshPass η t b f) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [List.cons_append,freshPass,freshPass,ih]

theorem fresh_snoc (η w : ℂ) (a : List (Fin N)) (f : Space (Fin (N+1))) (b : Bool)
    (l : ℕ) (x : Fin N → Bool) (y : Bool) :
    freshPass η (ascending η w) (a.map Fin.castSucc) f b l (Fin.snoc x y) =
      freshPass η (ascending η w) a (fun c l x => f c l (Fin.snoc x y)) b l x := by
  induction a generalizing b x with
  | nil => rfl
  | cons i a ih =>
    rw [List.map_cons,freshPass,freshPass,fresh,fresh,Fin.snoc_castSucc,←Fin.snoc_update,
      ih,ih]
    rfl

def commonFactor (η w : ℂ) (N : ℕ) := ∏ j ∈ range N, S η w j

theorem fresh_full (η w : ℂ) (f : Space (Fin N)) (F : Aux Unit) (l : ℕ)
    (hf : ∀ b : Bool, ∀ x, f b l x = F (numberDown x) (fun _ => b))
    (b : Bool) (x : Fin N → Bool) :
    sinh w * freshPass η (ascending η w) (List.ofFn id) f b l x =
      commonFactor η w N * gate N η w () F (numberDown x) (fun _ => b) := by
  induction N generalizing F with
  | zero =>
    cases b <;> simp [freshPass,commonFactor,gate,hf,numberDown]
  | succ n ih =>
    obtain ⟨x,y,rfl⟩ : ∃ z : Fin n → Bool, ∃ y, (Fin.snoc z y : Fin (n+1) → Bool) = x :=
      ⟨Fin.init x,x (Fin.last n),Fin.snoc_init_self x⟩
    let G : Aux Unit := fresh η (w+n*η) () (inc F) y
    let g : Space (Fin n) := fun c k z =>
      fresh η (ascending η w (Fin.last n)) (Fin.last n) f c k (Fin.snoc z y)
    have hg (c : Bool) (z : Fin n → Bool) : g c l z = G (numberDown z) (fun _ => c) := by
      have hu : update (fun _ : Unit => c) () y = fun _ => y := by funext i;cases i;rfl
      simp only [g,G,ascending,Fin.val_last,fresh,Fin.snoc_last,Fin.update_snoc_last,hf,
        down_snoc,inc,hu,eq_comm (a:=y) (b:=c)]
    have he : List.ofFn (id : Fin (n+1) → Fin (n+1)) =
        (List.ofFn id).map Fin.castSucc ++ [Fin.last n] := by
      rw [List.ofFn_succ',List.concat_eq_append,List.map_ofFn]
      rfl
    rw [he,fresh_append,fresh_snoc,freshPass,freshPass,ih _ G hg,down_snoc]
    have hh := symmetric η w () F y (down_card x) (fun _ => b)
    change gate n η w () G (numberDown x) (fun _ => b) =
      S η w n * gate (n+1) η w () F (numberDown x+y.toNat) (fun _ => b) at hh
    rw [hh,commonFactor,commonFactor,prod_range_succ,mul_assoc]

end XXZ.Step61.Site.Fusion.Spin
end

