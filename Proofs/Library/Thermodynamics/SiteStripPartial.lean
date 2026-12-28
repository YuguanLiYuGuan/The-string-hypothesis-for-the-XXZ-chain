import XXZ.PhaseFourSiteStripExchange

/-! The restricted matrix (6). The hypotheses for injectivity are
exactly the two nonvanishing factors of the block determinant of (5).
They apply on the imaginary axis as well. -/
noncomputable section
open Complex Matrix Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe
variable {M N : ℕ} {η r : ℂ}

def clip (N k : ℕ) : Fin (N+1) := ⟨min k N,by omega⟩

@[simp] theorem clip_val (k : Fin (N+1)) : clip N k.val = k := Fin.ext (min_eq_left (by omega))

def representative (k : Fin (N+1)) : Fin N → Bool := (down_surjective N k).choose

@[simp] theorem down_rep (k : Fin (N+1)) : down (representative k) = k :=
  (down_surjective N k).choose_spec

def expandPair (G : Pairs M N) : Aux (Fin N) := fun k x => G (clip M k,down x)

def exchange (M N : ℕ) (η r : ℂ) : Module.End ℂ (Pairs M N) where
  toFun G q := swapPass M η r (expandPair G) q.1.val (representative q.2)
  map_add' G H := by
    have he : expandPair (G+H) = expandPair G + expandPair H := rfl
    funext q
    simp only [he,swapPass,pass_add,Pi.add_apply]
  map_smul' c G := by
    have he : expandPair (c • G) = c • expandPair G := rfl
    funext q
    simp only [he,swapPass,pass_smul,Pi.smul_apply,RingHom.id_apply]

theorem exchange_apply (hs : sinh η ≠ 0) (r : ℂ) (G : Pairs M N) (k : Fin (M+1))
    (x : Fin N → Bool) :
    swapPass M η r (expandPair G) k.val x = exchange M N η r G (k,down x) := by
  have h : Symmetric M (expandPair G) := by
    intro l hl y z e
    rw [expandPair,expandPair,show down y = down z from Fin.ext e]
  exact (h.swapPass hs r) k.val (by omega) x (representative (down x))
    (congrArg Fin.val (down_rep (down x))).symm

theorem pass_injective {I : Type} [DecidableEq I] (M : ℕ) (η : ℂ) (t : I → ℂ)
    (hu : ∀ i, IsUnit (L M η (t i))) (a : List I) (f g : Aux I)
    (h : ∀ k ≤ M, ∀ x, pass M η t a f k x = pass M η t a g k x) :
    ∀ k ≤ M, ∀ x, f k x = g k x := by
  induction a with
  | nil => exact h
  | cons i a ih =>
    apply ih
    intro k hk x
    let F (f : Aux I) (q : State M) := pass M η t a f q.1.val (update x i q.2)
    have he : L M η (t i) *ᵥ F f = L M η (t i) *ᵥ F g := by
      funext q
      unfold F
      rw [L_gate,L_gate]
      exact h q.1.val (by omega) _
    have hh := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr (hu i) he)
      (⟨k,by omega⟩,x i)
    simpa [F] using hh

theorem exchange_bijective (hs : sinh η ≠ 0)
    (h₁ : ∀ j : Fin N, sinh (r + (M:ℂ)*η - j.val*η) ≠ 0)
    (h₂ : ∀ j : Fin N, sinh (r - (j.val+1:ℂ)*η) ≠ 0) :
    Bijective (exchange M N η r) := by
  have hu (i : Fin N) : IsUnit (L M η (descending η r i)) := by
    apply L_unit
    · rw [S,descending,show r - i.val*η + M*η = r + M*η - i.val*η by ring]
      exact h₁ i
    rw [descending,show r-i.val*η-η=r-(i.val+1:ℂ)*η by ring]
    exact h₂ i
  suffices h : Injective (exchange M N η r) from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  intro G H he
  have hh := pass_injective M η (descending η r) hu (List.ofFn id).reverse
    (expandPair G) (expandPair H) (by
      intro k hk x
      exact (exchange_apply hs r G ⟨k,by omega⟩ x).trans
        ((congrFun he _).trans (exchange_apply hs r H ⟨k,by omega⟩ x).symm))
  funext q
  simpa [expandPair] using hh q.1.val (by omega) (representative q.2)

theorem exchange_off (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re = 0) (hr : r.re ≠ 0) :
    Bijective (exchange M N η r) := by
  refine exchange_bijective hs (fun j => sinh_off ?_) (fun j => sinh_off ?_) <;> simp [hi,hr]

end XXZ.Step61.Site.Fusion.Spin
end

/-! The exchange identity (7) for all orders, in the coordinates
used by the two ordered passes and by the projection (8). -/
noncomputable section
open Complex Function Finset
namespace XXZ.Step61.Site.Fusion.Spin

variable {M N : ℕ} {η v w r c : ℂ}

abbrev Triple (M N : ℕ) := Bool → Pairs M N

def onA (η v : ℂ) (G : Triple M N) : Triple M N := fun a q =>
  ∑ b : Bool, ∑ i : Fin (M+1), L M η v (q.1,a) (i,b) * G b (i,q.2)

def onB (η v : ℂ) (G : Triple M N) : Triple M N := fun a q =>
  ∑ b : Bool, ∑ j : Fin (N+1), L N η v (q.2,a) (j,b) * G b (q.1,j)

def onAB (η r : ℂ) (G : Triple M N) : Triple M N := fun a => exchange M N η r (G a)

def Represents (c : ℂ) (G : Triple M N) (f : Space (Fin N)) :=
  ∀ a (i : Fin (M+1)) x, f a i.val x = c * G a (i,down x)

namespace Represents
variable {G H : Triple M N} {f g : Space (Fin N)}

theorem unique (h : Represents c G f) (h' : Represents c H g) (hc : c ≠ 0)
    (he : Eqv M f g) : G = H := by
  funext a q
  apply mul_left_cancel₀ hc
  have hh := he a q.1.val (by omega) (representative q.2)
  rwa [h a q.1,h' a q.1,down_rep,Prod.mk.eta] at hh

theorem initial (G : Triple M N) : Represents 1 G (fun b => expandPair (G b)) := by
  intro a i x
  simp [expandPair]

theorem first (h : Represents c G f) (η v : ℂ) :
    Represents c (onA η v G) (bridge M η v f) := by
  intro a i x
  let F : Aux Unit := fun k y => f (y ()) k x
  have he : bridge M η v f a i.val x = gate M η v () F i.val (fun _ => a) := by
    cases a
    · rw [gate_up _ _ _ _ (by omega) (by rfl)]
      rfl
    rw [gate_down _ _ _ _ (by omega) (by rfl)]
    rfl
  rw [he,collapse,onA]
  unfold Represents at h
  simp only [F,h,mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem second (h : Represents c G f) (η : ℂ) (hw : w.re ≠ 0) :
    Represents (commonFactor η w N / sinh w * c) (onB η w G)
      (freshPass η (ascending η w) (List.ofFn id) f) := by
  intro a i x
  let F : Aux Unit := fun k y => c * G (y ()) (i,clip N k)
  have hf (b : Bool) (y : Fin N → Bool) : f b i.val y = F (Bethe.numberDown y) (fun _ => b) := by
    rw [h b i]
    change _ = c * G b (i,clip N (down y).val)
    rw [clip_val]
  have he := fresh_full η w f F i.val hf a x
  have hz := sinh_off hw
  apply mul_left_cancel₀ hz
  rw [he,show Bethe.numberDown x = (down x).val by rfl,collapse,onB,←mul_assoc,
    ←mul_assoc,mul_div_cancel₀ _ hz,mul_assoc (commonFactor η w N) c]
  congr 1
  simp only [F,clip_val,mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem both (h : Represents c G f) (hs : sinh η ≠ 0) (r : ℂ) :
    Represents c (onAB η r G)
      (oldPass M η (descending η r) (List.ofFn id).reverse f) := by
  intro a i x
  have hh (k : ℕ) (hk : k ≤ M) (y : Fin N → Bool) :
      f a k y = (c • expandPair (G a)) k y := by
    have he := h a ⟨k,by omega⟩ y
    simpa [expandPair,clip,min_eq_left hk] using he
  rw [oldPass,pass_congr M η (descending η r) (List.ofFn id).reverse _ _ hh i.val (by omega),
    pass_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,onAB,←exchange_apply hs]
  rfl

end Represents

theorem exchange_identity (hs : sinh η ≠ 0) (hi : η.re = 0) (hw : w.re ≠ 0)
    (v : ℂ) (G : Triple M N) :
    onAB η (v-w) (onA η v (onB η w G)) = onB η w (onA η v (onAB η (v-w) G)) := by
  have h := Represents.initial G
  have ha := (((h.second η hw).first η v).both hs (v-w))
  have hb := (((h.both hs (v-w)).first η v).second η hw)
  have hc : commonFactor η w N ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun i _ => sinh_off (by simp [hi,hw])
  exact ha.unique hb (mul_ne_zero (div_ne_zero hc (sinh_off hw)) one_ne_zero)
    (move_all M η v (descending η (v-w)) (ascending η w) (by intro i;unfold descending ascending;ring)
      _ (List.nodup_ofFn.mpr Function.injective_id) _)

end XXZ.Step61.Site.Fusion.Spin
end

/-! Step 69 §2. Before restriction, each factor acts at one
specified auxiliary bit. The transpose on those bits can be taken
without changing the order, since their indices are distinct. -/
noncomputable section
open Complex Matrix Function Finset
open scoped Classical
namespace XXZ.Step61.Site.Fusion.Spin
namespace Exchange

variable {M N : ℕ}
abbrev Full (M N : ℕ) := Fin (M+1) × (Fin N → Bool)
abbrev Local (M : ℕ) := Matrix (State M) (State M) ℂ
abbrev Whole (M N : ℕ) := Matrix (Full M N) (Full M N) ℂ
abbrev PairMatrix (M N : ℕ) := Matrix (Fin (M+1) × Fin (N+1)) (Fin (M+1) × Fin (N+1)) ℂ

def atBit (i : Fin N) (A : Local M) : Whole M N := Matrix.of fun q r =>
  ∑ p : State M, if (p.1,update q.2 i p.2) = r then A (q.1,q.2 i) p else 0

theorem atBit_apply (i : Fin N) (A : Local M) (F : Full M N → ℂ) (q : Full M N) :
    (atBit i A *ᵥ F) q = (A *ᵥ fun p => F (p.1,update q.2 i p.2)) (q.1,q.2 i) := by
  simp only [Matrix.mulVec,dotProduct,atBit,Matrix.of_apply,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem atBit_unit (i : Fin N) {A : Local M} (h : IsUnit A) : IsUnit (atBit i A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro F G he
  funext q
  let u (F : Full M N → ℂ) (p : State M) := F (p.1,update q.2 i p.2)
  have hh : A *ᵥ u F = A *ᵥ u G := by
    funext p
    have hx := congrFun he (p.1,update q.2 i p.2)
    simp only [atBit_apply,update_self,update_idem,Prod.mk.eta] at hx
    exact hx
  simpa [u] using congrFun (Matrix.mulVec_injective_iff_isUnit.mpr h hh) (q.1,q.2 i)

def ordered (A : Fin N → Local M) : List (Fin N) → Whole M N
  | [] => 1
  | i :: a => atBit i (A i) * ordered A a

theorem ordered_unit {A : Fin N → Local M} (h : ∀ i, IsUnit (A i)) (a : List (Fin N)) :
    IsUnit (ordered A a) := by
  induction a with
  | nil => exact isUnit_one
  | cons i a ih => exact (atBit_unit i (h i)).mul ih

theorem ordered_apply (M : ℕ) (η : ℂ) (t : Fin N → ℂ) (a : List (Fin N)) (f : Aux (Fin N))
    (q : Full M N) :
    (ordered (fun i => L M η (t i)) a *ᵥ fun r => f r.1.val r.2) q =
      pass M η t a f q.1.val q.2 := by
  induction a generalizing q with
  | nil => rw [ordered,one_mulVec,pass]
  | cons i a ih =>
    rw [ordered,←mulVec_mulVec,atBit_apply,pass]
    simp only [ih]
    simpa using L_gate M η (t i) i q.2 (pass M η t a f) (q.1,q.2 i)

def Outside (a : List (Fin N)) (x y : Fin N → Bool) := ∀ i, i ∉ a → x i = y i

theorem outside_update (a : List (Fin N)) {i : Fin N} (hi : i ∉ a) (x y : Fin N → Bool)
    (b : Bool) : Outside a (update x i b) y ↔ Outside (i :: a) x y ∧ b = y i := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa only [update_self] using h i hi⟩
    rw [List.mem_cons,not_or] at hj
    simpa [hj.1] using h j hj.2
  rintro ⟨h,rfl⟩ j hj
  by_cases e : j = i
  · simp [e]
  rw [update_of_ne e]
  exact h j (by simp [hj,e])

def blocks (A : Fin N → Local M) (a : List (Fin N)) (x y : Fin N → Bool) : EndSpace M :=
  (a.map fun i => Matrix.of fun k l => A i (k,x i) (l,y i)).prod

theorem blocks_update (A : Fin N → Local M) (a : List (Fin N)) {i : Fin N} (hi : i ∉ a)
    (x y : Fin N → Bool) (b : Bool) : blocks A a (update x i b) y = blocks A a x y := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

theorem ordered_entry (A : Fin N → Local M) (a : List (Fin N)) (ha : a.Nodup)
    (x y : Fin N → Bool) (k l : Fin (M+1)) :
    ordered A a (k,x) (l,y) =
      if Outside a x y then blocks A a x y k l else 0 := by
  induction a generalizing k x with
  | nil =>
    have e : Outside [] x y ↔ x=y := by simp [Outside,funext_iff]
    by_cases h : x=y
    · rw [ite_eq_left (e.mpr h)]
      simp [ordered,h,blocks,Matrix.one_apply]
    simp [ordered,e,h]
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    change (atBit i (A i) *ᵥ fun q => ordered A a q (l,y)) (k,x) = _
    rw [atBit_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    simp only [ih ha,blocks_update A a hi,outside_update a hi]
    by_cases he : Outside (i::a) x y
    · simp [he,blocks,Matrix.mul_apply]
    simp [he]

def transposeA {α β : Type} (A : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun q r => A (r.1,q.2) (q.1,r.2)

theorem ordered_transpose (A : Fin N → Local M) (a : List (Fin N)) (ha : a.Nodup) :
    transposeA (ordered A a) = (ordered (fun i => transposeSpin (A i)) a)ᵀ := by
  ext ⟨k,x⟩ ⟨l,y⟩
  have he : Outside a x y ↔ Outside a y x :=
    ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  simp only [transposeA,Matrix.of_apply,Matrix.transpose_apply,ordered_entry _ _ ha,he]
  rfl

theorem ordered_transpose_unit {A : Fin N → Local M}
    (h : ∀ i, IsUnit (transposeSpin (A i))) (a : List (Fin N)) (ha : a.Nodup) :
    IsUnit (transposeA (ordered A a)) := by
  rw [ordered_transpose _ _ ha,Matrix.isUnit_transpose]
  exact ordered_unit h _

end Exchange
end XXZ.Step61.Site.Fusion.Spin
end

