import XXZ.PhaseFourSiteStripPartial

/-! The restriction to the symmetric space commutes with the
transpose on the first auxiliary index. -/
noncomputable section
open Complex Matrix Function Finset
namespace XXZ.Step61.Site.Fusion.Spin.Exchange
variable {M N : ℕ} {η r : ℂ} {A : Whole M N} {B : PairMatrix M N}

def embed (G : Pairs M N) (q : Full M N) := G (q.1,down q.2)

theorem embed_injective (M N : ℕ) : Injective (@embed M N) := by
  intro G H e
  funext q
  simpa [embed] using congrFun e (q.1,representative q.2)

def Restricts (A : Whole M N) (B : PairMatrix M N) :=
  ∀ G : Pairs M N, A *ᵥ embed G = embed (B *ᵥ G)

theorem Restricts.unit (h : Restricts A B) (hu : IsUnit A) : IsUnit B := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro G H e
  apply embed_injective
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  rw [h G,h H,e]

theorem Restricts.transpose (h : Restricts A B) : Restricts (transposeA A) (transposeA B) := by
  intro G
  funext q
  simp only [embed,Matrix.mulVec,dotProduct,transposeA,Matrix.of_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  let F : Pairs M N := fun p => if q.1=p.1 then G (i,p.2) else 0
  have e := congrFun (h F) (i,q.2)
  simpa [F,embed,Matrix.mulVec,dotProduct,Fintype.sum_prod_type] using e

def matrix (M N : ℕ) (η r : ℂ) : PairMatrix M N :=
  LinearMap.toMatrix' (exchange M N η r)

theorem restricts (M N : ℕ) (hs : sinh η ≠ 0) (r : ℂ) :
    Restricts (ordered (fun i => L M η (descending η r i)) (List.ofFn id).reverse)
      (matrix M N η r) := by
  intro G
  rw [matrix,LinearMap.toMatrix'_mulVec]
  have he : embed G = fun q : Full M N => expandPair G q.1.val q.2 := by
    funext q
    simp [embed,expandPair]
  rw [he]
  funext q
  rw [ordered_apply]
  exact exchange_apply hs r G q.1 q.2

theorem matrix_unit (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re = 0) (hr : r.re ≠ 0) :
    IsUnit (matrix M N η r) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro G H e
  rw [matrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at e
  exact (exchange_off M N hs hi hr).1 e

theorem transpose_unit (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re = 0) (hr : r.re ≠ 0) :
    IsUnit (transposeA (matrix M N η r)) := by
  apply (restricts M N hs r).transpose.unit
  apply ordered_transpose_unit
  · intro i
    exact Spin.transpose_unit M η _ hi (by simp [descending,hi,hr])
  exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)

end XXZ.Step61.Site.Fusion.Spin.Exchange
end

/-! Step 69 §2, the equal-spin matrix at zero argument.  The entry
sending a down physical spin to an up spin generates all auxiliary
basis vectors from the highest weight vector. -/
noncomputable section
open Complex Function Finset
namespace XXZ.Step61.Site.Fusion.Spin.Exchange
variable {M i j : ℕ} {η v : ℂ}

def swap (M : ℕ) : Module.End ℂ (Pairs M M) where
  toFun G q := G (q.2,q.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basis (M i j : ℕ) : Pairs M M := fun q =>
  if q.1.val = i ∧ q.2.val = j then 1 else 0

def input (G : Pairs M M) : Triple M M := fun b => if b then G else 0

def raising (η v : ℂ) (G : Pairs M M) := onA η v (onB η v (input G)) false

theorem raising_apply (η v : ℂ) (u z : Fin (M+1)) (q : Fin (M+1) × Fin (M+1)) :
    raising η v (basis M u.val z.val) q =
      L M η v (q.1,false) (u,false) * L M η v (q.2,false) (z,true) +
      L M η v (q.1,false) (u,true) * L M η v (q.2,true) (z,true) := by
  have hg (b : Bool) (l : Fin (M+1)) :
      onB η v (input (basis M u.val z.val)) b (l,q.2) =
        if l=u then L M η v (q.2,b) (z,true) else 0 := by
    simp only [onB,Fintype.sum_bool,input,ite_true,Bool.false_eq_true,ite_false,Pi.zero_apply,
      mul_zero,sum_const_zero,add_zero]
    by_cases e : l=u <;> simp [basis,←Fin.ext_iff,e]
  rw [raising,onA,Fintype.sum_bool]
  simp only [hg]
  simp [add_comm]

theorem rising (η v : ℂ) (k u : Fin (M+1)) :
    L M η v (k,false) (u,true) =
      if k.val = u.val+1 then p η (u.val+1) else 0 := by
  by_cases e : k.val = 0
  · simp [L,depth,opposite,e,p_zero]
  by_cases h' : k.val = u.val+1
  · simp [L,depth,opposite,h',Fin.ext_iff]
  have hn : k.val-1 ≠ u.val := by omega
  simp [L,depth,opposite,h',Fin.ext_iff,hn]

theorem raising_basis (η v : ℂ) (hi : i ≤ M) (hj : j ≤ M) :
    raising η v (basis M i j) =
      (p η (j+1) * S η v (M-i)) • basis M i (j+1) +
      (p η (i+1) * S η v j) • basis M (i+1) j := by
  funext q
  have h₁ : L M η v (q.1,false) (⟨i,by omega⟩,false) =
      if q.1.val=i then S η v (M-i) else 0 := by
    by_cases e : q.1.val=i <;> simp [L,depth,opposite,Fin.ext_iff,e]
  have h₂ : L M η v (q.2,true) (⟨j,by omega⟩,true) =
      if q.2.val=j then S η v j else 0 := by
    by_cases e : q.2.val=j
    · simp [L,depth,opposite,Fin.ext_iff,e,show M-(M-j)=j by omega]
    simp [L,depth,opposite,Fin.ext_iff,e]
  rw [raising_apply η v ⟨i,by omega⟩ ⟨j,by omega⟩,h₁,h₂,rising,rising]
  simp only [basis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : q.1.val=i <;> by_cases e' : q.1.val=i+1 <;>
    by_cases f : q.2.val=j <;> by_cases f' : q.2.val=j+1 <;>
    simp [e,e',f,f',mul_comm]

variable {D : Module.End ℂ (Pairs M M)}

structure Raises (η : ℂ) (D : Module.End ℂ (Pairs M M)) : Prop where
  vacuum : D (basis M 0 0) = 0
  next : ∀ G, D G = 0 → ∀ v : ℂ, v.re ≠ 0 → D (raising η v G) = 0

theorem Raises.equation (h : Raises η D) (hi : i ≤ M) (hj : j ≤ M)
    (he : D (basis M i j) = 0) (hv : v.re ≠ 0) :
    (p η (j+1) * S η v (M-i)) • D (basis M i (j+1)) +
      (p η (i+1) * S η v j) • D (basis M (i+1) j) = 0 := by
  rw [←map_smul,←map_smul,←map_add,←raising_basis η v hi hj]
  exact h.next _ he v hv

theorem Raises.axis (h : Raises η D) (hp : Regular M η) (ht : η.re = 0)
    (hi : i ≤ M) : D (basis M i 0) = 0 := by
  induction i with
  | zero => exact h.vacuum
  | succ i ih =>
    have hv := ih (by omega)
    have ha := h.equation (by omega) (by omega) hv (v:=1) (by simp)
    have hb := h.equation (by omega) (by omega) hv (v:=1+η) (by simp [ht])
    have hd : S η 1 (M-i)*S η (1+η) 0 - S η (1+η) (M-i)*S η 1 0 =
        p η (M-i) * sinh η := by
      have hr := difference (1+((M-i:ℕ):ℂ)*η) 1 η
      rw [add_sub_cancel_left,show 1+((M-i:ℕ):ℂ)*η+η=1+η+((M-i:ℕ):ℂ)*η by ring] at hr
      simpa [p,S] using hr
    have hn : p η (i+1) * (p η (M-i)*sinh η) ≠ 0 :=
      mul_ne_zero (hp _ (by omega) (by omega)) (mul_ne_zero (hp _ (by omega) (by omega))
        (by simpa [p] using hp 1 (by omega) (by omega)))
    funext q
    have ha' := congrFun ha q
    have hb' := congrFun hb q
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ha' hb' ⊢
    apply mul_left_cancel₀ hn
    rw [←hd]
    linear_combination S η 1 (M-i) * hb' - S η (1+η) (M-i) * ha'

theorem Raises.all (h : Raises η D) (hp : Regular M η) (ht : η.re = 0)
    (hj : j ≤ M) (i : ℕ) : D (basis M i j) = 0 := by
  induction j generalizing i with
  | zero =>
    by_cases he : i ≤ M
    · exact h.axis hp ht he
    have hz : basis M i 0 = 0 := by
      funext q
      simp [basis,show q.1.val ≠ i by omega]
    rw [hz,map_zero]
  | succ j ih =>
    by_cases he : i ≤ M
    · have hd := h.equation he (by omega : j ≤ M) (ih (by omega) i) (v:=1) (by simp)
      rw [ih (by omega) (i+1),smul_zero,add_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (hp _ (by omega) (by omega)) (sinh_off (by simp [ht])))
    have hz : basis M i (j+1) = 0 := by
      funext q
      simp [basis,show q.1.val ≠ i by omega]
    rw [hz,map_zero]

theorem Raises.zero (h : Raises η D) (hp : Regular M η) (ht : η.re = 0) : D = 0 := by
  apply LinearMap.pi_ext
  intro i z
  have he : Pi.single i z = z • basis M i.1.val i.2.val := by
    funext q
    simp [Pi.single_apply,basis,Prod.ext_iff,Fin.ext_iff]
  rw [he,map_smul,h.all hp ht (by omega),smul_zero]
  rfl

end XXZ.Step61.Site.Fusion.Spin.Exchange
end

/-! Step 69 §2, the scalar multiplying the exchange of two equal
auxiliary spaces on the center line is nonzero. -/
noncomputable section
open Complex Function Finset
namespace XXZ.Step61.Site.Fusion.Spin.Exchange
open Bethe
variable {M : ℕ} {η r c : ℂ}

def vacuum (M : ℕ) : Aux (Fin M) := fun k x =>
  if k=0 ∧ x=(fun _ => false) then 1 else 0

theorem down_zero (x : Fin M → Bool) : numberDown x = 0 ↔ x = (fun _ => false) := by
  constructor
  · intro h
    funext i
    unfold numberDown at h
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp h i (mem_univ _)
    cases e : x i <;> simp [e] at hi ⊢
  rintro rfl
  simp [numberDown]

theorem gate_vacuum (η v : ℂ) (i : Fin M) :
    gate M η v i (vacuum M) = S η v M • vacuum M := by
  funext k x
  have hx : update x i true ≠ (fun _ => false) := by
    intro e
    simpa using congrFun e i
  by_cases he : x = fun _ => false
  · subst x
    cases k <;> simp [gate,vacuum,S,hx]
  cases e : x i <;> simp [gate,vacuum,he,hx,e]

theorem pass_vacuum (hp : Regular M η) (a : List (Fin M)) :
    ∃ c : ℂ, c ≠ 0 ∧ pass M η (descending η 0) a (vacuum M) = c • vacuum M := by
  induction a with
  | nil => exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  | cons i a ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hd : S η (descending η 0 i) M = p η (M-i.val) := by
      rw [S,p,descending,Nat.cast_sub i.isLt.le]; congr 1; ring
    exact ⟨c * p η (M-i.val),mul_ne_zero hc (hp _ (by omega) (by omega)),
      by rw [pass,he,gate_smul,gate_vacuum,hd,smul_smul]⟩

theorem exchange_vacuum (hp : Regular M η) :
    ∃ c : ℂ, c ≠ 0 ∧ exchange M M η 0 (basis M 0 0) = c • swap M (basis M 0 0) := by
  obtain ⟨c,hc,he⟩ := pass_vacuum hp (List.ofFn id).reverse
  refine ⟨c,hc,?_⟩
  funext q
  have hv (k : ℕ) (hk : k ≤ M) (x : Fin M → Bool) :
      expandPair (basis M 0 0) k x = vacuum M k x := by
    simp [expandPair,basis,clip,min_eq_left hk,down,vacuum,down_zero]
  have hh := pass_congr M η (descending η 0) (List.ofFn id).reverse _ _ hv
    q.1.val (by omega) (representative q.2)
  rw [he,Pi.smul_apply,Pi.smul_apply,←hv _ (by omega)] at hh
  change pass M η (descending η 0) (List.ofFn id).reverse (expandPair (basis M 0 0))
    q.1.val (representative q.2) = c • basis M 0 0 (q.2,q.1)
  rw [hh]
  simp [expandPair,basis,and_comm]

set_option maxHeartbeats 720000 in
theorem exchange_raises (hs : sinh η ≠ 0) (ht : η.re = 0)
    (hc : exchange M M η 0 (basis M 0 0) = c • swap M (basis M 0 0)) :
    Raises η (exchange M M η 0 - c • swap M) where
  vacuum := sub_eq_zero.mpr hc
  next G h v hv := by
    change exchange M M η 0 G - c • swap M G = 0 at h
    have he : onAB η 0 (input G) = input (c • swap M G) := by
      funext b
      cases b <;> simp [onAB,input,sub_eq_zero.mp h]
    have hx := exchange_identity hs ht hv v (input G)
    rw [sub_self,he] at hx
    change exchange M M η 0 (raising η v G) - c • swap M (raising η v G) = 0
    apply sub_eq_zero.mpr
    funext q
    have hd := congrFun (congrFun hx false) q
    change exchange M M η 0 (raising η v G) q = _ at hd
    rw [hd]
    simp only [raising,onA,onB,swap,LinearMap.coe_mk,AddHom.coe_mk,input,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
      mul_zero,sum_const_zero,add_zero,mul_sum,mul_add]
    refine congrArg₂ (·+·) ?_ ?_ <;>
      refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_) <;> ring

theorem exchange_zero (hp : Regular M η) (ht : η.re = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ exchange M M η 0 = c • swap M := by
  obtain ⟨c,hc,he⟩ := exchange_vacuum hp
  have hs : sinh η ≠ 0 := by simpa [p] using hp 1 (by omega) (by omega)
  exact ⟨c,hc,sub_eq_zero.mp ((exchange_raises hs ht he).zero hp ht)⟩

end XXZ.Step61.Site.Fusion.Spin.Exchange
end


