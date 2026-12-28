import XXZ.PhaseFourDetExterior
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

/-! At the homogeneous point the first derivative of the Koszul
differential anticommutes with that differential. Only individual
directions are taken, so no compatibility of mixed partials is used. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Finset
variable {ι M A : Type} [AddCommGroup M] [Module ℂ M] [CommRing A]
    [Fintype ι] {f : Form ι M}

/-- Infinitesimal variation of an action. -/
structure Variation (ρ : A →+* Module.End ℂ M) where
  δ : A →+ Module.End ℂ M
  product : ∀ a b, δ (a*b) = ρ a * δ b + δ a * ρ b

namespace Variation
variable {ρ : A →+* Module.End ℂ M} (v : Variation ρ) (r : ι → A)

theorem anti (hf : Alt f) :
    d (v.δ ∘ r) (d (ρ ∘ r) f) = -d (ρ ∘ r) (d (v.δ ∘ r) f) := by
  rw [eq_neg_iff_add_eq_zero]
  funext l
  let u (i j : ι) := v.δ (r i * r j) (f (j::i::l))
  have he : (d (v.δ ∘ r) (d (ρ ∘ r) f) + d (ρ ∘ r) (d (v.δ ∘ r) f)) l =
      ∑ i, ∑ j, u i j := by
    simp only [Pi.add_apply,d,Function.comp_apply,map_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold u
    rw [v.product,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,add_comm]
  rw [he]
  apply eq_zero
  conv_lhs => rw [sum_comm]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have e : f (i::j::l) = -f (j::i::l) := hf [] i j l
  unfold u
  rw [mul_comm (r j) (r i),e,map_neg]

end Variation
end XXZ.Step65.Det.Koszul

end

/-! Component matrices for the comparison of Koszul complexes in
Stacks Project tag 0BWC. We use lists of rows, so that a row can be
inserted at an arbitrary position without hypotheses on the degree. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Matrix
variable {ι A : Type} [CommRing A] {m : ℕ} (e : ι ≃ Fin m)

def rows (l : List (ι → A)) : Matrix ι ι A :=
  Matrix.of fun i => l[(e i).val]?.getD 0

theorem rows_apply (l : List (ι → A)) (i : ι) : rows e l i = l[(e i).val]?.getD 0 := rfl

theorem rows_eq (p q : List (ι → A)) (x : ι → A) {i : ι} (hi : (e i).val = p.length) :
    rows e (p ++ x::q) i = x := by
  simp [rows_apply,hi]

theorem rows_ne (p q : List (ι → A)) (x y : ι → A) {i : ι} (hi : (e i).val ≠ p.length) :
    rows e (p ++ x::q) i = rows e (p ++ y::q) i := by
  rw [rows_apply,rows_apply]
  rcases lt_or_gt_of_ne hi with h|h
  · rw [List.getElem?_append_left h,List.getElem?_append_left h]
  rw [List.getElem?_append_right h.le,List.getElem?_append_right h.le,
    show (e i).val-p.length = (e i).val-p.length-1+1 by omega]
  rfl

theorem position_ne {i j : ι} (h : j ≠ i) {k : ℕ} (hi : (e i).val = k) :
    (e j).val ≠ k := fun h' => h (e.injective (Fin.ext (h'.trans hi.symm)))

variable [DecidableEq ι]

theorem rows_update (p q : List (ι → A)) (x : ι → A) {i : ι} (hi : (e i).val = p.length) :
    rows e (p ++ x::q) = (rows e (p ++ 0::q)).updateRow i x := by
  apply Matrix.ext
  intro j k
  by_cases hj : j = i
  · subst j; rw [updateRow_self,rows_eq e p q _ hi]
  rw [updateRow_ne hj,rows_ne e p q x 0 (position_ne e hj hi)]

theorem rows_swap (p q : List (ι → A)) (x y : ι → A) {i j : ι}
    (hi : (e i).val = p.length) (hj : (e j).val = p.length+1) :
    rows e (p ++ x::y::q) = (rows e (p ++ y::x::q)).submatrix (Equiv.swap i j) id := by
  have h (u v : ι → A) : p ++ u::v::q = (p++[u]) ++ v::q := by simp
  have h' (u : ι → A) : (e j).val = (p++[u]).length := by simp [hj]
  apply Matrix.ext
  intro a b
  rw [submatrix_apply,id_eq]
  by_cases ha : a = i
  · subst a; rw [Equiv.swap_apply_left,rows_eq e p _ _ hi,h y x,rows_eq e _ _ _ (h' y)]
  by_cases hb : a = j
  · subst a; rw [Equiv.swap_apply_right,rows_eq e p _ _ hi,h x y,rows_eq e _ _ _ (h' x)]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,rows_ne e p _ x y (position_ne e ha hi),
    h y y,h y x,rows_ne e _ q y x (position_ne e hb (h' y))]

variable [Fintype ι]

def volume (l : List (ι → A)) := if l.length = m then (rows e l).det else 0

theorem volume_swap (p q : List (ι → A)) (x y : ι → A) :
    volume e (p ++ x::y::q) = -volume e (p ++ y::x::q) := by
  simp only [volume,List.length_append,List.length_cons]
  split
  · next h =>
    let i := e.symm ⟨p.length,by omega⟩
    let j := e.symm ⟨p.length+1,by omega⟩
    have hi : (e i).val = p.length := by simp [i]
    have hj : (e j).val = p.length+1 := by simp [j]
    have hn : i ≠ j := by intro he;rw [he,hj] at hi;omega
    rw [rows_swap e p q x y hi hj,det_permute,Equiv.Perm.sign_swap hn]
    simp
  · simp

def insertRow (p q : List (ι → A)) : (ι → A) →ₗ[A] A where
  toFun x := volume e (p ++ x::q)
  map_add' x y := by
    simp only [volume,List.length_append,List.length_cons]
    split
    · next h =>
      let i := e.symm ⟨p.length,by omega⟩
      have hi : (e i).val = p.length := by simp [i]
      rw [rows_update e p q (x+y) hi,rows_update e p q x hi,rows_update e p q y hi,
        det_updateRow_add]
    · simp
  map_smul' c x := by
    simp only [volume,List.length_append,List.length_cons,RingHom.id_apply]
    split
    · next h =>
      let i := e.symm ⟨p.length,by omega⟩
      have hi : (e i).val = p.length := by simp [i]
      rw [rows_update e p q (c • x) hi,rows_update e p q x hi,det_updateRow_smul,smul_eq_mul]
    · simp

end XXZ.Step65.Det.Koszul

end

/-! Expansion of the comparison map in minors. The empty left
index gives the determinant of the identity. The empty right
index gives a multiple of the determinant of the matrix. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Matrix Finset
variable {ι A : Type} [CommRing A] [DecidableEq ι] [Fintype ι] {m : ℕ}
    (e : ι ≃ Fin m) (B : Matrix ι ι A)

def block (j i : List ι) : A := volume e (j.reverse.map (fun i => (Bᵀ i : ι → A)) ++ i.map (fun i => ((1 : Matrix ι ι A) i : ι → A)))

theorem block_rows (j : List ι) : Alt (block e B j) := by
  intro p a b q
  simpa only [block,List.map_append,List.map_cons,List.append_assoc] using
    volume_swap e (j.reverse.map (fun i => (Bᵀ i : ι → A)) ++ p.map (fun i => ((1 : Matrix ι ι A) i : ι → A))) (q.map (fun i => ((1 : Matrix ι ι A) i : ι → A)))
      ((1 : Matrix ι ι A) a) ((1 : Matrix ι ι A) b)

theorem block_cols (i : List ι) : Alt (fun j => block e B j i) := by
  intro p a b q
  simpa only [block,List.reverse_append,List.reverse_cons,List.map_append,List.map_cons,
    List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using
    volume_swap e (q.reverse.map (fun i => (Bᵀ i : ι → A))) (p.reverse.map (fun i => (Bᵀ i : ι → A)) ++ i.map (fun i => ((1 : Matrix ι ι A) i : ι → A))) (Bᵀ b) (Bᵀ a)

theorem block_start : block e B [] (List.ofFn e.symm) = 1 := by
  have he : rows e ((List.ofFn e.symm).map (fun i => ((1 : Matrix ι ι A) i : ι → A))) = 1 := by
    apply Matrix.ext
    intro i j
    simp [rows_apply,(e i).isLt,Matrix.one_apply]
  simp only [block,volume,List.reverse_nil,List.map_nil,List.nil_append,
    List.length_map,List.length_ofFn,ite_true,he,det_one]

theorem block_last (j : List ι) :
    block e B j [] = block e (1 : Matrix ι ι A) j [] * B.det := by
  have he : rows e (j.reverse.map (fun i => (Bᵀ i : ι → A))) = rows e (j.reverse.map (fun i => ((1 : Matrix ι ι A) i : ι → A))) * Bᵀ := by
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_apply]
    simp only [rows_apply,List.getElem?_map]
    cases j.reverse[(e i).val]? with
    | none => simp
    | some a => simp [Matrix.one_apply]
  simp only [block,volume,List.map_nil,List.append_nil,transpose_one,List.length_map,
    he,det_mul,det_transpose]
  split <;> simp

theorem block_map (j i : List ι) (r : ι → A) :
    ∑ a, (B *ᵥ r) a * block e B j (a::i) = ∑ a, r a * block e B (a::j) i := by
  let L := insertRow e (j.reverse.map (fun i => (Bᵀ i : ι → A))) (i.map (fun i => ((1 : Matrix ι ι A) i : ι → A)))
  have hj (a : ι) : block e B j (a::i) = L ((1 : Matrix ι ι A) a) := rfl
  have hi (a : ι) : block e B (a::j) i = L (Bᵀ a) := by
    simp only [block,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h (V : Matrix ι ι A) (w : ι → A) :
      ∑ a, w a * L (V a) = L (w ᵥ* V) := by
    rw [vecMul_eq_sum,map_sum]
    exact sum_congr rfl fun a _ => (L.map_smul (w a) (V a)).symm
  have hx : r ᵥ* Bᵀ = B *ᵥ r := by
    funext k
    simp only [vecMul,mulVec,dotProduct,transpose_apply,mul_comm]
  simp_rw [hj,hi]
  rw [h,h,hx,vecMul_one]

end XXZ.Step65.Det.Koszul

end

/-! Stacks Project tag 0BWC, comparison on top degree, using the
first derivative in each site direction. The determinant represents
the top component. A boundary there can be propagated to the other
end of the complex by the differentiated chain identity. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Matrix Finset
variable {ι M A : Type} [CommRing A] [AddCommGroup M] [Module ℂ M]
    [DecidableEq ι] [Fintype ι] {m : ℕ} (e : ι ≃ Fin m)
    (B : Matrix ι ι A) (r : ι → A) (ρ : A →+* Module.End ℂ M) (x : M)

def component (ψ : A →+ Module.End ℂ M) (i : List ι) : Form ι M :=
  fun j => ψ (block e B j i) x

theorem component_alt (ψ : A →+ Module.End ℂ M) (i : List ι) :
    Alt (component e B x ψ i) := by
  intro p a b q
  have h : block e B (p ++ a::b::q) i = -block e B (p ++ b::a::q) i :=
    block_cols e B i p a b q
  simp only [component,h,map_neg,LinearMap.neg_apply]

theorem direction (h0 : ∀ a, ρ ((B *ᵥ r) a) = 0) (k : ι) (v : Variation ρ)
    (he : ∀ a, v.δ ((B *ᵥ r) a) = if a = k then 1 else 0) (i : List ι) :
    component e B x ρ.toAddMonoidHom (k::i) =
      d (ρ ∘ r) (component e B x v.δ i) +
      d (v.δ ∘ r) (component e B x ρ.toAddMonoidHom i) := by
  funext j
  have h := congrArg (fun a => v.δ a x) (block_map e B j i r)
  simp only [map_sum,LinearMap.sum_apply,v.product,h0,he,zero_mul,zero_add,
    LinearMap.add_apply,sum_add_distrib] at h
  rw [Finset.sum_eq_single k] at h
  · rw [ite_eq_left rfl,one_mul] at h
    exact h
  · intro a _ ha
    rw [ite_eq_right ha,zero_mul,LinearMap.zero_apply]
  · simp

theorem propagate (h0 : ∀ a, ρ ((B *ᵥ r) a) = 0)
    (hv : ∀ k : ι, ∃ v : Variation ρ, ∀ a, v.δ ((B *ᵥ r) a) = if a = k then 1 else 0)
    (hz : ρ B.det x = 0) (i : List ι) :
    ∃ g : Form ι M, Alt g ∧ component e B x ρ.toAddMonoidHom i = d (ρ ∘ r) g := by
  induction i with
  | nil =>
    refine ⟨0,fun _ _ _ _ => by simp,?_⟩
    funext j
    change ρ (block e B j []) x = _
    rw [block_last,map_mul,mul_apply_eq_comp,hz,map_zero]
    simp [d]
  | cons k i ih =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨v,hv⟩ := hv k
    refine ⟨component e B x v.δ i - d (v.δ ∘ r) g,
      (component_alt e B x _ _).sub (hg.d _),?_⟩
    rw [direction e B r ρ x h0 k v hv i,he,v.anti r hg,d_sub,sub_eq_add_neg]

theorem survives (h0 : ∀ a, ρ ((B *ᵥ r) a) = 0)
    (hv : ∀ k : ι, ∃ v : Variation ρ, ∀ a, v.δ ((B *ᵥ r) a) = if a = k then 1 else 0)
    (φ : M →ₗ[ℂ] ℂ) (hφ : ∀ i y, φ (ρ (r i) y) = 0)
    (hx : φ x ≠ 0) : ρ B.det x ≠ 0 := by
  intro hz
  let e := Fintype.equivFin ι
  obtain ⟨g,_,h⟩ := propagate e B r ρ x h0 hv hz (List.ofFn e.symm)
  have he : ρ (block e B [] (List.ofFn e.symm)) x = ∑ i, ρ (r i) (g [i]) := congrFun h []
  rw [block_start,map_one,one_apply_eq_self] at he
  exact hx (by rw [he,map_sum]; exact sum_eq_zero fun i _ => hφ _ _)

end XXZ.Step65.Det.Koszul

end

/-! Evaluation on row vectors permits a right joint eigenvector as
the residue functional. Infinitesimal matrix identities are encoded
by 2-by-2 block upper triangular matrices. -/
noncomputable section
namespace XXZ.Step65.Det.Koszul
open Matrix
variable {κ ι A : Type} [Fintype κ] [DecidableEq κ] [CommRing A]

abbrev Mat (κ : Type) := Matrix κ κ ℂ

def double (M N : Mat κ) : Mat (κ ⊕ κ) := Matrix.fromBlocks M N 0 M

def right (M : Mat κ) : Module.End ℂ (κ → ℂ) where
  toFun x := x ᵥ* M
  map_add' := fun _ _ => add_vecMul ..
  map_smul' := fun _ _ => smul_vecMul ..

omit [DecidableEq κ] in
theorem right_mul (M N : Mat κ) : right (M*N) = right N * right M := by
  apply LinearMap.ext
  intro x
  exact (vecMul_vecMul x M N).symm

omit [DecidableEq κ] in
theorem right_add (M N : Mat κ) : right (M+N) = right M + right N := by
  apply LinearMap.ext
  intro x
  exact vecMul_add ..

omit [DecidableEq κ] in
theorem right_zero : right (0:Mat κ) = 0 := by
  apply LinearMap.ext
  intro x
  exact vecMul_zero x

theorem right_one : right (1:Mat κ) = 1 := by
  apply LinearMap.ext
  intro x
  exact vecMul_one x

def action (ρ : A →+* Mat κ) : A →+* Module.End ℂ (κ → ℂ) where
  toFun a := right (ρ a)
  map_one' := by rw [map_one,right_one]
  map_mul' a b := by rw [mul_comm a b,map_mul,right_mul]
  map_zero' := by rw [map_zero,right_zero]
  map_add' a b := by rw [map_add,right_add]

def delta (σ : A →+* Mat (κ ⊕ κ)) : A →+ Module.End ℂ (κ → ℂ) where
  toFun a := right (σ a).toBlocks₁₂
  map_zero' := by
    rw [map_zero]
    exact right_zero
  map_add' a b := by
    rw [map_add]
    exact right_add (σ a).toBlocks₁₂ (σ b).toBlocks₁₂

def variation (ρ : A →+* Mat κ) (σ : A →+* Mat (κ ⊕ κ))
    (h : ∀ a, ∃ Q, σ a = double (ρ a) Q) : Variation (action ρ) where
  δ := delta σ
  product a b := by
    obtain ⟨P,hP⟩ := h a
    obtain ⟨Q,hQ⟩ := h b
    change right (σ (a*b)).toBlocks₁₂ = right (ρ a) * right (σ b).toBlocks₁₂ +
      right (σ a).toBlocks₁₂ * right (ρ b)
    rw [mul_comm a b,map_mul,hP,hQ]
    simp only [double,fromBlocks_multiply,toBlocks_fromBlocks₁₂,right_add,right_mul]
    exact add_comm _ _

structure Response [DecidableEq ι] (ρ : A →+* Mat κ) (F : ι → A) (k : ι) where
  lift : A →+* Mat (κ ⊕ κ)
  shape : ∀ a, ∃ Q, lift a = double (ρ a) Q
  output : ∀ i, lift (F i) = double 0 ((if i = k then (1:ℂ) else 0) • (1:Mat κ))

variable [DecidableEq ι] {ρ : A →+* Mat κ} {F : ι → A} {k : ι}

theorem Response.direction (h : Response ρ F k) (a : ι) :
    (variation ρ h.lift h.shape).δ (F a) = if a = k then 1 else 0 := by
  change right (h.lift (F a)).toBlocks₁₂ = _
  rw [h.output,double,toBlocks_fromBlocks₁₂]
  split <;> simp [right_one,right_zero]

variable [Fintype ι]

theorem nonzero (B : Matrix ι ι A) (r : ι → A) (v : κ → ℂ)
    (he : B *ᵥ r = F) (h0 : ∀ a, ρ (F a) = 0)
    (hs : ∀ k, Nonempty (Response ρ F k))
    (hv : v ≠ 0) (hw : ∀ i, ρ (r i) *ᵥ v = 0) :
    ρ B.det ≠ 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  let φ : (κ → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun x => x ⬝ᵥ v
    map_add' := fun _ _ => add_dotProduct ..
    map_smul' := fun _ _ => smul_dotProduct .. }
  have hx : φ (Pi.single k 1) ≠ 0 := by
    change Pi.single k 1 ⬝ᵥ v ≠ 0
    rw [single_dotProduct,one_mul]
    exact hk
  have hφ (i) (x : κ → ℂ) : φ (action ρ (r i) x) = 0 := by
    change x ᵥ* ρ (r i) ⬝ᵥ v = 0
    rw [←dotProduct_mulVec,hw,dotProduct_zero]
  intro hz
  refine survives B r (action ρ) (Pi.single k 1) ?_ ?_ φ hφ hx ?_
  · intro a
    rw [he]
    change right (ρ (F a)) = 0
    rw [h0,right_zero]
  · intro j
    obtain ⟨h⟩ := hs j
    rw [he]
    exact ⟨variation ρ h.lift h.shape,h.direction⟩
  change right (ρ B.det) (Pi.single k 1) = 0
  rw [hz,right_zero,LinearMap.zero_apply]

end XXZ.Step65.Det.Koszul

end
