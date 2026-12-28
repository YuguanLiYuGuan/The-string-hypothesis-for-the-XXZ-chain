import XXZ.PhaseThreeShapeLocal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-! The actual finite-variable Schur polynomials of TauCeti indexed by
the subsets used in the estimate on shapes. Each column of a bounded
semistandard tableau gives a set of distinct entries. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

namespace Rect
open TauCeti

variable {a d L : ℕ} {μ : YoungDiagram} {s : Finset (Fin L)}

structure Encodes (s : Finset (Fin L)) (a : ℕ) (μ : YoungDiagram) : Prop where
  rows : s.card = a
  width : μ.rowLen 0 ≤ L
  columns : ∀ j : Fin L, (tall s j).card = μ.colLen j.val

theorem Encodes.unique {ν : YoungDiagram} (h : Encodes s a μ) (g : Encodes s a ν) :
    μ = ν := by
  ext ⟨i,j⟩
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells]
  by_cases hj : j < L
  · rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,
      ← h.columns ⟨j,hj⟩,g.columns]
  have h₁ := (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h.width
  have h₂ := (ν.rowLen_anti 0 i (Nat.zero_le i)).trans g.width
  rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem encode (ha : μ.colLen 0 ≤ a) (hd : μ.rowLen 0 ≤ d) (hL : a+d ≤ L) :
    ∃ s : Finset (Fin L), Encodes s a μ := by
  let f (i : Fin a) : Fin L :=
    ⟨i.val + μ.rowLen (a-1-i.val),by
      have := (μ.rowLen_anti 0 (a-1-i.val) (Nat.zero_le _)).trans hd
      omega⟩
  have hf : StrictMono f := by
    intro i j hij
    change i.val + μ.rowLen (a-1-i.val) < j.val + μ.rowLen (a-1-j.val)
    have := μ.rowLen_anti (a-1-j.val) (a-1-i.val) (by omega)
    omega
  let s := univ.image f
  have hs : s.card = a := by rw [card_image_of_injective _ hf.injective,card_univ,Fintype.card_fin]
  have hw (i : ℕ) (hi : i < a) : width s i = μ.rowLen (a-1-i) := by
    let g (j : Fin s.card) := f (j.cast hs)
    have hg : g = s.orderEmbOfFin rfl := orderEmbOfFin_unique rfl
      (fun j => mem_image.mpr ⟨j.cast hs,mem_univ _,rfl⟩) (fun _ _ h => hf h)
    rw [width,dite_eq_left (by omega),← hg]
    simp [g,f]
  refine ⟨s,hs,by omega,fun j => ?_⟩
  have hp : μ.colLen j.val ≤ a := (μ.colLen_anti 0 _ (Nat.zero_le _)).trans ha
  rw [← card_range (μ.colLen j.val)]
  refine card_bij (fun i _ => a-1-i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have he : i < a := hs ▸ mem_range.mp hi
    rw [hw i he] at h
    exact mem_range.mpr <| YoungDiagram.mem_iff_lt_colLen.mp <|
      YoungDiagram.mem_iff_lt_rowLen.mpr h
  · intro i hi j hj h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro i hi
    have he := mem_range.mp hi
    have h : a-1-(a-1-i) = i := by omega
    refine ⟨a-1-i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,h⟩
    rw [hw _ (by omega),h]
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr he)

def letter (T : BoundedSSYT a μ) (j : ℕ) (i : Fin (μ.colLen j)) : Fin a :=
  ⟨T.1 i.val j,T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩

theorem letter_mono (T : BoundedSSYT a μ) (j : ℕ) : StrictMono (letter T j) :=
  fun _ k h => T.1.col_strict h (YoungDiagram.mem_iff_lt_colLen.mpr k.isLt)

def columns (L : ℕ) (T : BoundedSSYT a μ) (j : Fin L) := univ.image (letter T j.val)

theorem fills (h : Encodes s a μ) (T : BoundedSSYT a μ) : Fills s (columns L T) := by
  refine ⟨h.rows,fun j => ?_⟩
  rw [columns,card_image_of_injective _ (letter_mono T _).injective,card_univ,Fintype.card_fin,
    h.columns]

theorem weight (h : Encodes s a μ) (T : BoundedSSYT a μ) (x : Fin a) :
    BoundedSSYT.weight T x = count (columns L T) x := by
  rw [BoundedSSYT.weight_apply,SemistandardYoungTableau.content_apply,count,
    sum_boole]
  have lt (c : ℕ × ℕ) (hc : c ∈ μ.cells) : c.2 < L :=
    (YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hc)).trans_le
      ((μ.rowLen_anti _ _ (Nat.zero_le _)).trans h.width)
  refine card_bij (fun c hc => ⟨c.2,lt c (mem_filter.mp hc).1⟩) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,he⟩ := mem_filter.mp hc
    have hi := YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hm)
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr
      ⟨⟨i,hi⟩,mem_univ _,Fin.ext he⟩⟩
  · rintro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ e
    have h : j = l := congrArg Fin.val e
    subst l
    obtain ⟨hi,hi'⟩ := mem_filter.mp h₁
    obtain ⟨hk,hk'⟩ := mem_filter.mp h₂
    let u : Fin (μ.colLen j) :=
      ⟨i,YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hi)⟩
    let v : Fin (μ.colLen j) :=
      ⟨k,YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hk)⟩
    have he : u = v := (letter_mono T j).injective (Fin.ext (hi'.trans hk'.symm))
    exact Prod.ext (congrArg Fin.val he) rfl
  · intro j hj
    obtain ⟨i,_,he⟩ := mem_image.mp (mem_filter.mp hj).2
    exact ⟨(i.val,j.val),mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt),congrArg Fin.val he⟩,Fin.ext rfl⟩

def mult (μ : YoungDiagram) (T : Fin L → Finset (Fin a)) : ℂ :=
  ((univ.filter fun S : BoundedSSYT a μ => columns L S = T).card : ℂ)

def weights (L : ℕ) : Weights L := by
  classical
  exact fun s a => if h : ∃ μ, Encodes s a μ then mult h.choose else fun _ => 0

theorem weights_eq (h : Encodes s a μ) : weights L s a = mult μ := by
  classical
  unfold weights
  have he : ∃ μ, Encodes s a μ := ⟨μ,h⟩
  rw [dite_eq_left he,he.choose_spec.unique h]

def value (s : Finset (Fin L)) (x : Fin a → ℂ) :=
  ∑ T ∈ fillings s a, weights L s a T * ∏ j, x j ^ count T j

theorem eval_diagram (h : Encodes s a μ) (x : Fin a → ℂ) :
    MvPolynomial.eval x (diagramSchurPoly a ℂ μ) = value s x := by
  classical
  have hm : ∀ T ∈ (univ : Finset (BoundedSSYT a μ)), columns L T ∈ fillings s a :=
    fun T _ => mem_filter.mpr ⟨mem_univ _,fills h T⟩
  rw [TauCeti.eval_diagramSchurPoly,← sum_fiberwise_of_maps_to hm,value,weights_eq h]
  refine sum_congr rfl fun T _ => ?_
  rw [mult,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS => ?_
  exact prod_congr rfl fun j _ => by rw [weight h S,(mem_filter.mp hS).2]

end Rect
end XXZ.Step42.Shape

/-! The rectangular spanning argument of Step 40 §4.2. Reduce each
homogeneous component in TauCeti's Schur basis. A diagram outside the
rectangle has a Jacobi--Trudi first row divisible, term by term, by a
complete homogeneous symmetric function of index greater than d. -/
namespace XXZ.Step42.Shape

namespace Rect
open TauCeti MvPolynomial

variable {a d : ℕ}
abbrev Poly (a : ℕ) := MvPolynomial (Fin a) ℂ

theorem hInt_symm (k : ℤ) : (hsymmInt (Fin a) ℂ k).IsSymmetric := by
  rcases le_or_gt 0 k with h|h
  · rw [hsymmInt_of_nonneg h]
    exact hsymm_isSymmetric _ _ _
  rw [hsymmInt_of_neg h]
  exact IsSymmetric.zero

theorem outside (M : Submodule ℂ (Poly a))
    (h : ∀ k, d < k → ∀ g : Poly a, g.IsSymmetric → hsymm (Fin a) ℂ k * g ∈ M)
    (μ : YoungDiagram) (hd : d < μ.rowLen 0) :
    diagramSchurPoly a ℂ μ ∈ M := by
  let r := μ.colLen 0 + 1
  let z : Fin r := ⟨0,Nat.succ_pos _⟩
  rw [diagramSchurPoly_eq_det_hsymmInt a μ (r := r) (Nat.le_succ _),Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  apply M.toAddSubgroup.zsmul_mem
  let i := σ.symm z
  rw [← mul_prod_erase _ _ (mem_univ i),Matrix.of_apply,
    show σ i = z from σ.apply_symm_apply z]
  change hsymmInt (Fin a) ℂ (((μ.rowLen 0:ℤ) - (0:ℕ)) + (i.val:ℕ)) * _ ∈ M
  rw [hsymmInt_of_nonneg (by omega)]
  apply h _ (by omega)
  apply (mem_symmetricSubalgebra _).mp
  apply prod_mem
  intro j _
  exact (mem_symmetricSubalgebra _).mpr (hInt_symm _)

theorem schur_symm {μ : YoungDiagram} (ha : μ.colLen 0 ≤ a) :
    (diagramSchurPoly a ℂ μ).IsSymmetric := by
  rw [diagramSchurPoly_eq_det_hsymmInt _ _ ha]
  intro ρ
  rw [AlgHom.map_det]
  congr 1
  ext i j : 1
  exact hInt_symm _ ρ

theorem span (M : Submodule ℂ (Poly a))
    (h : ∀ k, d < k → ∀ g : Poly a, g.IsSymmetric → hsymm (Fin a) ℂ k * g ∈ M)
    (hin : ∀ μ : YoungDiagram, μ.colLen 0 ≤ a → μ.rowLen 0 ≤ d → diagramSchurPoly a ℂ μ ∈ M)
    (p : Poly a) (hp : p.IsSymmetric) : p ∈ M := by
  classical
  rw [← sum_homogeneousComponent p]
  apply Submodule.sum_mem
  intro k _
  have hc : homogeneousComponent k p ∈ symmetricHomogeneousSubmodule (Fin a) ℂ k := by
    refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e => ?_,homogeneousComponent_isHomogeneous _ _⟩
    rw [rename_homogeneousComponent,hp e]
  let b := schurPolyBasis (Fin a) ℂ k
  have he := congrArg (fun x : symmetricHomogeneousSubmodule (Fin a) ℂ k => x.val)
    (b.sum_repr ⟨_,hc⟩)
  simp only [Submodule.coe_sum,Submodule.coe_smul,b,coe_schurPolyBasis] at he
  rw [← he]
  apply Submodule.sum_mem
  intro ν _
  apply M.smul_mem
  have hν : ν.val.parts.card ≤ a := by simpa using ν.property
  let μ := YoungDiagram.ofPartition ν.val
  have hμ : μ.colLen 0 ≤ a :=
    (YoungDiagram.colLen_zero_ofPartition ν.val).trans_le hν
  rw [schurPoly_eq_det_hsymmInt ν.val hν,← diagramSchurPoly_eq_det_hsymmInt a μ hμ]
  exact (le_or_gt (μ.rowLen 0) d).elim (hin _ hμ) (outside M h μ)

end Rect
end XXZ.Step42.Shape

/-! In the quotient where the elementary generating functions multiply
to 1, the complete homogeneous functions of the first set are precisely
the signed elementary functions of the second. -/
namespace XXZ.Step42.Shape

namespace Rect
open MvPolynomial TauCeti
variable {a d : ℕ}

abbrev Sym (a : ℕ) := ↥(symmetricSubalgebra (Fin a) ℂ)

def elem (a k : ℕ) : Sym a :=
  ⟨esymm _ _ k,esymm_isSymmetric _ _ _⟩

def minusE (a k : ℕ) : Sym a := (-1)^k * elem a k

def complete (a k : ℕ) : Sym a :=
  ⟨hsymm _ _ k,hsymm_isSymmetric _ _ _⟩

def schur {μ : YoungDiagram} (h : μ.colLen 0 ≤ a) : Sym a :=
  ⟨diagramSchurPoly a ℂ μ,schur_symm h⟩

theorem minusE_zero (hk : a < d) : minusE a d = 0 := by
  have h : esymm (Fin a) ℂ d = 0 := by
    rw [esymm_eq_multiset_esymm]
    exact Multiset.esymm_of_card_lt (by simpa using hk)
  have he : elem a d = 0 := Subtype.ext h
  rw [minusE,he,mul_zero]

theorem convolution (a m : ℕ) :
    ∑ p ∈ antidiagonal m, complete a p.1 * minusE a p.2 = if m=0 then 1 else 0 := by
  let v := (symmetricSubalgebra (Fin a) ℂ).val
  apply Subtype.ext
  change v _ = v _
  rw [map_sum,apply_ite v,map_one,map_zero]
  simp only [map_mul,minusE,map_pow,map_neg,map_one]
  simpa [v,complete,elem] using sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ:=Fin a) ℂ m

variable {R : Type*} [CommRing R] [Algebra ℂ R] (A : Sym a →ₐ[ℂ] R) (B : Sym d →ₐ[ℂ] R)

def Inverse : Prop := ∀ m : ℕ,
  ∑ p ∈ antidiagonal m, A (minusE a p.1) * B (minusE d p.2) = if m=0 then 1 else 0

theorem Inverse.eq (h : Inverse A B) (k : ℕ) :
    A (complete a k) = B (minusE d k) := by
  let H := PowerSeries.mk (fun k => A (complete a k))
  let E := PowerSeries.mk (fun k => A (minusE a k))
  let D := PowerSeries.mk (fun k => B (minusE d k))
  have he : H*E = 1 := by
    ext m
    simp only [H,E,PowerSeries.coeff_mul,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    simpa only [map_sum,map_mul,apply_ite A,map_zero,map_one] using congrArg A (convolution a m)
  have hd : E*D = 1 := by
    ext m
    simp only [E,D,PowerSeries.coeff_mul,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    exact h m
  have hh : H = D := by rw [← one_mul D,← he,mul_assoc,hd,mul_one]
  simpa only [H,D,PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) hh

theorem Inverse.vanish (h : Inverse A B) {k : ℕ} (hk : d < k) : A (complete a k) = 0 := by
  rw [h.eq A B,minusE_zero hk,map_zero]

theorem Inverse.right (h : Inverse A B) (g : Sym d) : B g ∈ A.range := by
  obtain ⟨f,rfl⟩ := esymmAlgHom_surjective (σ:=Fin d) ℂ
    (show Fintype.card (Fin d) ≤ d by simp) g
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes]; exact A.range.algebraMap_mem _
  | add p q hp hq => rw [map_add,map_add]; exact A.range.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul,map_mul]
    apply A.range.mul_mem hp
    have he : esymmAlgHom (Fin d) ℂ d (X j) = elem d (j.val+1) := by
      rw [esymmAlgHom,aeval_X]; rfl
    rw [he]
    refine ⟨(-1)^(j.val+1)*complete a (j.val+1),?_⟩
    change A _ = _
    rw [map_mul,h.eq A B,minusE,map_mul,map_pow,map_neg,map_one,map_pow,map_neg,map_one,
      ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem Inverse.span_eval (h : Inverse A B) (M : Submodule ℂ R)
    (hin : ∀ μ : YoungDiagram, ∀ hm : μ.colLen 0 ≤ a, μ.rowLen 0 ≤ d → A (schur hm) ∈ M)
    (p : Sym a) : A p ∈ M := by
  let N := M.comap A.toLinearMap
  let i := (symmetricSubalgebra (Fin a) ℂ).val.toLinearMap
  have hp : p.val ∈ N.map i := by
    refine span (d := d) (N.map i) ?_ ?_ p.val p.property
    · intro k hk g hg
      refine ⟨complete a k * (⟨g,hg⟩ : Sym a),?_,?_⟩
      case refine_2 => 
        change (complete a k).val * g = _
        rfl
      change A (complete a k * _) ∈ M
      rw [map_mul,h.vanish A B hk,zero_mul]
      exact M.zero_mem
    · intro μ hm hd
      exact ⟨schur hm,hin μ hm hd,rfl⟩
  obtain ⟨x,hx,he⟩ := hp
  have hxp : x = p := Subtype.ext he
  subst x
  exact hx

end Rect
end XXZ.Step42.Shape
