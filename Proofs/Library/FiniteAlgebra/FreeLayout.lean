import XXZ.PhaseThreeFreeGroup
import XXZ.PhaseThreeFreeEmbedded
import XXZ.Step37Blocks

/-! Step 60, free point §5, (9). Divide the rows and columns into
the signed groups of (2). The input at an embedding consists of
lists of spectral parameters, the labels of the columns, and the
individual first-order formula (5). The coefficient and the vanishing
of the earlier coefficients follow without a branch expansion. -/
noncomputable section
open Matrix Finset Polynomial NumberField Filter
namespace XXZ.Step60.Free
open Step33 Step34 Step37

variable {n c r : ℕ} {p : Pairing n} {K : Type} [Field K] [NumberField K]
variable {τ : K →+* ℂ} {s b t : Word n → List (𝓞 K)}
variable {F : FreeFrame p} {G : Fin r → Block n c}

abbrev SignedIndex (G : Fin r → Block n c) := Σ j, Fin (G j).a → Bool
abbrev TableIndex (G : Fin r → Block n c) := Σ j : SignedIndex G, Fin (G j.1).d

structure TestLayout (F : FreeFrame p) (τ : K →+* ℂ) (s b t : Word n → List (𝓞 K))
    (G : Fin r → Block n c) where
  data : ∀ j : SignedIndex G, TestGroup p (G j.1) j.2
  disjoint : Function.Injective fun j => (data j).label
  row : TableIndex G ≃ Word n
  col : TableIndex G ≃ Word n
  single : ∀ j i, ((s (row ⟨j,i⟩)).map (embedded τ)).Perm (List.ofFn (data j).z)
  pair : ∀ j i, ((b (row ⟨j,i⟩)).map (embedded τ)).Perm (List.ofFn (data j).y)
  selected : ∀ j i, ((t (row ⟨j,i⟩)).map (embedded τ)).Perm
    (((G j.1).I i).toList.map (data j).y)
  label : ∀ j i, singles p (F.σ (col ⟨j,i⟩)) = (data j).label
  slope : ∀ j i, (data j).HasSlope F (col ⟨j,i⟩) i

namespace TestLayout

variable (L : TestLayout F τ s b t G)

omit [NumberField K] in
include L in
theorem points (j : Word n) (x : 𝓞 K) (hx : x ∈ t j) :
    ∃ a, SpectralPoint p a (embedded τ x) := by
  obtain ⟨⟨g,i⟩,rfl⟩ := L.row.surjective j
  have he := (L.selected g i).mem_iff.mp (List.mem_map_of_mem (f := embedded τ) hx)
  obtain ⟨k,_,hk⟩ := List.mem_map.mp he
  rw [←hk]
  exact ⟨_,(L.data g).hy k⟩

omit [NumberField K] in
theorem blockDiagonal :
    Matrix.reindex L.row.symm L.col.symm (entryMatrix F τ s b t) =
      Matrix.blockDiagonal' (fun j : SignedIndex G => (G j.1).table j.2) := by
  apply Matrix.ext
  rintro ⟨j,i⟩ ⟨k,l⟩
  change F.entry (L.col ⟨k,l⟩) ((s (L.row ⟨j,i⟩)).map (embedded τ))
    ((b (L.row ⟨j,i⟩)).map (embedded τ)) ((t (L.row ⟨j,i⟩)).map (embedded τ)) = _
  rw [(L.data j).entry_eq _ i _ _ _ (L.single j i) (L.pair j i) (L.selected j i)]
  by_cases h : j = k
  · subst k
    rw [Matrix.blockDiagonal'_apply_eq]
    exact (L.data j).entry_table _ (L.label j l) i l (L.slope j l)
  have hz : (L.data j).base (F.σ (L.col ⟨k,l⟩)) = 0 := by
    by_contra hn
    exact h (L.disjoint (((L.data j).base_ne_iff _).mp hn |>.symm.trans (L.label k l)))
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,hz,zero_mul]

omit [NumberField K] in
include L in
theorem count : ∑ j, (G j).count = (2*n).choose n := by
  have e := Fintype.card_congr L.row
  rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _,
    Fintype.card_sigma,Fintype.sum_sigma] at e
  simpa only [Block.count,Fintype.card_fin,sum_const,card_univ,smul_eq_mul,
    mul_comm] using e

private theorem det_sq_reindex {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e f : α ≃ β) (M : Matrix α α ℂ) :
    (Matrix.reindex e f M).det^2 = M.det^2 := by
  have h (u : ℤˣ) : ((u:ℤ):ℂ)^2 = 1 := by
    exact_mod_cast (by rw [sq,Int.units_coe_mul_self] : (u:ℤ)^2 = 1)
  rw [Matrix.det_reindex,mul_pow,h,one_mul]

omit [NumberField K] in
include L in
theorem entry_det :
    (entryMatrix F τ s b t).det^2 = ∏ j, (G j).value := by
  rw [←det_sq_reindex L.row.symm L.col.symm,L.blockDiagonal,
    blk2_det_blockDiagonal',←prod_pow,Fintype.prod_sigma]
  rfl

include L in
theorem gram (hb : ∀ i, (t i).Sublist (b i)) :
    (∀ k < testOrder t, (testGram s b t).coeff k = 0) ∧
      τ ((testGram s b t).coeff (testOrder t)) = ∏ j, (G j).value := by
  rw [←L.entry_det]
  exact embedded_gram F τ s b t hb L.points

include L in
theorem tables (hb : ∀ i, (t i).Sublist (b i)) :
    Tables n c (τ ((testGram s b t).coeff (testOrder t))) :=
  ⟨r,G,L.count,(L.gram hb).2⟩

end TestLayout

/-- At the original embedding, use a family of monomials as in
`common_monomials`. This choice is unnecessary at the other embeddings. -/
def IndependentRows (G : Block n c) : Prop :=
  (∀ j, G.coeff j ≠ 0) ∧
  ∀ u v : Fin G.m → ℂ, (∀ j, v j ≠ 0) →
    (monomialTable (fun k j => u j + v j * G.ell k j) G.I).det ≠ 0

theorem layout_nonzero (L : TestLayout F τ s b t G) (hb : ∀ i, (t i).Sublist (b i))
    (hi : ∀ j, IndependentRows (G j)) :
    (testGram s b t).coeff (testOrder t) ≠ 0 := by
  have hdet (j) (u : Fin (G j).a → Bool) : ((G j).table u).det ≠ 0 :=
    (L.data ⟨j,u⟩).table_det_ne (fun i => ⟨_,L.label ⟨j,u⟩ i⟩) (hi j).1 (hi j).2
  intro e
  have hn : (∏ j, (G j).value) ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (hdet j u)
  exact hn (by rw [←(L.gram hb).2,e,map_zero])

/-- The unresolved first-order input. The same integral test lists
are used at every embedding. Unlike TestProducts this requires only
individual slope identities, label data and a monomial choice. -/
def FirstOrderData : Prop :=
  ∃ c : ℕ, ∀ᶠ n in atTop, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (s b t : Word n → List (𝓞 K)) (τ₀ : K →+* ℂ),
    (∀ i, (t i).Sublist (b i)) ∧
    ∀ τ : K →+* ℂ, ∃ (p : Pairing n) (F : FreeFrame p) (r : ℕ) (G : Fin r → Block n c),
      Nonempty (TestLayout F τ s b t G) ∧ (τ = τ₀ → ∀ j, IndependentRows (G j))

theorem FirstOrderData.testProducts (h : FirstOrderData) : TestProducts := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨K,_,_,s,b,t,τ₀,hb,hL⟩ := hn
  obtain ⟨p,F,r,G,⟨L⟩,hi⟩ := hL τ₀
  refine ⟨K,_,_,s,b,t,testOrder t,(L.gram hb).1,layout_nonzero L hb (hi rfl),?_⟩
  intro τ
  obtain ⟨p',F',r',G',⟨L'⟩,-⟩ := hL τ
  exact L'.tables hb

end XXZ.Step60.Free
