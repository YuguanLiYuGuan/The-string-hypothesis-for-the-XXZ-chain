import XXZ.PhaseThreeFreeData
section
-- PhaseThreeFreeConjugate

/-! Step 60, free point §6. Extend two embeddings of one number field
to an isomorphism of the two copies of ℂ. This is an application of the
construction in Mathlib.FieldTheory.IsAlgClosed.Classification
(`IsAlgClosed.equivOfTranscendenceBasis`), retaining its action on
the base field. Thus (7) and the determinants can be conjugated even
before proving algebraicity of the individual solutions. -/
noncomputable section
open Cardinal
open scoped Cardinal
namespace XXZ.Step60.Free

private theorem extend_aux (F K L : Type) [Field F] [Countable F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Field L] [Algebra F L] [IsAlgClosed L]
    (hu : ℵ₀ < #K) (he : #K = #L) :
    ∃ e : K ≃+* L, ∀ x, e (algebraMap F K x) = algebraMap F L x := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F L
  have hst : #s = #t := by
    rw [←IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
      (mk_le_aleph0 (α := F)) hu,he,
      IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
        (mk_le_aleph0 (α := F)) (he ▸ hu)]
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let r : MvPolynomial s F ≃ₐ[F] MvPolynomial t F :=
    AlgEquiv.ofAlgHom (MvPolynomial.rename e) (MvPolynomial.rename e.symm)
      (by ext;simp) (by ext;simp)
  let v := (hs.1.aevalEquiv.symm.trans r).trans ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L v.toRingEquiv,?_⟩
  intro x
  let A := Algebra.adjoin F (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin F (Set.range (Subtype.val : t → L))
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L v.toRingEquiv (algebraMap F A x)
  have h₀ : v.toRingEquiv (algebraMap F A x) = algebraMap F B x := v.commutes x
  rw [h₀] at h
  exact h

theorem extend_complex {K : Type} [Field K] [NumberField K] (τ₀ τ : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (τ₀ x) = τ x := by
  let : Countable K := Countable.of_moduleFinite (R := ℚ)
  exact @extend_aux K ℂ ℂ _ _ _ τ₀.toAlgebra _ _ τ.toAlgebra _
    (by rw [mk_complex]; exact aleph0_lt_continuum) rfl

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeConjugateRoots

/-! Step 60, free point §6. Permutation of the mode nodes at any
embedding. Enumerate the nontrivial roots by the two reciprocal
choices of the spectral parameter. -/
noncomputable section
namespace XXZ.Step60.Free
open Step33 Step34 Step34.Modes Step37
variable {n : ℕ} {a : Fin (2*n)} {z : ℂ} {p : Pairing n}

theorem SpectralPoint.inv (h : SpectralPoint p a z) : SpectralPoint p a z⁻¹ := by
  constructor
  · rw [inv_pow,h.root,inv_one]
  · have h' := h.ne
    field_simp
    linear_combination h.node_eq

def primitivePoint (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((2*(2*n+1) : ℕ) : ℂ))

theorem primitive_spec (n : ℕ) : IsPrimitiveRoot (primitivePoint n) (2*(2*n+1)) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem point_power (p : Pairing n) (a : Fin (2*n)) :
    primitivePoint n ^ number p a = point p a := by
  rw [primitivePoint,←Complex.exp_nat_mul,point]
  congr 1
  unfold phase
  push_cast
  have h : 2*(n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
  field_simp

private theorem first_half (p : Pairing n) (i : ℕ) (hi : 0 < i) (hi' : i < 2*n+1) :
    ∃ a, SpectralPoint p a (primitivePoint n ^ i) := by
  have e : ∃ a, number p a = i := by
    by_cases h : i ≤ n
    · refine ⟨p (⟨i-1,by omega⟩,true),?_⟩
      rw [pair_number_apply,index,ite_eq_left rfl]
      simp [Nat.sub_add_cancel hi]
    · refine ⟨p (⟨2*n-i,by omega⟩,false),?_⟩
      rw [pair_number_apply,index]
      simp
      omega
  obtain ⟨a,rfl⟩ := e
  exact ⟨a,by rw [point_power];exact point_spec p a⟩

theorem point_of_root (p : Pairing n) (h : z^(2*(2*n+1)) = 1) (hz : z^2 ≠ 1) :
    ∃ a, SpectralPoint p a z := by
  let : NeZero (2*(2*n+1)) := ⟨by omega⟩
  obtain ⟨i,hi,e⟩ := (primitive_spec n).eq_pow_of_pow_eq_one h
  have hz' : i ≠ 0 := by
    intro he
    apply hz
    simp [←e,he]
  have hm : i ≠ 2*n+1 := by
    intro he
    apply hz
    rw [←e,he,←pow_mul,Nat.mul_comm]
    exact (primitive_spec n).pow_eq_one
  rcases lt_or_gt_of_ne hm with hlt|hlt
  · rw [←e]
    exact first_half p i (by omega) hlt
  obtain ⟨a,ha⟩ := first_half p (2*(2*n+1)-i) (by omega) (by omega)
  have he : primitivePoint n ^ (2*(2*n+1)-i) * z = 1 := by
    rw [←e,←pow_add,Nat.sub_add_cancel hi.le]
    exact (primitive_spec n).pow_eq_one
  exact ⟨a,by rw [←inv_eq_of_mul_eq_one_right he];exact ha.inv⟩

theorem map_point (σ : ℂ ≃+* ℂ) (h : SpectralPoint p a z) :
    ∃ b, SpectralPoint p b (σ z) ∧ σ (signedNode p a) = signedNode p b := by
  obtain ⟨b,hb⟩ := point_of_root (z := σ z) p
    (by rw [←map_pow,h.root,map_one]) (by rw [←map_pow,←map_one σ];exact σ.injective.ne h.sq_ne)
  refine ⟨b,hb,?_⟩
  have e : σ (node p a : ℂ) = (node p b : ℂ) := by
    apply mul_right_cancel₀ hb.ne
    rw [←map_mul,←h.node_eq,map_add,map_one,map_pow,hb.node_eq]
  simp [signedNode,e,map_ofNat]

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeConjugateTables

/-! Step 60, free point §6. Conjugate the equality of determinants.
No conjugation of a real orthonormal basis is needed. Only the scalar
values in the bounded block (5), (8) enter this calculation. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

def moveNode (p : Pairing n) (σ : ℂ ≃+* ℂ) (a : Fin (2*n)) :=
  (map_point σ (point_spec p a)).choose

theorem move_spec (p : Pairing n) (σ : ℂ ≃+* ℂ) (a : Fin (2*n)) :
    σ (signedNode p a) = signedNode p (moveNode p σ a) :=
  (map_point σ (point_spec p a)).choose_spec.2

theorem move_point (σ : ℂ ≃+* ℂ) {a : Fin (2*n)} {z : ℂ} (h : SpectralPoint p a z) :
    SpectralPoint p (moveNode p σ a) (σ z) := by
  have h₀ := (map_point σ (point_spec p a)).choose_spec.1
  have h₁ : σ (node p a : ℂ) = (node p (moveNode p σ a) : ℂ) := by
    apply mul_right_cancel₀ h₀.ne
    rw [←map_mul,← (point_spec p a).node_eq,map_add,map_one,map_pow,h₀.node_eq]
    rfl
  exact ⟨by rw [←map_pow,h.root,map_one],
    by rw [←h₁,←map_mul,←h.node_eq,map_add,map_one,map_pow]⟩

private theorem pair_unique (σ : ℂ ≃+* ℂ) {a b : Fin (2*n)}
    (h : pairOf p (moveNode p σ a) = pairOf p (moveNode p σ b)) :
    pairOf p a = pairOf p b := by
  have he : signedNode p a ^ 2 = signedNode p b ^ 2 := by
    apply σ.injective
    rw [map_pow,map_pow,move_spec,move_spec,signedNode_sq,signedNode_sq,h]
  rw [signedNode_sq,signedNode_sq,Complex.ofReal_inj] at he
  by_contra h'
  have ht := secSq_sep _ _ h'
  rw [he,sub_self,abs_zero] at ht
  have hh := zero_lt_one.trans_le (height_ge_one n)
  exact (not_le.mpr (by positivity)) ht

private theorem map_signed (σ : ℂ ≃+* ℂ) (c : Bool) (x : ℂ) :
    σ (signed c x) = signed c (σ x) := by
  cases c <;> simp [signed]

namespace PairData
variable (D : PairData p) (σ : ℂ ≃+* ℂ)

abbrev conjugate : PairData p where
  a := D.a
  m := D.m
  d := D.d
  single j := moveNode p σ (D.single j)
  pair j := moveNode p σ (D.pair j)
  z i := σ (D.z i)
  y j := σ (D.y j)
  hz i := move_point σ (D.hz i)
  hy j := move_point σ (D.hy j)
  ell k j := σ (D.ell k j)
  partition := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [D.size]⟩
    intro i j h
    apply D.partition.injective
    apply pair_unique σ
    cases i <;> cases j <;> exact h
  eqn := by
    intro i j
    have he := congrArg σ (D.eqn i j)
    simpa only [map_mul,map_pow,map_sum,map_div₀,map_sub,move_spec] using he

private theorem shift_offset (s : Fin D.a → Bool) (j : Fin D.m) :
    σ (slopeOffset p (D.labelAt s) (D.pair j) (D.y j)) =
    slopeOffset p ((D.conjugate σ).labelAt s) ((D.conjugate σ).pair j)
      ((D.conjugate σ).y j) := by
  simp only [slopeOffset,map_add,map_inv₀,map_mul,map_div₀,map_one,map_pow,map_ofNat,
    map_sum,map_sub,map_neg,D.labelAt_node,(D.conjugate σ).labelAt_node,map_signed,move_spec]

private theorem shift_prod (s : Fin D.a → Bool) :
    σ (∏ j, D.vacuumAt s j) = (∏ j, (D.conjugate σ).vacuumAt s j) := by
  rw [D.vacuum_prod,(D.conjugate σ).vacuum_prod]
  simp only [singleValue,vacuumSlope,pointAt,map_prod,map_mul,map_div₀,map_add,map_one,
    map_sub,map_neg,map_pow,map_ofNat,map_natCast,map_signed]

private def asFunction (I : Fin D.d → Finset (Fin D.m)) (s : Fin D.a → Bool)
    (i k : Fin D.d) : ℂ :=
  rowFactor (fun j => signedNode p (D.single j)) (fun j => signedNode p (D.pair j)) (I i) s *
    ((∏ j, D.vacuumAt s j)^2 *
      ∏ j ∈ I i, (slopeOffset p (D.labelAt s) (D.pair j) (D.y j) + slopeCoeff (D.y j) * D.ell k j))

private theorem shift_entry (I : Fin D.d → Finset (Fin D.m)) (s : Fin D.a → Bool) (i k : Fin D.d) :
    σ (D.asFunction I s i k) = (D.conjugate σ).asFunction I s i k := by
  rw [asFunction,asFunction,map_mul,map_mul,map_pow,D.shift_prod]
  simp only [rowFactor,singleRatio,rowRatio,ratio,map_mul,map_pow,map_add,map_sub,
    map_div₀,map_signed,map_neg,D.shift_offset σ,map_prod,move_spec,slopeCoeff,map_ofNat,map_one]

private theorem shift_table (I : Fin D.d → Finset (Fin D.m)) (hi : Function.Injective I)
    (s : Fin D.a → Bool) :
    ((D.block I hi).table s).map σ = ((D.conjugate σ).block I hi).table s := by
  apply Matrix.ext
  intro i k
  exact D.shift_entry σ I s i k

theorem shift_value (I : Fin D.d → Finset (Fin D.m)) (hi : Function.Injective I) :
    σ (D.block I hi).value = ((D.conjugate σ).block I hi).value := by
  rw [Block.value,Block.value,map_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [map_pow,σ.map_det]
  exact congrArg (fun M => Matrix.det M ^ 2) (D.shift_table σ I hi s)

end PairData
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeTags

/-! Step 60, free point §5–6. Place the spectral parameters in the
integers of ℚ(exp(π i / (2n+1))). Choose the same subset of pairs as
in (8), in their order within the list of all the free pairs. -/
noncomputable section
open NumberField Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {K : Type} [Field K] [NumberField K]

def Represents (n : ℕ) (τ : K →+* ℂ) (f : ℂ → 𝓞 K) :=
  ∀ z : ℂ, z ^ (2*(2*n+1)) = 1 → embedded τ (f z) = z

theorem cyclotomic_data (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (τ : K →+* ℂ) (f : ℂ → 𝓞 K), Represents n τ f := by
  let K := IntermediateField.adjoin ℚ ({primitivePoint n} : Set ℂ)
  let : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact IsIntegral.of_pow (show 0 < 2*(2*n+1) by omega)
      (by rw [(primitive_spec n).pow_eq_one]; exact isIntegral_one)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let τ := K.val.toRingHom
  let : NeZero (2*(2*n+1)) := ⟨by omega⟩
  have hb (z : ℂ) (h : z ^ (2*(2*n+1)) = 1) : ∃ x : 𝓞 K, embedded τ x = z := by
    have hz : z ∈ K := by
      obtain ⟨i,_,he⟩ := (primitive_spec n).eq_pow_of_pow_eq_one h
      rw [←he]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i
    let y : K := ⟨z,hz⟩
    have hy : y ^ (2*(2*n+1)) = 1 := τ.injective (by rw [map_pow,map_one]; exact h)
    have hI : IsIntegral ℤ y := IsIntegral.of_pow (show 0 < 2*(2*n+1) by omega)
      (by rw [hy]; exact isIntegral_one)
    exact ⟨⟨y,hI⟩,rfl⟩
  classical
  exact ⟨K,inferInstance,inferInstance,τ,fun z => if hz : z ^ (2*(2*n+1)) = 1 then (hb z hz).choose else 0,
    fun z h => by simp only [dite_eq_left h]; exact (hb z h).choose_spec⟩

private theorem sublist_perm {m : ℕ} (s : Finset (Fin m)) :
    ∃ l : List (Fin m), l.Sublist (univ : Finset (Fin m)).toList ∧ l.Perm s.toList := by
  classical
  let u := (univ : Finset (Fin m)).toList
  refine ⟨u.filter (· ∈ s),List.filter_sublist,?_⟩
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) s.nodup_toList).mpr
  intro i
  simp

omit [NumberField K] in
private theorem list_tags {m : ℕ} (y : Fin m → ℂ) (I : Finset (Fin m)) (τ : K →+* ℂ)
    (f : ℂ → 𝓞 K) (hy : ∀ j, embedded τ (f (y j)) = y j) :
    ∃ b t : List (𝓞 K), t.Sublist b ∧
      (b.map (embedded τ)).Perm (List.ofFn y) ∧
      (t.map (embedded τ)).Perm (I.toList.map y) := by
  obtain ⟨l,hl,h⟩ := sublist_perm I
  let g := fun j => f (y j)
  have he : (embedded τ) ∘ g = y := funext hy
  refine ⟨univ.toList.map g,l.map g,hl.map _,?_,?_⟩
  · rw [List.map_map,he,List.ofFn_eq_map]
    exact (show (univ : Finset (Fin m)).toList.Perm (List.finRange m) from
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
        (by simp)).map _
  · rw [List.map_map,he]
    exact h.map _

namespace PairData

variable (D : PairData p)

def signs (s : Fin D.a → Bool) := univ.image (D.labelAt s)

def formula (s : Fin D.a → Bool) (k : Fin D.d) (j : Fin D.m) :=
  rowRatio (fun i => signedNode p (D.single i)) s (signedNode p (D.pair j)) *
    (slopeOffset p (D.labelAt s) (D.pair j) (D.y j) + slopeCoeff (D.y j) * D.ell k j)

omit [NumberField K] in
theorem tags (s : Fin D.a → Bool) (I : Finset (Fin D.m))
    {τ : K →+* ℂ} {f : ℂ → 𝓞 K} (hf : Represents n τ f) :
    ∃ u b t : List (𝓞 K), t.Sublist b ∧
      (u.map (embedded τ)).Perm (List.ofFn (D.pointAt s)) ∧
      (b.map (embedded τ)).Perm (List.ofFn D.y) ∧
      (t.map (embedded τ)).Perm (I.toList.map D.y) := by
  obtain ⟨b,t,hb,he,ht⟩ := list_tags D.y I τ f (fun j => hf _ (D.hy j).root)
  refine ⟨List.ofFn (fun j => f (D.pointAt s j)),b,t,hb,?_,he,ht⟩
  rw [List.map_ofFn,show (embedded τ) ∘ (fun j => f (D.pointAt s j)) = D.pointAt s from
    funext fun j => hf _ (D.pointAt_spec s j).root]

end PairData
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeFamily

/-! Step 60, free point §§5–6. Only one orthogonal frame over the
original real point is used. After forming the determinant at its
original embedding, conjugate the scalar product of blocks. No slope
data at other embeddings are required. -/
noncomputable section
open NumberField Filter
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n r : ℕ} {p : Pairing n} {F : FreeFrame p}

abbrev Signs (D : Fin r → PairData p) := Σ j, Fin (D j).a → Bool
abbrev Lines (D : Fin r → PairData p) := Σ g : Signs D, Fin (D g.1).d

structure Family (F : FreeFrame p) (D : Fin r → PairData p) where
  distinct : ∀ j, Function.Injective (D j).ell
  disjoint : Function.Injective fun g : Signs D => (D g.1).signs g.2
  col : Lines D ≃ Word n
  label : ∀ g i, singles p (F.σ (col ⟨g,i⟩)) = (D g.1).signs g.2
  slope : ∀ g i j, F.linear (col ⟨g,i⟩) ((D g.1).y j) = (D g.1).formula g.2 i j

def TestsAt (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (s b t : Word n → List (𝓞 K)) (k : ℕ),
    (∀ j < k, (testGram s b t).coeff j = 0) ∧ (testGram s b t).coeff k ≠ 0 ∧
    ∀ σ : K →+* ℂ, Tables n 9 (σ ((testGram s b t).coeff k))

theorem testProducts_of_eventually (h : ∀ᶠ n in atTop, TestsAt n) : TestProducts := ⟨9,h⟩

namespace Family
variable {D : Fin r → PairData p} (H : Family F D)

include H in
theorem lists {K : Type} [Field K] {τ : K →+* ℂ} {f : ℂ → 𝓞 K}
    (hf : Represents n τ f)
    (I : ∀ j, Fin (D j).d → Finset (Fin (D j).m)) (hi : ∀ j, Function.Injective (I j)) :
    ∃ s b t : Word n → List (𝓞 K), (∀ i, (t i).Sublist (b i)) ∧
      Nonempty (TestLayout F τ s b t (fun j => (D j).block (I j) (hi j))) := by
  choose S B T hu hs hb ht using fun x : Lines D =>
    (D x.1.1).tags x.1.2 (I x.1.1 x.2) hf
  refine ⟨S ∘ H.col.symm,B ∘ H.col.symm,T ∘ H.col.symm,fun i => hu _,
    ⟨⟨fun j => (D j.1).group (I j.1) (hi j.1) j.2, H.disjoint,H.col,H.col,
      ?_,?_,?_,H.label,H.slope⟩⟩⟩
  · intro j i
    simp only [Function.comp_apply]
    erw [H.col.symm_apply_apply]
    exact hs ⟨j,i⟩
  · intro j i
    simp only [Function.comp_apply]
    erw [H.col.symm_apply_apply]
    exact hb ⟨j,i⟩
  · intro j i
    simp only [Function.comp_apply]
    erw [H.col.symm_apply_apply]
    exact ht ⟨j,i⟩

private theorem block_count (D : PairData p) (I : Fin D.d → Finset (Fin D.m))
    (hi : Function.Injective I) :
    (D.block I hi).count = D.d * Fintype.card (Fin D.a → Bool) := rfl

private theorem from_layout {K : Type} [Field K] [NumberField K] {τ : K →+* ℂ}
    {s b t : Word n → List (𝓞 K)} (hb : ∀ i, (t i).Sublist (b i))
    (I : ∀ j, Fin (D j).d → Finset (Fin (D j).m)) (hi : ∀ j, Function.Injective (I j))
    (hmon : ∀ j, IndependentRows ((D j).block (I j) (hi j)))
    (L : TestLayout F τ s b t (fun j => (D j).block (I j) (hi j))) : TestsAt n := by
  have he := L.gram hb
  have hn := layout_nonzero L hb hmon
  refine ⟨K,inferInstance,inferInstance,s,b,t,testOrder t,he.1,hn,?_⟩
  intro τ'
  obtain ⟨σ,hσ⟩ := extend_complex τ τ'
  refine ⟨r,fun j => ((D j).conjugate σ).block (I j) (hi j),?_,?_⟩
  · have eq (j) : (((D j).conjugate σ).block (I j) (hi j)).count =
        ((D j).block (I j) (hi j)).count := by
      rw [block_count,block_count]
    simp only [eq]
    exact L.count
  · rw [←hσ,he.2,map_prod]
    exact Finset.prod_congr rfl fun j _ => (D j).shift_value σ (I j) (hi j)

include H in
theorem tests : TestsAt n := by
  obtain ⟨K,_,_,τ,f,hf⟩ := cyclotomic_data n
  choose I hi hmon using fun j => (D j).independent (H.distinct j)
  obtain ⟨s,b,t,hb,⟨L⟩⟩ := H.lists hf I hi
  exact from_layout hb I hi hmon L

end Family
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeShapes

/-! Step 60, free point §1. Enumerate the signs outside a fixed
set B of free pairs. The construction of a word is the filling
argument of Step37Pairs with an arbitrary new sign on each single. -/
noncomputable section
open Finset
namespace XXZ.Step60.Free.Shapes
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {B : Finset (Fin n)}
variable {w : Word n}

def outside (B : Finset (Fin n)) := Bᶜ.orderEmbOfFin rfl
def inside (B : Finset (Fin n)) := B.orderEmbOfFin rfl

abbrev Choice (B : Finset (Fin n)) := Fin Bᶜ.card → Bool

def label (p : Pairing n) (s : Choice B) (i : Fin Bᶜ.card) :=
  p (outside B i,s i)

def pattern (p : Pairing n) (s : Choice B) := univ.image (label p s)

theorem label_pair (p : Pairing n) (s : Choice B) (i) :
    pairOf p (label p s i) = outside B i := pair_pairOf_apply _ _ _

theorem label_injective (p : Pairing n) (s : Choice B) :
    Function.Injective (label p s) :=
  fun _ _ e => (outside B).injective (Prod.mk.inj (p.injective e)).1

theorem pattern_inj (p : Pairing n) (B : Finset (Fin n)) :
    Function.Injective (fun s : Choice B => pattern p s) := by
  intro s t e
  change pattern p s = pattern p t at e
  funext i
  have h : label p s i ∈ pattern p t := e ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  have q := Prod.mk.inj (p.injective hj)
  obtain rfl := (outside B).injective q.1
  exact q.2.symm

theorem outside_mem (B : Finset (Fin n)) (i) : outside B i ∉ B :=
  mem_compl.mp (orderEmbOfFin_mem _ _ i)

theorem inside_mem (B : Finset (Fin n)) (i) : inside B i ∈ B :=
  orderEmbOfFin_mem _ _ i

theorem inside_all (B : Finset (Fin n)) : univ.image (inside B) = B :=
  image_orderEmbOfFin_univ B rfl

theorem outside_all (B : Finset (Fin n)) : univ.image (outside B) = Bᶜ :=
  image_orderEmbOfFin_univ Bᶜ rfl

theorem occupied_outside (s : Choice B) {a : Fin (2*n)} (h : a ∈ pattern p s) :
    pairOf p a ∉ B := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rw [label_pair]
  exact outside_mem _ _

theorem partner_not (s : Choice B) {a : Fin (2*n)} (ha : a ∈ pattern p s) :
    partner p a ∉ pattern p s := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  intro h
  obtain ⟨j,_,he⟩ := mem_image.mp h
  have e := congrArg (pairOf p) he
  rw [label_pair,pair_pairOf_partner,label_pair] at e
  obtain rfl := (outside B).injective e
  exact partner_ne p _ he.symm

theorem outside_eq (s : Choice B) (h : singles p w = pattern p s) :
    freePairs p w = B := by
  apply Finset.ext
  intro j
  constructor
  · intro hj
    by_contra hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((outside_all B).symm ▸ mem_compl.mpr hn :
      j ∈ univ.image (outside B))
    have hx : label p s i ∈ singles p w := by rw [h];exact mem_image_of_mem _ (mem_univ _)
    exact pair_pairOf_singles p w hx (by rw [label_pair];exact hj)
  · intro hj
    rw [pair_mem_freePairs_iff,h]
    exact ⟨fun he => occupied_outside s he (by rw [pair_pairOf_apply];exact hj),
      fun he => occupied_outside s he (by rw [pair_pairOf_apply];exact hj)⟩

theorem exists_signs (h : freePairs p w = B) :
    ∃ s : Choice B, singles p w = pattern p s := by
  have he (i : Fin Bᶜ.card) : ∃ c, p (outside B i,c) ∈ singles p w := by
    have hx : outside B i ∉ freePairs p w := by rw [h];exact outside_mem _ _
    rw [pair_mem_freePairs_iff] at hx
    by_cases hi : p (outside B i,true) ∈ singles p w
    · exact ⟨true,hi⟩
    exact ⟨false,Classical.byContradiction fun hf => hx ⟨hi,hf⟩⟩
  choose s hs using he
  refine ⟨s,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hs i
  · rw [pattern,card_image_of_injective _ (label_injective p s),card_univ,
      Fintype.card_fin,card_compl,Fintype.card_fin,←h]
    have := pair_card_singles_add_freePairs p w
    omega

theorem realize (h : freePairs p w = B) (s : Choice B) :
    ∃ v : Word n, singles p v = pattern p s := by
  let A := univ.filter fun a => a ∈ pattern p s ∨ pairOf p a ∈ doubles p w
  have hm (a) : a ∈ A ↔ a ∈ pattern p s ∨ pairOf p a ∈ doubles p w := by simp [A]
  have hs : A.filter (fun a => partner p a ∉ A) = pattern p s := by
    ext a
    rw [mem_filter,hm,hm,pair_pairOf_partner]
    constructor
    · rintro ⟨ha,hb⟩
      exact ha.resolve_right (fun he => hb (Or.inr he))
    · intro ha
      exact ⟨Or.inl ha,fun he => Or.elim he (partner_not s ha)
        (fun hd => occupied_outside s ha (h ▸ doubles_subset_freePairs p w hd))⟩
  have hd : (univ.filter fun i => p (i,true) ∈ A ∧ p (i,false) ∈ A) = doubles p w := by
    ext i
    rw [mem_filter,hm,hm,pair_pairOf_apply,pair_pairOf_apply]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      by_contra hi
      have h' := partner_not s (h₁.resolve_right hi)
      rw [partner_true] at h'
      exact h' (h₂.resolve_right hi)
    · exact fun hi => ⟨mem_univ _,Or.inr hi,Or.inr hi⟩
  have hA : A.card = n := by
    rw [pair_card_set p,hs,hd,pattern,card_image_of_injective _ (label_injective p s),
      card_univ,Fintype.card_fin,card_compl,Fintype.card_fin,←h,card_freePairs]
    have := card_decomp p w
    omega
  exact ⟨⟨A,hA⟩,hs⟩

end XXZ.Step60.Free.Shapes
end
end
section
-- PhaseThreeFreeRecovered

/-! Step 60, free point §§3–4. Recover candidate numbers ℓ from
the actual compressed derivatives using the affine formula (5).
All factors divided out here are nonzero at the relevant nodes.
The conditions still to be verified are stated on these scalars. -/
noncomputable section
open Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Shapes

variable {n : ℕ} {p : Pairing n}

def mode (p : Pairing n) (j : Fin n) := p (j,true)
def sample (p : Pairing n) (j : Fin n) := point p (mode p j)
def squared (p : Pairing n) (j : Fin n) := signedNode p (mode p j) ^ 2

namespace FreeFrame

variable (F : FreeFrame p)

def singleSet (i : Word n) := singles p (F.σ i)
def freeSet (i : Word n) := freePairs p (F.σ i)

def prefactor (i : Word n) (j : Fin n) :=
  ∏ k ∈ F.singleSet i, ratio (signedNode p k) (signedNode p (mode p j))

def shift (i : Word n) (j : Fin n) :=
  (sample p j)⁻¹ + 4/(1 + sample p j^2) *
    ∑ k ∈ F.singleSet i, (-signedNode p (mode p j) - signedNode p k)⁻¹

def recovered (i : Word n) (j : Fin n) :=
  (F.linear i (sample p j) / F.prefactor i j - F.shift i j) / slopeCoeff (sample p j)

theorem prefactor_ne (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) :
    F.prefactor i j ≠ 0 := by
  obtain ⟨ha,hb⟩ := (pair_mem_freePairs_iff p (F.σ i) j).mp hj
  exact (point_spec p (mode p j)).ratios_ne ha (by rw [mode,partner_true];exact hb)

theorem recover (i : Word n) (j : Fin n) (hj : j ∈ F.freeSet i) :
    F.linear i (sample p j) =
      F.prefactor i j * (F.shift i j + slopeCoeff (sample p j) * F.recovered i j) := by
  have h : slopeCoeff (sample p j) ≠ 0 := (point_spec p (mode p j)).slopeCoeff_ne
  rw [recovered,mul_div_cancel₀ _ h,add_sub_cancel,mul_div_cancel₀ _ (F.prefactor_ne i j hj)]

/-- Three assertions about finite matrices at the homogeneous free
point. The vectors are computed directly from the columns of F. -/
structure Regular : Prop where
  equation : ∀ i, ∀ j ∈ F.freeSet i, squared p j * F.recovered i j ^ 2 =
    ∑ k ∈ (F.freeSet i).erase j, (squared p j * F.recovered i j -
      squared p k * F.recovered i k) / (squared p j - squared p k)
  separates : ∀ i k, F.singleSet i = F.singleSet k →
    (∀ j ∈ F.freeSet i, F.recovered i j = F.recovered k j) → i = k
  signs : ∀ i k, F.freeSet i = F.freeSet k →
    ∃ u, F.singleSet u = F.singleSet k ∧
      ∀ j ∈ F.freeSet i, F.recovered i j = F.recovered u j

variable (B : Finset (Fin n))

def values (i : Word n) (j : Fin B.card) := F.recovered i (inside B j)
def valueSet := (univ.filter (fun i => F.freeSet i = B)).image (F.values B)
def d := (F.valueSet B).card
def enumerate : Fin (F.d B) ≃ ↥(F.valueSet B) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def ell (k : Fin (F.d B)) : Fin B.card → ℂ := (F.enumerate B k).val

theorem ell_inj : Function.Injective (F.ell B) :=
  fun _ _ h => (F.enumerate B).injective (Subtype.ext h)

theorem ell_iff (v : Fin B.card → ℂ) :
    v ∈ F.valueSet B ↔ ∃ i, F.freeSet i = B ∧ F.values B i = v := by
  simp [valueSet]

theorem ell_solution (h : F.Regular) (k : Fin (F.d B)) :
    SlopeEquations (fun j => squared p (inside B j)) (F.ell B k) := by
  have h₀ : F.ell B k ∈ F.valueSet B := (F.enumerate B k).property
  obtain ⟨i,hi,he⟩ := (F.ell_iff B _).mp h₀
  rw [←he]
  intro j
  have hx := h.equation i (inside B j) (by rw [hi];exact inside_mem B j)
  have he' : B.erase (inside B j) = (univ.erase j).image (inside B) := by
    rw [Finset.image_erase (inside B).injective,inside_all]
  rw [hi,he',Finset.sum_image (inside B).injective.injOn] at hx
  exact hx

theorem same (h : F.Regular) (i k : Word n)
    (hi : F.freeSet i = B) (hs : F.singleSet i = F.singleSet k)
    (he : F.values B i = F.values B k) : i = k := by
  apply h.separates i k hs
  intro j hj
  rw [hi,←inside_all B] at hj
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  exact congrFun he l

theorem fill (h : F.Regular) (hB : ∃ w, freePairs p w = B)
    (s : Choice B) (k : Fin (F.d B)) :
    ∃ i, F.singleSet i = pattern p s ∧ F.values B i = F.ell B k := by
  obtain ⟨w,hw⟩ := hB
  obtain ⟨v,hv⟩ := realize hw s
  have hv' : F.singleSet (F.σ.symm v) = pattern p s := by
    rw [singleSet,F.σ.apply_symm_apply,hv]
  have hv'' : F.freeSet (F.σ.symm v) = B := by
    exact outside_eq s hv'
  have he : F.ell B k ∈ F.valueSet B := (F.enumerate B k).property
  obtain ⟨i,hi,he'⟩ := (F.ell_iff B _).mp he
  obtain ⟨u,hu,hu'⟩ := h.signs i _ (hi.trans hv''.symm)
  refine ⟨u,hu.trans hv',?_⟩
  rw [←he']
  exact funext fun j => (hu' _ (by rw [hi];exact inside_mem _ _)).symm

end FreeFrame
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeAssemble

/-! Step 60, free point §§1,4–6. Assemble all signed groups of the
actual Slater words. Instead of postulating permutations of the
columns, derive them from the separation and sign conditions. -/
noncomputable section
open Finset Filter
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Shapes
variable {n : ℕ} {p : Pairing n}

namespace FreeFrame
variable (F : FreeFrame p) (h : F.Regular) (B : Finset (Fin n))

private theorem partition (p : Pairing n) (B : Finset (Fin n)) :
    Function.Bijective (fun i => pairOf p (Sum.elim
      (fun j => mode p (outside B j)) (fun j => mode p (inside B j)) i)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro (i|i) (j|j) e <;> simp only [Sum.elim_inl,Sum.elim_inr,mode,pair_pairOf_apply] at e
    · exact congrArg Sum.inl ((outside B).injective e)
    · exact (outside_mem B i (e.symm ▸ inside_mem B j)).elim
    · exact (outside_mem B j (e ▸ inside_mem B i)).elim
    · exact congrArg Sum.inr ((inside B).injective e)
  · have hc : B.card ≤ n := by simpa using card_le_univ B
    simp [card_compl,Nat.sub_add_cancel hc]

abbrev groupData : PairData p where
  a := Bᶜ.card
  m := B.card
  d := F.d B
  single i := mode p (outside B i)
  pair j := mode p (inside B j)
  partition := partition p B
  z i := sample p (outside B i)
  y j := sample p (inside B j)
  hz _ := point_spec _ _
  hy _ := point_spec _ _
  ell := F.ell B
  eqn := F.ell_solution B h

theorem label_eq (s : Choice B) : (F.groupData h B).labelAt s = label p s := by
  funext i
  change (if s i then mode p (outside B i) else partner p (mode p (outside B i))) =
    p (outside B i,s i)
  cases e : s i <;> simp [mode,partner_true]

theorem signs_eq (s : Choice B) : (F.groupData h B).signs s = pattern p s := by
  rw [PairData.signs,F.label_eq,pattern]

theorem linear_eq (s : Choice B) (k : Fin (F.d B)) (i : Word n)
    (hs : F.singleSet i = pattern p s) (he : F.values B i = F.ell B k) (j : Fin B.card) :
    F.linear i (sample p (inside B j)) = (F.groupData h B).formula s k j := by
  have hf : F.freeSet i = B := outside_eq s hs
  have hj : inside B j ∈ F.freeSet i := by rw [hf]; exact inside_mem _ _
  have he' : F.recovered i (inside B j) = F.ell B k j := congrFun he j
  have hr (r) : signedNode p (label p s r) =
      signed (s r) (signedNode p (mode p (outside B r))) := by
    rw [←F.label_eq h B s]
    exact (F.groupData h B).labelAt_node s r
  rw [F.recover i _ hj,he',PairData.formula,F.label_eq]
  unfold prefactor shift
  rw [hs,pattern,prod_image (label_injective p s).injOn,sum_image (label_injective p s).injOn]
  simp only [slopeOffset,rowRatio,hr]

private def allSets (p : Pairing n) := univ.image (freePairs p)
private def freeIndex (p : Pairing n) : Fin (allSets p).card ≃ ↥(allSets p) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

abbrev collection (j : Fin (allSets p).card) := F.groupData h (freeIndex p j).val

private theorem exists_word (j : Fin (allSets p).card) :
    ∃ w, freePairs p w = (freeIndex p j).val := by
  obtain ⟨w,_,he⟩ := mem_image.mp (freeIndex p j).property
  exact ⟨w,he⟩

private theorem distinct_pattern :
    Function.Injective (fun g : Signs (F.collection h) =>
      (F.collection h g.1).signs g.2) := by
  rintro ⟨j,s⟩ ⟨k,t⟩ e
  change (F.groupData h (freeIndex p j).val).signs s =
    (F.groupData h (freeIndex p k).val).signs t at e
  rw [F.signs_eq,F.signs_eq] at e
  have he : j = k := by
    obtain ⟨w,hw⟩ := exists_word j
    obtain ⟨v,hv⟩ := realize hw s
    exact (freeIndex p).injective (Subtype.ext
      ((outside_eq s hv).symm.trans (outside_eq t (hv.trans e))))
  subst k
  have eq := pattern_inj p (freeIndex p j).val e
  subst t
  rfl

include h in
theorem family : Nonempty (Family F (F.collection h)) := by
  have hh (x : Lines (F.collection h)) :
      ∃ i, F.singleSet i = pattern p (B := (freeIndex p x.1.1).val) x.1.2 ∧
        F.values (freeIndex p x.1.1).val i = F.ell (freeIndex p x.1.1).val x.2 :=
    F.fill _ h (exists_word _) _ _
  choose col hcol hell using hh
  have label_col (x : Lines (F.collection h)) :
      F.singleSet (col x) = (F.collection h x.1.1).signs x.1.2 := by
    unfold collection
    rw [F.signs_eq]
    exact hcol x
  have hi : Function.Injective col := by
    rintro ⟨g,i⟩ ⟨k,j⟩ e
    have he : g = k := F.distinct_pattern h
      ((label_col ⟨g,i⟩).symm.trans ((congrArg F.singleSet e).trans (label_col ⟨k,j⟩)))
    subst k
    have eq : i = j := F.ell_inj (freeIndex p g.1).val
      ((hell ⟨g,i⟩).symm.trans ((congrArg (F.values _) e).trans (hell ⟨g,j⟩)))
    subst j
    rfl
  have hs : Function.Surjective col := by
    intro i
    have hm : F.freeSet i ∈ allSets p := mem_image_of_mem _ (mem_univ (F.σ i))
    obtain ⟨j,hj⟩ := (freeIndex p).surjective ⟨_,hm⟩
    have hf : F.freeSet i = (freeIndex p j).val := (congrArg Subtype.val hj).symm
    obtain ⟨s,hs⟩ := exists_signs (p := p) (w := F.σ i) hf
    have hx : F.values (freeIndex p j).val i ∈ F.valueSet (freeIndex p j).val :=
      (F.ell_iff _ _).mpr ⟨i,hf,rfl⟩
    obtain ⟨k,hk⟩ := (F.enumerate (freeIndex p j).val).surjective ⟨_,hx⟩
    let x : Lines (F.collection h) := ⟨⟨j,s⟩,k⟩
    refine ⟨x,(F.same _ h i (col x) hf (hs.trans (hcol x).symm) ?_).symm⟩
    exact (congrArg Subtype.val hk).symm.trans (hell x).symm
  refine ⟨⟨fun j => F.ell_inj _, F.distinct_pattern h,Equiv.ofBijective col ⟨hi,hs⟩,
    fun g i => label_col ⟨g,i⟩,?_⟩⟩
  intro g i j
  exact F.linear_eq h _ _ _ _ (hcol ⟨g,i⟩) (hell ⟨g,i⟩) j

include h in
theorem tests : TestsAt n := F.family h |>.some.tests

end FreeFrame

def RegularAt (n : ℕ) := ∃ (p : Pairing n) (F : FreeFrame p), F.Regular

theorem regular_testProducts (h : ∀ᶠ n in atTop, RegularAt n) : TestProducts := by
  apply testProducts_of_eventually
  filter_upwards [h] with n hn
  obtain ⟨p,F,hF⟩ := hn
  exact F.tests hF

end XXZ.Step60.Free
end
end
