import XXZ.PhaseThreeRadiusOpen
import XXZ.PhaseThreePrimitiveTable
import XXZ.PhaseThreeNearJoukowski

/-! Step 28 real §6, equation (8), on the full saturated order in X=2Δ.
Interpolate rank-one projections inside the actual specialized algebra.
The trace determinant in this family is one, so any specialized order
basis has nonvanishing trace determinant. -/
noncomputable section
open Polynomial Matrix Complex
open scoped Classical
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison

variable {n : ℕ} {x : ℂ}

/-- The span inclusion in FcRank.fc_specialization_le, for an arbitrary
order basis indexed by the words. -/
theorem specialized_span (b : OrderBasis n) (x : ℂ) :
    (fcAlgebra n x).toSubmodule ≤ Submodule.span ℂ (Set.range fun i =>
      (b i).val.map (eval₂RingHom (algebraMap ℚ ℂ) x)) := by
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  let f := fun i => (b i).val.map φ
  let V := Submodule.span ℂ (Set.range f)
  have hall (a : order n) : a.val.map φ ∈ V := by
    have h : a.val.map φ = ∑ i, φ (b.repr a i) • f i := by
      have he := congrArg (order n).subtype (b.sum_repr a)
      rw [map_sum] at he
      ext i j
      have h := congrArg (fun m => φ (m i j)) he
      simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, f]
      exact h.symm
    rw [h]
    exact Submodule.sum_mem _ (fun i _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
  have hone : (1 : Matrix (Word n) (Word n) ℂ) ∈ V := by
    simpa using hall ⟨1,one_mem_orderOf (jointAlgebra n)⟩
  have hmul : ∀ {a b}, a ∈ V → b ∈ V → a*b ∈ V := by
    intro a b' ha hb
    refine Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ V) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      unfold f
      rw [← Matrix.map_mul]
      exact hall ⟨_,mul_mem_orderOf (jointAlgebra n) (b i).property (b j).property⟩
    · intros; simp
    · intros; simp
    · intro a b c _ _ _ h k; rw [add_mul]; exact V.add_mem h k
    · intro a b c _ _ _ h k; rw [mul_add]; exact V.add_mem h k
    · intro r a b _ _ h; rw [smul_mul_assoc]; exact V.smul_mem _ h
    · intro r a b _ _ h; rw [mul_smul_comm]; exact V.smul_mem _ h
  have hmem : (fcAlgebra n x).toSubmodule ≤ V := by
    intro a ha
    change a ∈ Algebra.adjoin ℂ _ at ha
    induction ha using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨j,rfl⟩ := h
      exact hall ⟨_,transferCoeff_mem_order n j⟩
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem r hone
    | add _ _ _ _ h k => exact V.add_mem h k
    | mul _ _ _ _ h k => exact hmul h k
  exact hmem

theorem gram_ne {B : Word n → Sq n ℂ} (hB : ∀ i, B i ∈ fcAlgebra n x)
    (hg : traceGram B ≠ 0) : (polyC (xxzPoly n)).eval x ≠ 0 := by
  let b := rb_basis n (fullRank_all n)
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  let V (i : Word n) := (b i).val.map φ
  choose c hc using fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (specialized_span b x (hB i))
  rw [grm_traceGram_transition V B (Matrix.of fun i j => c j i) (fun j => (hc j).symm)] at hg
  have h := right_ne_zero_of_mul hg
  unfold V at h
  rw [grm_traceGram_map] at h
  change φ (orderGram b) ≠ 0 at h
  obtain ⟨r,_,hr⟩ := orderGram_multiple b
  rw [hr,map_mul] at h
  have hp := right_ne_zero_of_mul h
  change Polynomial.eval₂ (algebraMap ℚ ℂ) x ((xxzPoly n).map (Int.castRingHom ℚ)) ≠ 0 at hp
  rwa [← eval_map,Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _] at hp

/-- Distinct joint characters on a full set of vectors give
rank-one projections in the coefficient algebra. -/
theorem projectors_of_joint {κ : Type} (B : κ → Sq n ℂ) (hB : ∀ j, B j ∈ fcAlgebra n x)
    (r : Word n → Word n → ℂ) (b : Word n → κ → ℂ)
    (hr : ∀ i, r i ≠ 0) (hb : Function.Injective b)
    (he : ∀ i j, (B j) *ᵥ r i = b i j • r i) :
    ∃ p : Word n → fcAlgebra n x,
      (∀ i j, (p i).val *ᵥ r j = if i = j then r j else 0) ∧
      ∀ i, Module.finrank ℂ (LinearMap.range (p i).val.toLin') = 1 := by
  choose p hp using fc_interpolate _ B hB r b hb he
  refine ⟨p,hp,fun i => ?_⟩
  have hs := (fc_joint_basis B r b hr hb he).ge
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs (by simp)
  let v := Module.Basis.mk hi hs
  have h : LinearMap.range (p i).val.toLin' = Submodule.span ℂ {r i} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · rintro _ ⟨w,rfl⟩
      change ((p i).val *ᵥ w) ∈ _
      rw [← v.sum_repr w,mulVec_sum]
      apply Submodule.sum_mem
      intro j _
      rw [mulVec_smul]
      apply Submodule.smul_mem
      simp only [v,Module.Basis.coe_mk,hp]
      split
      · subst j
        exact Submodule.subset_span (Set.mem_singleton _)
      · exact Submodule.zero_mem _
    · exact ⟨r i,show (p i).val *ᵥ r i = r i by rw [hp,ite_eq_left rfl]⟩
  rw [h,finrank_span_singleton (hr i)]

theorem eval_ne_of_joint {κ : Type} (B : κ → Sq n ℂ) (hB : ∀ j, B j ∈ fcAlgebra n x)
    (r : Word n → Word n → ℂ) (b : Word n → κ → ℂ)
    (hr : ∀ i, r i ≠ 0) (hb : Function.Injective b)
    (he : ∀ i j, (B j) *ᵥ r i = b i j • r i) :
    (polyC (xxzPoly n)).eval x ≠ 0 := by
  obtain ⟨p,hp,_⟩ := projectors_of_joint B hB r b hr hb he
  have hs := (fc_joint_basis B r b hr hb he).ge
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs (by simp)
  let v := Module.Basis.mk hi hs
  apply gram_ne (B := fun i => (p i).val) (fun i => (p i).property)
  rw [gram_basis _ v 1,Matrix.det_one,one_pow]
  · exact one_ne_zero
  · intro i j
    simp only [v,Module.Basis.coe_mk,hp,Matrix.one_apply,ite_smul,one_smul,zero_smul]

theorem eval_ne_of_lines {η : ℂ} (sm : ‖exp (-η)‖ < 1)
    (Q : Word n → ℂ[X]) (hi : Function.Injective Q)
    (hl : ∀ i, PhysicalLine n η (Q i)) :
    (polyC (xxzPoly n)).eval (2*cosh η) ≠ 0 := by
  choose v τ hv ht hm hd ho he using hl
  apply eval_ne_of_joint (value n η) (value_mem n sm) v (fun i y => (Q i).eval y) hv _ he
  intro i j eq
  exact hi (Polynomial.funext (congrFun eq))

/-- At the target all physical polynomials occur with algebraic multiplicity one.
There is no assumption that the Baxter characteristic splits. -/
theorem roots_of_lines {η : ℂ} (Q : Word n → ℂ[X]) (hi : Function.Injective Q)
    (hl : ∀ i, PhysicalLine n η (Q i)) :
    (baxter n η).charpoly.roots = (Finset.univ : Finset (Word n)).val.map Q := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Multiset.Nodup.map hi Finset.univ.nodup)).mpr
    intro A h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    exact member (hl i)
  · simpa [Matrix.charpoly_natDegree_eq_dim] using card_roots' (baxter n η).charpoly

theorem count_one_of_lines {η : ℂ} (Q : Word n → ℂ[X]) (hi : Function.Injective Q)
    (hl : ∀ i, PhysicalLine n η (Q i)) {P : ℂ[X]} (line : PhysicalLine n η P) :
    (baxter n η).charpoly.roots.count P = 1 := by
  apply Multiset.count_eq_one_of_mem _ (member line)
  rw [roots_of_lines Q hi hl]
  exact Multiset.Nodup.map hi Finset.univ.nodup

theorem Numbered.eval_ne {Δ : ℂ} (h : Numbered n Δ) :
    (polyC (xxzPoly n)).eval (2*Δ) ≠ 0 := by
  obtain ⟨b,rfl,sm,Q,hi,hl⟩ := h.distinct
  exact eval_ne_of_lines sm Q hi hl

/-- Alternative input, extracted from StepEleven.numbered by using
SmoothContour.local_number and forgetting regularity of the energy spectrum. -/
theorem radiusBound_of_numbered
    (h : ∀ {n : ℕ}, 0 < n → ∀ {Δ : ℂ}, coarseRadius ≤ ‖Δ‖ → Numbered n Δ) :
    RadiusBound := by
  intro n hn x hx
  by_contra! bad
  have he := (h (n := n) (by omega) bad.le).eval_ne
  rw [show (2:ℂ) * (x/2) = x by ring] at he
  exact he (isRoot_of_mem_roots hx)

theorem Legacy.eval_ne {R : Test} (h : Legacy R) (hn : 0 < n) {η : ℂ}
    (hs : ‖exp (-η)‖ ≤ 1/4294967296) :
    (polyC (xxzPoly n)).eval (2*cosh η) ≠ 0 := by
  obtain ⟨Q,hi,hl⟩ := h.distinct hn hs
  exact eval_ne_of_lines (hs.trans_lt (by norm_num)) Q hi hl

/-- StepElevenSegment.small_root_closed, using the existing inner
Joukowski coordinate for a nonreal root in X rather than Δ. -/
theorem outer_parameter (hz : x.im ≠ 0) (hr : coarseRadius ≤ ‖x/2‖) :
    ∃ η : ℂ, ‖exp (-η)‖ ≤ 1/4294967296 ∧ 2*cosh η = x := by
  obtain ⟨q,hq,hq1,he⟩ := Near.exists_inner hz
  have hs : ‖q‖ ≤ 1/4294967296 := by
    let β : ℝ := 1/4294967296
    have bp : 0 < β := by unfold β; norm_num
    have bu : β < 1 := by unfold β; norm_num
    by_contra! bad
    have np := norm_pos_iff.mpr hq
    have hh : β+β⁻¹-(‖q‖+‖q‖⁻¹) =
        (‖q‖-β)*(1-‖q‖*β)/(β*‖q‖) := by
      field_simp
      ring
    have pos : 0 < (‖q‖-β)*(1-‖q‖*β)/(β*‖q‖) := by
      apply div_pos _ (mul_pos bp np)
      exact mul_pos (sub_pos.mpr bad) (sub_pos.mpr
        ((mul_lt_of_lt_one_left bp hq1).trans bu))
    have tri := norm_add_le q q⁻¹
    rw [he,norm_inv] at tri
    rw [norm_div,Complex.norm_two] at hr
    have id : coarseRadius = (β+β⁻¹)/2 := by norm_num [coarseRadius,β]
    linarith
  refine ⟨-log q,by rwa [neg_neg,exp_log hq],?_⟩
  rw [two_cosh,exp_neg,exp_log hq,neg_neg,exp_log hq,add_comm,he]

theorem Legacy.strict {R : Test} (h : Legacy R) (hn : 0 < n)
    (hx : x ∈ (polyC (xxzPoly n)).roots) : ‖x/2‖ < coarseRadius := by
  by_contra! bad
  obtain ⟨η,hs,he⟩ := outer_parameter (xxzPoly_noReal n x hx) bad
  exact h.eval_ne hn hs (he.symm ▸ (isRoot_of_mem_roots hx : (polyC (xxzPoly n)).eval x = 0))

theorem Legacy.radiusBound {R : Test} (h : Legacy R) : RadiusBound :=
  fun _ hn _ hx => (h.strict (by omega) hx).le

end XXZ.Arithmetic.Exterior
