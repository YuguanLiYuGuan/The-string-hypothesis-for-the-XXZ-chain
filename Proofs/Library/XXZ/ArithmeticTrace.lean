import XXZ.ArithmeticMeasure
import XXZ.Step37Main

noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology
namespace XXZ.Arithmetic
open Step37 Step22 Step33
section Specialization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (O : Submodule ℚ[X] (Matrix ι ι ℚ[X]))

omit [DecidableEq ι] in
/-- A saturated submodule of a finite free module over ℚ[X] is a direct summand. -/
private theorem projection_exists
    (h : ∀ q : ℚ[X], q ≠ 0 → ∀ v, q • v ∈ O → v ∈ O) :
    ∃ p : Matrix ι ι ℚ[X] →ₗ[ℚ[X]] O, ∀ v : O, p v = v := by
  let : Module.IsTorsionFree ℚ[X] (Matrix ι ι ℚ[X] ⧸ O) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro q v hv
    refine or_iff_not_imp_left.mpr fun hq => ?_
    obtain ⟨w,rfl⟩ := O.mkQ_surjective v
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    exact (Submodule.Quotient.mk_eq_zero O).mpr (h q hq w hv)
  obtain ⟨g,hg⟩ := O.mkQ.exists_rightInverse_of_surjective O.range_mkQ
  let p := LinearMap.id - g.comp O.mkQ
  have hp (w) : p w ∈ O := by
    apply (Submodule.Quotient.mk_eq_zero O).mp
    change O.mkQ (w - g (O.mkQ w)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
  refine ⟨p.codRestrict O hp, fun v => Subtype.ext ?_⟩
  change v.val - g (O.mkQ v.val) = v.val
  rw [show O.mkQ v.val = 0 from (Submodule.Quotient.mk_eq_zero O).mpr v.property,
      map_zero, sub_zero]

private theorem eval_coordinates (φ : ℚ[X] →+* ℝ)
    (p : Matrix ι ι ℚ[X] →ₗ[ℚ[X]] ℚ[X]) (v : Matrix ι ι ℚ[X]) :
    φ (p v) = ∑ i, ∑ j, φ (v i j) * φ (p (Matrix.single i j 1)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single v]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_mul, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem specialization_injective
    (h : ∀ q : ℚ[X], q ≠ 0 → ∀ v, q • v ∈ O → v ∈ O)
    (b : Module.Basis κ ℚ[X] O) (φ : ℚ[X] →+* ℝ)
    (c : κ → ℝ) (hc : ∀ i j, ∑ l, c l * φ ((b l).val i j) = 0) : c = 0 := by
  obtain ⟨p,hp⟩ := projection_exists O h
  funext l
  let F := (b.coord l).comp p
  have hl : (∑ m, c m * φ (F (b m).val)) = c l := by
    simp [F, hp, Module.Basis.coord_apply, Finsupp.single_apply]
  rw [← hl]
  have hf (m) := eval_coordinates φ F (b m).val
  simp only [hf, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, hc, zero_mul]

/-- Real specialization of a basis of a saturated order of symmetric matrices
retains full rank. Positivity of the specialized trace form follows. -/
theorem traceGram_real_ne
    (h : ∀ q : ℚ[X], q ≠ 0 → ∀ v, q • v ∈ O → v ∈ O)
    (b : Module.Basis κ ℚ[X] O) (hs : ∀ v ∈ O, v.transpose = v)
    (φ : ℚ[X] →+* ℝ) :
    φ (traceGram fun l => (b l).val) ≠ 0 := by
  intro h0
  let G : Matrix κ κ ℚ[X] := Matrix.of fun i j => ((b i).val * (b j).val).trace
  have hdet : (G.map φ).det = 0 := by
    change (φ.mapMatrix G).det = 0
    rw [← RingHom.map_det]
    exact h0
  obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGc' : ∀ i, ∑ j, φ (G i j) * c j = 0 := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using congrFun hGc i
  let V : κ → Matrix ι ι ℝ := fun i => (b i).val.map φ
  let w := ∑ i, c i • V i
  have hG (i j) : φ (G i j) = (V i * V j).trace := by
    simp [V, G, Matrix.trace, Matrix.mul_apply]
  have he : (w * w).trace = 0 := by
    have htr (i) : ∑ j, (V i * V j).trace * c j = 0 := by
      simpa only [hG] using hGc' i
    simp only [w, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    suffices (∑ j, c j * (V j * V i).trace) = 0 by rw [this,mul_zero]
    refine Eq.trans ?_ (htr i)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_mul_comm, mul_comm]
  have hw : w.transpose = w := by
    simp only [w, V, Matrix.transpose_sum, Matrix.transpose_smul, ← Matrix.transpose_map,
      hs _ (b _).property]
  have hsq : (w * w).trace = ∑ i, ∑ j, (w i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have heq : w j i = w i j := (Matrix.transpose_apply w i j).symm.trans
      (congrFun (congrFun hw i) j)
    rw [heq, sq]
  rw [hsq] at he
  apply hc
  refine specialization_injective O h b φ c fun i j => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (w i j))).mp he i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (w i j))).mp h1 j (Finset.mem_univ j)
  simpa only [w,V,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
    using (pow_eq_zero_iff two_ne_zero).mp h2

end Specialization

/-- The integral trace polynomial in the variable X = 2Δ, with positive leading coefficient. -/
def paperPoly (n : ℕ) (h₁ : CoeffCommute n) : ℤ[X] :=
  (exists_paper_polynomial n h₁).choose

theorem paperPoly_spec (n : ℕ) (h₁ : CoeffCommute n) :
    ∃ c : ℚ, c ≠ 0 ∧ (paperPoly n h₁).IsPrimitive ∧ 0 < (paperPoly n h₁).leadingCoeff ∧
      (paperPoly n h₁).map (Int.castRingHom ℚ) = C c * tracePoly n ∧
      (paperPoly n h₁).natDegree = M n :=
  (exists_paper_polynomial n h₁).choose_spec

theorem paperPoly_noReal (n : ℕ) (h₁ : CoeffCommute n) : NoRealRoots (paperPoly n h₁) := by
  intro z hz he
  obtain ⟨c,hc,_,_,hmap,_⟩ := paperPoly_spec n h₁
  let φ := eval₂RingHom (Rat.castHom ℝ) z.re
  have hpoly : φ (tracePoly n) ≠ 0 := by
    exact traceGram_real_ne (order n) (grm_saturated (jointAlgebra n))
      (orderBasis n).2 (grm_order_transpose n h₁) φ
  have hcc : φ (C c) ≠ 0 := by simpa [φ] using hc
  have hz0 : φ ((paperPoly n h₁).map (Int.castRingHom ℚ)) = 0 := by
    have h := isRoot_of_mem_roots hz
    apply Complex.ofReal_injective
    change Complex.ofRealHom (eval₂ (Rat.castHom ℝ) z.re
        ((paperPoly n h₁).map (Int.castRingHom ℚ))) = ↑(0 : ℝ)
    rw [Complex.ofReal_zero, ← eval_map,
      ← eval₂_at_apply, ← eval_map,
      Polynomial.map_map (Int.castRingHom ℚ) (Rat.castHom ℝ), Polynomial.map_map,
      show (Complex.ofRealHom z.re) = z by apply Complex.ext <;> simp [he]]
    have hc' : (Complex.ofRealHom.comp ((Rat.castHom ℝ).comp (Int.castRingHom ℚ))) =
        Int.castRingHom ℂ := Subsingleton.elim _ _
    rw [hc']
    exact h
  rw [hmap, map_mul] at hz0
  exact (mul_ne_zero hcc hpoly) hz0

private theorem denominator_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dimR n * lengthR n ^ 2 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply mul_pos (states_pos n)
  unfold lengthR
  positivity

theorem paperPoly_pos {n : ℕ} (hn : 2 ≤ n) (h₁ : CoeffCommute n) (h₂ : FullRank n) :
    0 < (paperPoly n h₁).natDegree := by
  obtain ⟨_,_,_,_,_,hd⟩ := paperPoly_spec n h₁
  have h := (div_pos (denominator_pos hn) (by norm_num : (0 : ℝ) < 32)).trans_le
    (degree_lower_real n hn h₁ h₂)
  rw [hd]
  exact_mod_cast h

/-- Apply the degree bound to a sequence of chain lengths. The radius and
leading-coefficient estimates are explicit inputs, as is weak convergence. -/
theorem paperPoly_rootLimit (j : ℕ → ℕ) (hj : ∀ k, 2 ≤ j k)
    (h₁ : ∀ k, CoeffCommute (j k)) (h₂ : ∀ k, FullRank (j k))
    (μ : ProbabilityMeasure ℂ)
    (hr : ∃ R : ℝ, 0 < R ∧ ∀ k, ∀ z ∈ (polyC (paperPoly (j k) (h₁ k))).roots, ‖z/2‖ ≤ R)
    (ha : Tendsto (fun k => Real.log ((paperPoly (j k) (h₁ k)).leadingCoeff : ℝ) /
      (dimR (j k) * lengthR (j k) ^ 2)) atTop (𝓝 0))
    (hw : Tendsto (fun k => rootLaw (paperPoly (j k) (h₁ k))
      (paperPoly_pos (hj k) (h₁ k) (h₂ k))) atTop (𝓝 μ)) :
    RootLimit (fun k => paperPoly (j k) (h₁ k)) μ := by
  refine ⟨fun k => paperPoly_pos (hj k) (h₁ k) (h₂ k), hr, ?_, hw⟩
  have hlim := ha.const_mul 32
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    obtain ⟨_,_,_,hlead,_,_⟩ := paperPoly_spec (j k) (h₁ k)
    have h1 : (1:ℝ) ≤ (paperPoly (j k) (h₁ k)).leadingCoeff := by
      exact_mod_cast (show (1:ℤ) ≤ (paperPoly (j k) (h₁ k)).leadingCoeff by omega)
    have hnonneg := Real.log_nonneg h1
    dsimp [rate, polyC]
    rw [leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast, abs_of_nonneg
        (zero_le_one.trans h1)]
    exact div_nonneg hnonneg (Nat.cast_nonneg _)
  · intro k
    obtain ⟨_,_,_,hlead,_,hd⟩ := paperPoly_spec (j k) (h₁ k)
    have h1 : (1:ℝ) ≤ (paperPoly (j k) (h₁ k)).leadingCoeff := by
      exact_mod_cast (show (1:ℤ) ≤ (paperPoly (j k) (h₁ k)).leadingCoeff by omega)
    have hnonneg := Real.log_nonneg h1
    dsimp [rate, polyC]
    rw [leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast, abs_of_nonneg
        (zero_le_one.trans h1), hd]
    have hpos := div_pos (denominator_pos (hj k)) (by norm_num : (0 : ℝ) < 32)
    refine (div_le_div_of_nonneg_left hnonneg hpos
      (degree_lower_real (j k) (hj k) (h₁ k) (h₂ k))).trans ?_
    rw [div_div_eq_mul_div, mul_comm _ (32 : ℝ), mul_div_assoc]

end XXZ.Arithmetic

