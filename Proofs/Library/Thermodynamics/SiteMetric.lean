import XXZ.PhaseFourSiteBound

/-! Resolve §4. A common intertwiner near the identity controls
the condition numbers of a subsequence of normalized eigenbases.
The nonvanishing of the form on every nonzero vector is sufficient. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison
  Step60.Free.Reflection

variable {n : ℕ} {Y L : Sq n ℂ} {v w : Word n → ℂ}

theorem inner_equation (hY : Y * L = Lᴴ * Y)
    {a b : ℂ} (hv : L *ᵥ v = a • v) (hw : L *ᵥ w = b • w) :
    b * (star v ⬝ᵥ (Y *ᵥ w)) = star a * (star v ⬝ᵥ (Y *ᵥ w)) := by
  have h : star v ⬝ᵥ (Y *ᵥ (L *ᵥ w)) = star (L *ᵥ v) ⬝ᵥ (Y *ᵥ w) := by
    rw [mulVec_mulVec,hY,←mulVec_mulVec,star_mulVec,dotProduct_mulVec]
  rw [hv,hw,star_smul,mulVec_smul,dotProduct_smul,smul_dotProduct] at h
  exact h

theorem inner_zero (h : Separates Y) (hY : Y * L = Lᴴ * Y)
    {a b : ℂ} (hn : v ≠ 0) (hv : L *ᵥ v = a • v) (hw : L *ᵥ w = b • w)
    (hne : a ≠ b) : star v ⬝ᵥ (Y *ᵥ w) = 0 := by
  have ha := mul_right_cancel₀ (mt (h v) hn) (inner_equation hY hv hv)
  by_contra he
  exact hne (ha.trans (mul_right_cancel₀ he (inner_equation hY hv hw)).symm)

def columns (v : Word n → Word n → ℂ) : Sq n ℂ := (Matrix.of v)ᵀ

theorem columns_unit {u : Word n → Word n → ℂ} (h : Separates Y)
    (hn : ∀ i, u i ≠ 0)
    (he : ∀ i j, i ≠ j → star (u i) ⬝ᵥ (Y *ᵥ (u j)) = 0) :
    IsUnit (columns u).det := by
  have he' : (columns u)ᴴ * (Y * columns u) =
      diagonal (fun i => star (u i) ⬝ᵥ (Y *ᵥ (u i))) := by
    ext i j
    change star (u i) ⬝ᵥ (Y *ᵥ (u j)) = _
    by_cases hij : i = j
    · subst j;rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij,he i j hij]
  have hd : ((columns u)ᴴ * (Y * columns u)).det ≠ 0 := by
    rw [he',det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => mt (h _) (hn i))
  rw [det_mul,det_mul] at hd
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul hd))

theorem limit_columns {u : ℕ → Word n → Word n → ℂ} {A : ℕ → Sq n ℂ}
    (ha : Tendsto A atTop (𝓝 Y)) (h : Separates Y)
    (hn : ∀ i j, ‖u i j‖ = 1)
    (he : ∀ i j k, j ≠ k → star (u i j) ⬝ᵥ (A i *ᵥ (u i k)) = 0) :
    ∃ (φ : ℕ → ℕ) (W : Sq n ℂ), StrictMono φ ∧ IsUnit W.det ∧
      Tendsto (fun i => columns (u (φ i))) atTop (𝓝 W) := by
  have hu (i : ℕ) : u i ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (hn i j).le
  obtain ⟨w,_,φ,hφ,hφ'⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  have hw (j) : w j ≠ 0 := by
    have he' : ‖w j‖ = 1 := tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp hφ' j).norm tendsto_const_nhds (Eventually.of_forall fun i => hn _ _)
    exact norm_ne_zero_iff.mp (he'.trans_ne one_ne_zero)
  have ha' := ha.comp hφ.tendsto_atTop
  have hv (j k) (hjk : j ≠ k) : star (w j) ⬝ᵥ (Y *ᵥ (w k)) = 0 := by
    let f := fun x : Sq n ℂ × (Word n → Word n → ℂ) => star (x.2 j) ⬝ᵥ (x.1 *ᵥ x.2 k)
    have hc : Continuous f := ((continuous_apply j).comp continuous_snd).star.dotProduct
      (continuous_fst.matrix_mulVec ((continuous_apply k).comp continuous_snd))
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hc.tendsto (Y,w)).comp (ha'.prodMk_nhds hφ')) tendsto_const_nhds
      (Eventually.of_forall fun i => he (φ i) j k hjk)
  have hc : Continuous (columns (n:=n)) := continuous_matrix fun i j => continuous_apply_apply j i
  exact ⟨φ,columns w,hφ,columns_unit h hw hv,(hc.tendsto w).comp hφ'⟩

theorem bound_subseq {u : ℕ → Word n → Word n → ℂ} {A : ℕ → Sq n ℂ}
    (ha : Tendsto A atTop (𝓝 Y)) (h : Separates Y)
    (hn : ∀ i j, ‖u i j‖ = 1)
    (he : ∀ i j k, j ≠ k → star (u i j) ⬝ᵥ (A i *ᵥ (u i k)) = 0) :
    ∃ (φ : ℕ → ℕ) (b : ℝ), Tendsto φ atTop atTop ∧ ∀ i, IsUnit (columns (u (φ i))).det ∧
      ‖columns (u (φ i))‖ * ‖(columns (u (φ i)))⁻¹‖ ≤ b := by
  obtain ⟨σ,W,hσ,hw,ht⟩ := limit_columns ha h hn he
  have hi : ContinuousAt Inv.inv W := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hw.ne_zero
  have h1 := ht.norm.mul (hi.tendsto.comp ht).norm
  have h2 := ((continuous_id.matrix_det : Continuous (Matrix.det : Sq n ℂ → ℂ)).continuousAt.tendsto.comp
    ht).eventually_ne hw.ne_zero
  obtain ⟨a,ha'⟩ := eventually_atTop.mp
    (h2.and (h1.eventually (gt_mem_nhds (lt_add_one (‖W‖ * ‖W⁻¹‖)))))
  exact ⟨fun i => σ (i+a),_,hσ.tendsto_atTop.comp (tendsto_add_atTop_nat a),fun i =>
    ⟨isUnit_iff_ne_zero.mpr (ha' (i+a) (Nat.le_add_left a i)).1,
      (ha' (i+a) (Nat.le_add_left a i)).2.le⟩⟩

end XXZ.Step61.Site

end

/-! The site intertwiner and the simple generic spectrum give
the quantitative basis condition used above. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison
  Step60.Free.Reflection

variable {n m d : ℕ} {z : ℕ → ℂ} {y : Values n 0}
    {M : ℂ × Values n 0 → Var n 0 → Sq n ℂ}

theorem Samples.of_intertwiner
    (hz : Tendsto z atTop (𝓝[≠] angle d m)) (hs : ∀ i, sinh (z i) ≠ 0)
    (hδ : ∀ i, δ m (z i) ≠ 0) {Y : Sq n ℂ} {A : ℕ → Sq n ℂ}
    (ha : Tendsto A atTop (𝓝 Y)) (h : Separates Y) (hY : ∀ i, Separates (A i))
    (hm : ∀ i j, A i * M (z i,y) j = (M (z i,y) j)ᴴ * A i)
    (v : ℕ → Word n → Word n → ℂ) (hv : ∀ i k, ‖v i k‖ = 1)
    (x : ℕ → Word n → Values n 0) (hx : ∀ i, Function.Injective (x i))
    (hr : ∀ i k, mapCoeff n (cosh (z i)) (x i k) = y)
    (he : ∀ i k j, M (z i,y) j *ᵥ v i k = unscaled n (δ m (z i)) (x i k) j • v i k) :
    Nonempty (Samples m d y M) := by
  have h0 (i k) : v i k ≠ 0 := norm_ne_zero_iff.mp ((hv i k).trans_ne one_ne_zero)
  have hh (i j k) (hne : j ≠ k) : star (v i j) ⬝ᵥ (A i *ᵥ (v i k)) = 0 := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp ((hx i).ne hne)
    apply inner_zero (hY i) (hm i l) (h0 i j) (he i j l) (he i k l)
    rw [unscaled_apply,unscaled_apply]
    exact mt (mul_left_cancel₀ (by cases l <;> simp [hδ])) hl
  obtain ⟨φ,b,hφ,hw⟩ := bound_subseq ha h hv hh
  refine ⟨⟨z ∘ φ,fun i => columns (v (φ i)),x ∘ φ,b,hz.comp hφ,fun i => hs _,
    fun i => (hw i).1,fun i => (hw i).2,fun i => hr _,?_⟩⟩
  intro i j
  ext k l
  rw [mul_diagonal]
  exact (congrFun (he (φ i) l j) k).trans (mul_comm _ _)

end XXZ.Step61.Site

end

