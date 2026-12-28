import AnnalsGibbs.ClaudeTBAHalfLine

/-!
The holes at b = z = 0, B_j = ((j+2) a_j - j a_{j+2}) / (2(j+1)), and the lower
bound H_{m+k} ≥ B_k * H_m at any temperature and field (proof of Lemma 4.2).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

section Convolution
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The convolution f * g with respect to μ. -/
def cnv (μ : Measure X) (f g : X → ℝ) : X → ℝ :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) μ

theorem cnv_apply (f g : X → ℝ) (x : X) : cnv μ f g x = ∫ t, f t * g (x - t) ∂μ := rfl

theorem cnv_int {f g : X → ℝ} (hf : Integrable f μ) (hg : BM g) (x : X) :
    Integrable (fun t => f t * g (x - t)) μ := by
  obtain ⟨C, hC⟩ := hg.bdd
  exact hf.mul_bdd (c := C) (hg.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _)

theorem cnv_bm {f g : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hg : BM g) :
    BM (cnv μ f g) := by
  obtain ⟨C, hC⟩ := hg.bdd
  refine ⟨?_, ∫ t, ‖f t‖ * C ∂μ, fun x => ?_⟩
  · have h : StronglyMeasurable (Function.uncurry fun x t : X => f t * g (x - t)) :=
      ((hfm.comp measurable_snd).mul
        (hg.meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    exact h.integral_prod_right.measurable
  · rw [cnv_apply]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (cnv_int hf hg x).norm (hf.norm.mul_const C) fun t => ?_)
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem cnv_mono_right {f g g' : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hg : BM g)
    (hg' : BM g') (h : ∀ x, g x ≤ g' x) (x : X) : cnv μ f g x ≤ cnv μ f g' x :=
  integral_mono (cnv_int hf hg x) (cnv_int hf hg' x) fun t => mul_le_mul_of_nonneg_left (h _) (hf0 t)

/-- s * (B * H) = (s * B) * H. -/
theorem cv_cnv (S : HalfKernel X μ) {B H : X → ℝ} (hB : BM B) (hBi : Integrable B μ) (hH : BM H)
    (x : X) : S.cv (cnv μ B H) x = cnv μ (S.cv B) H x := by
  have e1 : S.cv (cnv μ B H) x =
      convolution S.s (convolution B H (ContinuousLinearMap.mul ℝ ℝ) μ)
        (ContinuousLinearMap.mul ℝ ℝ) μ x := S.cv_eq_convolution _ x
  have e2 : S.cv B = convolution S.s B (ContinuousLinearMap.mul ℝ ℝ) μ :=
    funext (S.cv_eq_convolution B)
  rw [e1, cnv, e2]
  refine (convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun a b c => mul_assoc a b c)
    S.cont.measurable.aestronglyMeasurable hB.meas.aestronglyMeasurable
    hH.meas.aestronglyMeasurable (Eventually.of_forall fun y => cnv_int S.int hB y)
    (Eventually.of_forall fun y => cnv_int hBi.norm hH.norm y) ?_).symm
  exact cnv_int S.int.norm (cnv_bm hB.meas.norm hBi.norm hH.norm) x

end Convolution

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

/-- (4.6): B_j = ((j+2) a_j - j a_{j+2}) / (2 (j+1)) for j ≥ 1.  The row B_0 = δ₀
is a unit mass and enters only through s * B_0 = s. -/
def B (j : ℕ) (x : X) : ℝ := ((j+2) * M.a j x - j * M.a (j+2) x) / (2 * (j+1))

theorem B_eq (n : ℕ) : M.B (n+1) = fun x => (1 / (2 * ((n:ℝ)+2))) *
    (((n:ℝ)+3) * M.a (n+1) x - ((n:ℝ)+1) * M.a (n+3) x) := by
  funext x
  unfold B
  push_cast
  field_simp
  ring

theorem B_bm (n : ℕ) : BM (M.B (n+1)) := by
  rw [M.B_eq]
  exact (BM.const _).mul (((BM.const _).mul (M.a_bm n)).sub ((BM.const _).mul (M.a_bm (n+2))))

theorem B_cont (n : ℕ) : Continuous (M.B (n+1)) := by
  rw [M.B_eq]
  exact continuous_const.mul ((continuous_const.mul (M.a_cont n)).sub
    (continuous_const.mul (M.a_cont (n+2))))

theorem B_int (n : ℕ) : Integrable (M.B (n+1)) μ := by
  rw [M.B_eq]
  exact (((M.a_int n).const_mul _).sub ((M.a_int (n+2)).const_mul _)).const_mul _

/-- ∫ B_j = 1 / (j+1). -/
theorem B_mass (n : ℕ) : ∫ x, M.B (n+1) x ∂μ = 1 / ((n:ℝ)+2) := by
  rw [M.B_eq, integral_const_mul,
    integral_sub ((M.a_int n).const_mul _) ((M.a_int (n+2)).const_mul _), integral_const_mul,
    integral_const_mul, M.a_mass, M.a_mass (n+2)]
  field_simp
  ring

theorem cv_B (n : ℕ) (x : X) : M.S.cv (M.B (n+1)) x = (1 / (2 * ((n:ℝ)+2))) *
    (((n:ℝ)+3) * M.S.cv (M.a (n+1)) x - ((n:ℝ)+1) * M.S.cv (M.a (n+3)) x) := by
  rw [M.B_eq, M.S.cv_mul_left, M.S.cv_sub ((BM.const _).mul (M.a_bm n))
    ((BM.const _).mul (M.a_bm (n+2))), M.S.cv_mul_left, M.S.cv_mul_left]

/-- B_1 = (3/4) (s * B_0 + s * B_2). -/
theorem B_first (x : X) : M.B 1 x = 3 / 4 * (M.S.s x + M.S.cv (M.B 2) x) := by
  have h := M.cv_B 1 x
  have h1 := M.first x
  have h3 := M.step 1 x
  have hB : M.B 1 x = (3 * M.a 1 x - M.a 3 x) / 4 := by unfold B; push_cast; ring
  rw [hB, h1, h3, h]
  push_cast
  ring

/-- B_j = (1 - (j+1)^{-2}) s * (B_{j-1} + B_{j+1}) for j ≥ 2. -/
theorem B_step (n : ℕ) (x : X) : M.B (n+2) x =
    (1 - (((n:ℝ)+3) ^ 2)⁻¹) * (M.S.cv (M.B (n+1)) x + M.S.cv (M.B (n+3)) x) := by
  have h2 := M.step n x
  have h4 := M.step (n+2) x
  have hB : M.B (n+2) x = (((n:ℝ)+4) * M.a (n+2) x - ((n:ℝ)+2) * M.a (n+4) x) /
      (2 * ((n:ℝ)+3)) := by unfold B; push_cast; ring_nf
  have e4 : M.a (n+4) x = M.S.cv (M.a (n+3)) x + M.S.cv (M.a (n+5)) x := h4
  have c1 := M.cv_B n x
  have c3 : M.S.cv (M.B (n+3)) x = (1 / (2 * ((n:ℝ)+4))) *
      (((n:ℝ)+5) * M.S.cv (M.a (n+3)) x - ((n:ℝ)+3) * M.S.cv (M.a (n+5)) x) := by
    have := M.cv_B (n+2) x
    push_cast at this
    rw [show (n:ℝ) + 2 + 2 = n + 4 by ring, show (n:ℝ) + 2 + 3 = n + 5 by ring,
      show (n:ℝ) + 2 + 1 = n + 3 by ring] at this
    exact this
  rw [hB, h2, e4, c1, c3]
  field_simp
  ring

theorem fill_ref (j : ℕ) (hj : 1 ≤ j) : fill (lref 0 j) = 1 - (((j:ℝ)+1) ^ 2)⁻¹ := by
  rw [fill_lref 0 hj, chi_zero_field]
  push_cast
  rfl

theorem fill_ref_pos (j : ℕ) (hj : 1 ≤ j) : 0 < 1 - (((j:ℝ)+1) ^ 2)⁻¹ := by
  rw [← fill_ref j hj]; exact fill_pos _

theorem l_ref (j : ℕ) (hj : 1 ≤ j) (x : X) : M.l 0 0 j x = lref 0 j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := M.abs_l_sub_le 0 0 n x
  rw [abs_zero, mul_zero, zero_mul, zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- B is the hole density at b = z = 0, by uniqueness. -/
theorem B_eq_H (j : ℕ) (hj : 1 ≤ j) (x : X) : M.B j x = M.H 0 0 j x := by
  have hq : ∀ i, 1 ≤ i → ∀ y, M.q 0 0 i y = 1 - (((i:ℝ)+1) ^ 2)⁻¹ := fun i hi y => by
    unfold q
    rw [M.l_ref i hi, fill_ref i hi]
  have hT : LinearTBA μ M.S.s (M.q 0 0) fun i y => M.B i y / (1 - (((i:ℝ)+1) ^ 2)⁻¹) := by
    have hcancel : ∀ i, 1 ≤ i → ∀ y,
        M.q 0 0 i y * (M.B i y / (1 - (((i:ℝ)+1) ^ 2)⁻¹)) = M.B i y := fun i hi y => by
      rw [hq i hi, mul_div_cancel₀ _ (fill_ref_pos i hi).ne']
    refine ⟨fun i hi => ?_, ?_, fun i hi y => ?_⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (M.B_bm n).meas.div_const _
    · obtain ⟨N, hN⟩ := M.a_bdd
      have hN0 : 0 ≤ N := (M.a_pos 0 x).le.trans (hN 0 x)
      refine ⟨4 * N, fun i hi y => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h34 : 3 / 4 ≤ 1 - ((((n+1 : ℕ):ℝ)+1) ^ 2)⁻¹ := by
        have : ((((n+1 : ℕ):ℝ)+1) ^ 2)⁻¹ ≤ (4:ℝ)⁻¹ := by
          refine inv_anti₀ (by norm_num) ?_
          push_cast
          nlinarith
        linarith
      have h1 := (M.a_pos n y).le
      have h2 := (M.a_pos (n+2) y).le
      have h3 := hN n y
      have h4 := hN (n+2) y
      have h5 : |M.B (n+1) y| ≤ 3 * N := by
        rw [M.B_eq, abs_mul, abs_of_pos (by positivity)]
        have h6 : |((n:ℝ)+3) * M.a (n+1) y - ((n:ℝ)+1) * M.a (n+3) y| ≤ ((n:ℝ)+3) * N := by
          rw [abs_le]
          constructor <;> nlinarith [mul_nonneg hn h1, mul_nonneg hn h2, mul_nonneg hn (sub_nonneg.2 h3),
            mul_nonneg hn (sub_nonneg.2 h4), mul_nonneg hn hN0]
        calc 1 / (2 * ((n:ℝ)+2)) * _ ≤ 1 / (2 * ((n:ℝ)+2)) * (((n:ℝ)+3) * N) := by gcongr
          _ ≤ 3 * N := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hn hN0]
      rw [abs_div, abs_of_pos (fill_ref_pos _ hi), div_le_iff₀ (fill_ref_pos _ hi)]
      nlinarith
    · rw [KOp_congr (h' := M.B) hcancel hi]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [div_eq_iff (fill_ref_pos _ hi).ne']
      match n with
      | 0 =>
        rw [KOp_one, zero_add, M.B_first]
        simp only [src, ite_true]
        push_cast
        ring
      | n + 1 =>
        rw [KOp_succ M.S n (M.B_bm n) (M.B_bm (n+2)), M.B_step]
        simp only [src, show n + 1 + 1 ≠ 1 by omega, ite_false, zero_add]
        push_cast
        ring_nf
  have h := M.linear_unique hT hj x
  unfold H
  rw [← h, hq j hj, mul_div_cancel₀ _ (fill_ref_pos j hj).ne']

theorem B_pos (n : ℕ) (x : X) : 0 < M.B (n+1) x := by
  rw [M.B_eq_H (n+1) (by omega)]; exact M.H_pos 0 0 n x

/-- log(j (j+2)) ≤ l⁰_j. -/
theorem lref_le (z : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lref 0 i ≤ lref z j := by
  unfold lref
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  rw [chi_zero_field, chi_zero_field]
  have h1 := le_chi z j
  have h2 := le_chi z (j+2)
  push_cast at h2 ⊢
  exact Real.log_le_log (by positivity) (mul_le_mul (by linarith) (by linarith) (by positivity)
    (by linarith))

theorem lref_field_zero_one : lref 0 1 = Real.log 3 := by
  unfold lref; rw [chi_zero_field, chi_zero_field]; norm_num

/-- A row m + 1 on which l ≥ log 3 on the whole rapidity space. -/
theorem exists_row (z b : ℝ) : ∃ m, 1 ≤ m ∧ ∀ x, Real.log 3 ≤ M.l z b (m+1) x := by
  obtain ⟨N, hN⟩ := M.a_bdd
  set C := 4 * π * |b| * M.g * N with hC
  obtain ⟨m, hm⟩ := exists_nat_ge (3 * Real.exp C)
  have hm1 : (1:ℝ) ≤ m := by
    have h1 : 0 ≤ C := by
      have : 0 ≤ N := (M.a_pos 0 0).le.trans (hN 0 0)
      have := M.g_pos
      positivity
    have := Real.one_le_exp h1
    linarith
  refine ⟨m, by exact_mod_cast hm1, fun x => ?_⟩
  have h := M.abs_l_sub_le z b m x
  have h2 : 4 * π * |b| * M.g * M.a (m+1) x ≤ C := by
    have := M.g_pos
    exact mul_le_mul_of_nonneg_left (hN m x) (by positivity)
  have h3 := (abs_le.1 (h.trans h2)).1
  have h4 := lref_le z (i := m+1) (j := m+1) (by omega) le_rfl
  have h5 : Real.log 3 + C ≤ lref 0 (m+1) := by
    unfold lref
    rw [chi_zero_field, chi_zero_field, ← Real.log_exp C, ← Real.log_mul (by norm_num)
      (Real.exp_pos _).ne']
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith
  linarith

/-- l_{m+k} ≥ log(k(k+2)) above such a row, by the comparison principle. -/
theorem l_lower {z b : ℝ} {m : ℕ} (hm : 1 ≤ m) (h3 : ∀ x, Real.log 3 ≤ M.l z b (m+1) x)
    (k : ℕ) (hk : 1 ≤ k) (x : X) : lref 0 k ≤ M.l z b (m+k) x := by
  obtain ⟨N, hN⟩ := M.a_bdd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlow : ∀ n x, lref 0 (n+1) - M.l z b (p+1+(n+1)) x ≤ 4 * π * |b| * M.g * N := by
    intro n x
    have h := M.abs_l_sub_le z b (p+1+n) x
    have h2 : 4 * π * |b| * M.g * M.a (p+1+n+1) x ≤ 4 * π * |b| * M.g * N := by
      have := M.g_pos
      exact mul_le_mul_of_nonneg_left (hN _ x) (by positivity)
    have h4 := lref_le z (i := n+1) (j := p+1+n+1) (by omega) (by omega)
    have h5 := (abs_le.1 (h.trans h2)).1
    rw [show p+1+(n+1) = p+1+n+1 by ring]
    linarith
  refine sub_nonpos.1 (M.compare (v := fun k y => lref 0 k - M.l z b (p+1+k) y)
    (fun n => measurable_const.sub (M.l_bm z b _).meas) hlow (fun x => ?_) (fun n x => ?_) n x)
  · refine le_trans ?_ (M.S.cv_nonneg (fun y => le_max_right _ _) x)
    rw [lref_field_zero_one]
    linarith [h3 x]
  · have e := M.l_step z b (p+1+n) x
    rw [show p+1+(n+2) = p+1+n+2 by ring, e, lref_succ]
    have c1 := M.S.cv_const (soft (lref 0 (n+1))) x
    have c3 := M.S.cv_const (soft (lref 0 (n+3))) x
    have i1 := M.S.cv_mono ((BM.const (soft (lref 0 (n+1)))).sub (M.h_bm z b (p+1+n+1)))
      (((BM.const (lref 0 (n+1))).sub (M.l_bm z b (p+1+n+1))).max_zero)
      (fun y => soft_sub_le_max _ _) x
    have i3 := M.S.cv_mono ((BM.const (soft (lref 0 (n+3)))).sub (M.h_bm z b (p+1+n+3)))
      (((BM.const (lref 0 (n+3))).sub (M.l_bm z b (p+1+n+3))).max_zero)
      (fun y => soft_sub_le_max _ _) x
    rw [M.S.cv_sub (BM.const _) (M.h_bm z b _), c1] at i1
    rw [M.S.cv_sub (BM.const _) (M.h_bm z b _), c3] at i3
    rw [show p+1+(n+1) = p+1+n+1 by ring, show p+1+(n+3) = p+1+n+3 by ring]
    linarith

/-- q_{m+k} ≥ 1 - (k+1)^{-2}. -/
theorem q_lower {z b : ℝ} {m : ℕ} (hm : 1 ≤ m) (h3 : ∀ x, Real.log 3 ≤ M.l z b (m+1) x)
    (k : ℕ) (hk : 1 ≤ k) (x : X) : 1 - (((k:ℝ)+1) ^ 2)⁻¹ ≤ M.q z b (m+k) x := by
  rw [← fill_ref k hk]
  exact fill_mono.monotone (M.l_lower hm h3 k hk x)

/-- H_{m+k} ≥ B_k * H_m, by positive iteration with the boundary value H_m. -/
theorem H_lower {z b : ℝ} {m : ℕ} (hm : 1 ≤ m) (h3 : ∀ x, Real.log 3 ≤ M.l z b (m+1) x)
    (k : ℕ) (hk : 1 ≤ k) (x : X) : cnv μ (M.B k) (M.H z b m) x ≤ M.H z b (m+k) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hH := M.H_bm z b (p+1)
  have hc : ∀ n, BM (cnv μ (M.B (n+1)) (M.H z b (p+1))) := fun n =>
    cnv_bm (M.B_bm n).meas (M.B_int n) hH
  obtain ⟨N, hN⟩ := M.a_bdd
  have hN0 : 0 ≤ N := (M.a_pos 0 x).le.trans (hN 0 x)
  have hHN : ∀ y, M.H z b (p+1) y ≤ N := fun y =>
    ((M.H_lt z b p y).le.trans (M.T_le z b p y)).trans (hN p y)
  have hcle : ∀ n y, cnv μ (M.B (n+1)) (M.H z b (p+1)) y ≤ N := by
    intro n y
    have h1 := cnv_mono_right (M.B_int n) (fun y => (M.B_pos n y).le) hH (BM.const N) hHN y
    refine h1.trans ?_
    rw [cnv_apply, integral_mul_const, M.B_mass]
    refine mul_le_of_le_one_left hN0 ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have scv : BM (M.S.cv (M.B 2)) := M.S.cv_bm (M.B_bm 1)
  refine sub_nonpos.1 (M.compare
    (v := fun k y => cnv μ (M.B k) (M.H z b (p+1)) y - M.H z b (p+1+k) y)
    (fun n => (hc n).meas.sub (M.H_bm z b _).meas) (C := N) (fun n y => ?_) (fun y => ?_)
    (fun n y => ?_) n x)
  · have := M.H_pos z b (p+1+n) y
    rw [show p+1+(n+1) = p+1+n+1 by ring]
    linarith [hcle n y]
  · -- the first row above m, where the boundary value cancels
    have e1 : cnv μ (M.B 1) (M.H z b (p+1)) y =
        3 / 4 * (M.S.cv (M.H z b (p+1)) y + M.S.cv (cnv μ (M.B 2) (M.H z b (p+1))) y) := by
      rw [cv_cnv M.S (M.B_bm 1) (M.B_int 1) hH, funext M.B_first, cnv_apply, cnv_apply, M.S.cv_eq]
      simp only [smul_eq_mul]
      rw [← integral_add (cnv_int M.S.int hH y) (cnv_int (M.S.cv_integrable (M.B_int 1)) hH y),
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    have hq := M.q_lower hm h3 1 le_rfl y
    have hT := M.T_step z b p y
    have hT0 := M.T_pos z b (p+1) y
    have e2 : M.H z b (p+1+1) y = M.q z b (p+1+1) y * M.T z b (p+2) y := rfl
    have i2 := M.S.cv_mono ((hc 1).sub (M.H_bm z b (p+3)))
      ((((hc 1).sub (M.H_bm z b (p+3))).max_zero)) (fun y => le_max_left _ _) y
    rw [M.S.cv_sub (hc 1) (M.H_bm z b (p+3))] at i2
    have n2 := M.S.cv_nonneg (f := fun y => max (cnv μ (M.B 2) (M.H z b (p+1)) y -
      M.H z b (p+3) y) 0) (fun y => le_max_right _ _) y
    have hq' : 3 / 4 * M.T z b (p+2) y ≤ M.H z b (p+1+1) y := by
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      refine le_trans (le_of_eq ?_) hq
      push_cast; norm_num
    rw [hT] at hq'
    change _ ≤ M.S.cv (fun y => max (cnv μ (M.B 2) (M.H z b (p+1)) y - M.H z b (p+3) y) 0) y
    rw [e1]
    linarith
  · set r := 1 - (((n:ℝ)+3) ^ 2)⁻¹ with hr
    have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
    have hr0 : 0 ≤ r := by
      have := fill_ref_pos (n+2) (by omega)
      push_cast at this
      rw [show (n:ℝ) + 2 + 1 = n + 3 by ring] at this
      exact this.le
    have e1 : cnv μ (M.B (n+2)) (M.H z b (p+1)) y =
        r * (M.S.cv (cnv μ (M.B (n+1)) (M.H z b (p+1))) y +
          M.S.cv (cnv μ (M.B (n+3)) (M.H z b (p+1))) y) := by
      rw [cv_cnv M.S (M.B_bm n) (M.B_int n) hH, cv_cnv M.S (M.B_bm (n+2)) (M.B_int (n+2)) hH,
        funext (M.B_step n), cnv_apply, cnv_apply, cnv_apply,
        ← integral_add (cnv_int (M.S.cv_integrable (M.B_int n)) hH y)
          (cnv_int (M.S.cv_integrable (M.B_int (n+2))) hH y), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by simp only [hr]; ring)
    have hq := M.q_lower hm h3 (n+2) (by omega) y
    have hT := M.T_step z b (p+1+n) y
    have hT0 := M.T_pos z b (p+1+n+1) y
    have e2 : M.H z b (p+1+(n+2)) y = M.q z b (p+1+(n+2)) y * M.T z b (p+1+n+2) y := rfl
    have i1 := M.S.cv_mono ((hc n).sub (M.H_bm z b (p+1+n+1)))
      ((((hc n).sub (M.H_bm z b (p+1+n+1))).max_zero)) (fun y => le_max_left _ _) y
    have i3 := M.S.cv_mono ((hc (n+2)).sub (M.H_bm z b (p+1+n+3)))
      ((((hc (n+2)).sub (M.H_bm z b (p+1+n+3))).max_zero)) (fun y => le_max_left _ _) y
    rw [M.S.cv_sub (hc n) (M.H_bm z b _)] at i1
    rw [M.S.cv_sub (hc (n+2)) (M.H_bm z b _)] at i3
    have n1 := M.S.cv_nonneg (f := fun y => max (cnv μ (M.B (n+1)) (M.H z b (p+1)) y -
      M.H z b (p+1+n+1) y) 0) (fun y => le_max_right _ _) y
    have n3 := M.S.cv_nonneg (f := fun y => max (cnv μ (M.B (n+3)) (M.H z b (p+1)) y -
      M.H z b (p+1+n+3) y) 0) (fun y => le_max_right _ _) y
    have hq' : r * M.T z b (p+1+n+2) y ≤ M.H z b (p+1+(n+2)) y := by
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      refine le_trans (le_of_eq ?_) hq
      rw [hr]; push_cast; ring_nf
    rw [hT] at hq'
    rw [show p+1+(n+1) = p+1+n+1 by ring, show p+1+(n+3) = p+1+n+3 by ring]
    rw [e1]
    set P := M.S.cv (fun y => max (cnv μ (M.B (n+1)) (M.H z b (p+1)) y -
      M.H z b (p+1+n+1) y) 0) y
    set Q := M.S.cv (fun y => max (cnv μ (M.B (n+3)) (M.H z b (p+1)) y -
      M.H z b (p+1+n+3) y) 0) y
    have h5 : r * (M.S.cv (cnv μ (M.B (n+1)) (M.H z b (p+1))) y +
        M.S.cv (cnv μ (M.B (n+3)) (M.H z b (p+1))) y - M.S.cv (M.H z b (p+1+n+1)) y -
        M.S.cv (M.H z b (p+1+n+3)) y) ≤ r * (P + Q) :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    have h6 : r * (P + Q) ≤ P + Q := mul_le_of_le_one_left (by linarith) hr1
    linarith

end Model

#print axioms cv_cnv
#print axioms Model.B_eq_H
#print axioms Model.l_lower
#print axioms Model.H_lower
end XXZ.AnnalsGibbs.TBA
end
