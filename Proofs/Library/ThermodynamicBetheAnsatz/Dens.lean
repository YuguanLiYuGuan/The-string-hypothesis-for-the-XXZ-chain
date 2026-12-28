import AnnalsGibbs.ClaudeTBASol
import Mathlib.Analysis.Calculus.MeanValue

/-!
The densities of a table as derivatives of the solution.

For the input y φ in the first row let Y(y, z) = h - h⁰ and w(y, z) = l - l⁰.  Then
T = Σ ∂_y w and H = Σ ∂_y Y solve T = φ e₁ + 𝒦ᵀ H, H = q T.  They are jointly analytic
because Y is.  The elimination gives 0 ≤ H_j ≤ M_j and s_j H_{j-1} ≤ T_j ≤ M_j, where
M_1 = φ + D_1 M_1 and M_{j+1} = V_{j+1} M_j.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Sys
variable {J : ℕ} (S : Sys J)

/-! ### The majorant -/

section Majorant
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] (ρ : Rep E)

/-- M, V₂ M, V₃ V₂ M, … -/
def maj (M : E) : ℕ → E
  | 0 => 0
  | 1 => M
  | n+2 => ρ.cv (S.V (n+2)) (maj M (n+1))

theorem maj_rows {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) (M : E) :
    ∀ n, (S.rows ρ hq).maj M n = S.maj ρ M n
  | 0 => rfl
  | 1 => rfl
  | n+2 => congrArg (ρ.cv (S.V (n+2))) (maj_rows hq M (n+1))

theorem maj_norm (M : E) : ∀ n, ‖S.maj ρ M n‖ ≤ ‖M‖
  | 0 => by rw [maj, norm_zero]; exact norm_nonneg _
  | 1 => le_rfl
  | n+2 => by
    refine ((ρ.cv (S.V (n+2))).le_opNorm _).trans ?_
    calc _ ≤ 1 * ‖M‖ := mul_le_mul ((ρ.cv_norm _).trans (S.V_mass _)) (maj_norm M (n+1))
          (norm_nonneg _) zero_le_one
      _ = ‖M‖ := one_mul _

/-- M dominates the first row: M = φ + D_1 M. -/
structure Major (φ M : E) : Prop where
  φ_nonneg : 0 ≤ φ
  M_nonneg : 0 ≤ M
  inner : 1 < J → M = φ + ρ.cv (S.s 2 ∗ S.V 2) M
  two : J = 1 → S.two → M = φ + φ
  one : J = 1 → ¬ S.two → M = φ + ρ.cv (S.P + S.P') M

variable {S ρ}

theorem P_le : Pos (ρ.cv (S.P + S.P') - ρ.cv S.P) := by
  rw [ρ.cv_add, add_sub_cancel_left]; exact ρ.cv_pos _

/-- Bounds for the holes and the total densities. -/
theorem Major.bounds {φ M : E} (hM : S.Major ρ φ M) {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) {H : ℕ → E}
    (h0 : H 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = ρ.mu (q i) (Rows.inp φ i + (S.rows ρ hq).cpl H i)) :
    (∀ i, i ≤ J → 0 ≤ H i ∧ H i ≤ S.maj ρ M i) ∧
    ∀ i, 1 ≤ i → i ≤ J → Rows.inp φ i + ρ.cv (S.s i) (H (i-1)) ≤
        Rows.inp φ i + (S.rows ρ hq).cpl H i ∧
      Rows.inp φ i + (S.rows ρ hq).cpl H i ≤ S.maj ρ M i := by
  have hinner : 1 < J → M = φ + (S.rows ρ hq).D 1 M := fun hJ => by
    have := hM.inner hJ
    rw [ρ.cv_conv] at this
    exact this
  -- the first row when it is the last one
  have hlast : J = 1 → geo (ρ.mu (q 1) * ρ.cv S.P) (ρ.mu (q 1) φ) ≤ M := by
    intro hJ
    by_cases h2 : S.two
    · have hP := ρ.cv_eq_zero (S.last_two h2).1
      have h1 : geo (ρ.mu (q 1) * ρ.cv S.P) = 1 := by
        have := geo_mul (A := (0 : E →L[ℝ] E)) (by simp)
        rw [hP, mul_zero]
        simpa using this
      rw [h1, hM.two hJ h2]
      have h3 := Pos.apply_le (ρ.mu_le (hq.le_two 1)) hM.φ_nonneg
      change ρ.mu (q 1) φ ≤ _
      refine h3.trans (le_of_eq ?_)
      change (2:ℝ) • φ = _
      exact two_smul ℝ φ
    · have hle := ρ.mu_le (hq.le_one 1 (Or.inr h2))
      rw [one_smul] at hle
      have hn : ‖ρ.mu (q 1) * ρ.cv S.P‖ ≤ 1 / 2 := by
        have h4 := S.qP_norm ρ hq
        have e : q J = q 1 := by rw [hJ]
        rwa [e] at h4
      exact (row_first (ρ.mu_pos (hq.nonneg 1)) hle (ρ.cv_pos _) P_le (ρ.cv_pos _) hM.φ_nonneg
        hM.M_nonneg (hn.trans_lt (by norm_num)) (hM.one hJ h2)).2
  have hT1 : J = 1 → ∀ f, 0 ≤ f → f ≤ M → φ + ρ.cv S.P f ≤ M := by
    intro hJ f hf hfM
    by_cases h2 : S.two
    · rw [ρ.cv_eq_zero (S.last_two h2).1, hM.two hJ h2]
      change φ + 0 ≤ _
      exact add_le_add_right hM.φ_nonneg φ
    · calc φ + ρ.cv S.P f ≤ φ + ρ.cv (S.P + S.P') M := by
            refine add_le_add_right ?_ _
            exact (Pos.apply_le P_le hf).trans ((ρ.cv_pos _).mono hfM)
        _ = M := (hM.one hJ h2).symm
  have hTJ : ∀ y f, 0 ≤ y → 0 ≤ f → f ≤ ρ.cv (S.V J) y →
      ρ.cv (S.s J) y + ρ.cv S.P f ≤ ρ.cv (S.V J) y := by
    intro y f hy hf hfV
    by_cases h2 : S.two
    · rw [ρ.cv_eq_zero (S.last_two h2).1, ρ.cv_congr (S.last_two h2).2, ρ.cv_add]
      change _ + 0 ≤ ρ.cv (S.s J) y + ρ.cv (S.s J) y
      exact add_le_add_right (ρ.cv_pos _ y hy) _
    · have h3 : ρ.cv (S.V J) y = ρ.cv (S.s J) y + ρ.cv (S.P + S.P') (ρ.cv (S.V J) y) := by
        have h4 : ρ.cv (S.V J) = ρ.cv (S.s J) + ρ.cv (S.P + S.P') * ρ.cv (S.V J) := by
          nth_rewrite 1 [ρ.cv_congr (S.last_one h2).2]
          rw [ρ.cv_add, ρ.cv_conv]
        exact congrArg (fun B : E →L[ℝ] E => B y) h4
      rw [h3]
      refine add_le_add_right ?_ _
      exact (Pos.apply_le P_le hf).trans ((ρ.cv_pos _).mono hfV)
  have h1 := (S.rows ρ hq).holes_bound S.one_le h0 hM.φ_nonneg hM.M_nonneg h hinner hlast
  have h2 := (S.rows ρ hq).total_bound S.one_le h0 hM.φ_nonneg hM.M_nonneg h hinner hlast hT1 hTJ
  refine ⟨fun i hi => ?_, fun i h3 h4 => ?_⟩
  · rw [← S.maj_rows ρ hq]; exact h1 i hi
  · rw [← S.maj_rows ρ hq]; exact h2 i h3 h4

end Majorant

/-! ### The solution with input in the first row -/

section Line
variable (φ : BInt)

/-- φ e₁. -/
def e₁ (J : ℕ) (φ : BInt) : Tab J := fun i => if (i:ℕ) = 0 then φ else 0

/-- Y = h - h⁰ for the input y φ e₁ at field z; the argument is (y, z). -/
def dh (p : ℝ × ℝ) : Tab J := S.sol (p.2, p.1 • e₁ J φ)

/-- w = l - l⁰. -/
def dw (p : ℝ × ℝ) : Tab J := fun i => S.dl (p.1 • e₁ J φ) (S.dh φ p) i

/-- ∂_y Y. -/
def rh (p : ℝ × ℝ) : Tab J := fderiv ℝ S.sol (p.2, p.1 • e₁ J φ) (0, e₁ J φ)

/-- H = Σ ∂_y Y. -/
def dH (p : ℝ × ℝ) : Tab J := fun i => S.sg (i+1) • S.rh φ p i

/-- T = Σ ∂_y w. -/
def dT (p : ℝ × ℝ) : Tab J := fun i => S.sg (i+1) • (S.KL i (S.rh φ p) + e₁ J φ i)

/-- The fillings. -/
def dq (p : ℝ × ℝ) (j : ℕ) : ℝ →ᵇ ℝ := S.fil p.2 (p.1 • e₁ J φ) (S.dh φ p) j

theorem input_contDiff : ContDiff ℝ ω fun p : ℝ × ℝ => (p.2, p.1 • e₁ J φ) :=
  contDiff_snd.prodMk (contDiff_fst.smul contDiff_const)

theorem dh_contDiff : ContDiff ℝ ω (S.dh φ) := S.sol_contDiff.comp (input_contDiff φ)

theorem dw_contDiff (i : Fin J) : ContDiff ℝ ω fun p => S.dw φ p i :=
  ((S.KL i).contDiff.comp (S.dh_contDiff φ)).add (contDiff_fst.smul contDiff_const)

theorem rh_contDiff : ContDiff ℝ ω (S.rh φ) := by
  have h : ContDiff ℝ ω (fderiv ℝ S.sol) := S.sol_contDiff.fderiv_right (by simp)
  exact (h.comp (input_contDiff φ)).clm_apply contDiff_const

theorem proj_contDiff (i : Fin J) : ContDiff ℝ ω fun Y : Tab J => Y i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J => BInt) i).contDiff

theorem dH_contDiff (i : Fin J) : ContDiff ℝ ω fun p => S.dH φ p i :=
  ((proj_contDiff i).comp (S.rh_contDiff φ)).const_smul _

theorem dT_contDiff (i : Fin J) : ContDiff ℝ ω fun p => S.dT φ p i :=
  (((S.KL i).contDiff.comp (S.rh_contDiff φ)).add contDiff_const).const_smul _

/-- ∂_y Y. -/
theorem hasDerivAt_dh (y z : ℝ) : HasDerivAt (fun y => S.dh φ (y, z)) (S.rh φ (y, z)) y := by
  have h1 : HasFDerivAt S.sol (fderiv ℝ S.sol (z, y • e₁ J φ)) (z, y • e₁ J φ) :=
    (S.sol_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (z, y • e₁ J φ)) ((0:ℝ), e₁ J φ) y := by
    have h3 : HasDerivAt (fun y : ℝ => y • e₁ J φ) (e₁ J φ) y := by
      simpa using (hasDerivAt_id y).smul_const (e₁ J φ)
    exact (hasDerivAt_const y z).prodMk h3
  exact h1.comp_hasDerivAt y h2

/-- ∂_y w = Σ T. -/
theorem hasDerivAt_dw (y z : ℝ) (i : Fin J) :
    HasDerivAt (fun y => S.dw φ (y, z) i) (S.sg (i+1) • S.dT φ (y, z) i) y := by
  have h1 := (S.KL i).hasFDerivAt.comp_hasDerivAt y (S.hasDerivAt_dh φ y z)
  have h2 : HasDerivAt (fun y : ℝ => (y • e₁ J φ) i) (e₁ J φ i) y := by
    simpa using (hasDerivAt_id y).smul_const (e₁ J φ i)
  have h3 : S.sg (i+1) • S.dT φ (y, z) i = S.KL i (S.rh φ (y, z)) + e₁ J φ i :=
    S.sg_smul_smul _ _
  rw [h3]
  exact h1.add h2

/-- H = q T. -/
theorem dH_eq (p : ℝ × ℝ) (i : Fin J) : S.dH φ p i = mulE (S.dq φ p (i+1)) (S.dT φ p i) := by
  obtain ⟨D, h1, h2⟩ := S.sol_deriv p.2 (p.1 • e₁ J φ) (e₁ J φ)
  have h3 : D = S.rh φ p := by
    have h4 : HasDerivAt (fun t : ℝ => S.dh φ (p.1 + t, p.2)) (S.rh φ p) 0 := by
      have h5 : HasDerivAt (fun y => S.dh φ (y, p.2)) (S.rh φ (p.1, p.2)) (p.1 + 0) := by
        rw [add_zero]; exact S.hasDerivAt_dh φ p.1 p.2
      exact h5.comp_const_add p.1 0
    refine h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    change S.sol _ = S.sol _
    rw [add_smul]
  rw [h3] at h2
  change S.sg (i+1) • S.rh φ p i = mulE _ (S.sg (i+1) • _)
  rw [map_smul, h2 i]
  rfl

theorem dq_fill (p : ℝ × ℝ) : S.Fill (S.dq φ p) := S.fil_fill _ _ _

theorem dw_zero (z : ℝ) : S.dw φ (0, z) = 0 := by
  have h0 : S.dh φ (0, z) = 0 := by
    refine S.F_unique (S.sol_spec _) ((S.F_zero_iff z _ 0).2 ⟨rowL_zero _, fun j _ _ x => ?_⟩)
    change (rowL j (0 : Tab J)).fn x = phi _ _
      ((S.K repE (fun j => rowL j (0 : Tab J)) j + rowL j ((0:ℝ) • e₁ J φ)).fn x)
    have h1 : S.K repE (fun j => rowL j (0 : Tab J)) j + rowL j ((0:ℝ) • e₁ J φ) = 0 := by
      simp [K]
    rw [h1, map_zero]
    exact (phi_zero _ _).symm
  funext i
  change S.KL i (S.dh φ (0, z)) + ((0:ℝ) • e₁ J φ) i = 0
  rw [h0, map_zero, zero_smul]
  exact add_zero _

/-- φ e₁ in the notation of the elimination. -/
theorem rowL_e₁ {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) : rowL j (e₁ J φ) = Rows.inp φ j := by
  rw [rowL_of _ h1 h2]
  unfold e₁ Rows.inp
  by_cases h : j = 1
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right]
    change ¬ (j - 1 = 0)
    omega

/-- T = φ e₁ + 𝒦ᵀ H in the notation of the elimination. -/
theorem dT_cpl (hsg : S.sg 1 = 1) (p : ℝ × ℝ) (i : Fin J) : S.dT φ p i =
    Rows.inp φ (i+1) + (S.rows repE (S.dq_fill φ p)).cpl (fun j => rowL j (S.dH φ p)) (i+1) := by
  have h1 : ∀ j, j ≤ J → rowL j (S.dH φ p) = S.sg j • rowL j (S.rh φ p) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [rowL_zero, rowL_zero, smul_zero]
    · rw [rowL_of _ h1 hj, rowL_of _ h1 hj]
      change S.sg (j-1+1) • _ = _
      rw [Nat.sub_add_cancel h1]
  have h2 : (S.rows repE (S.dq_fill φ p)).cpl (fun j => rowL j (S.dH φ p)) (i+1) =
      (S.rows repE (S.dq_fill φ p)).cpl (fun j => S.sg j • rowL j (S.rh φ p)) (i+1) :=
    (S.rows repE (S.dq_fill φ p)).cpl_congr (h1 _ (by omega)) (h1 _ (by omega))
      fun h => h1 _ (by omega)
  rw [h2, S.cpl_sg repE (S.dq_fill φ p) (fun j => rowL j (S.rh φ p)) (j := i+1) (by omega)
    (by omega), ← S.KL_apply, ← rowL_e₁ (J := J) φ (j := i+1) (by omega) (by omega),
    rowL_succ]
  change S.sg (i+1) • (S.KL i (S.rh φ p) + e₁ J φ i) = _
  rw [smul_add, add_comm]
  congr 1
  unfold e₁
  by_cases h : (i:ℕ) = 0
  · rw [ite_eq_left h, h, zero_add, hsg, one_smul]
  · rw [ite_eq_right h, smul_zero]

/-- The bounds for the densities. -/
theorem dens_bounds (hsg : S.sg 1 = 1) {M : BInt} (hM : S.Major repE φ M) (p : ℝ × ℝ) :
    (∀ j, j ≤ J → 0 ≤ rowL j (S.dH φ p) ∧ rowL j (S.dH φ p) ≤ S.maj repE M j) ∧
    ∀ i : Fin J, Rows.inp φ (i+1) + cvE (S.s (i+1)) (rowL i (S.dH φ p)) ≤ S.dT φ p i ∧
      S.dT φ p i ≤ S.maj repE M (i+1) := by
  have h : ∀ j, 1 ≤ j → j ≤ J → rowL j (S.dH φ p) = repE.mu (S.dq φ p j) (Rows.inp φ j +
      (S.rows repE (S.dq_fill φ p)).cpl (fun j => rowL j (S.dH φ p)) j) := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    rw [← S.dT_cpl φ hsg p i, rowL_succ, dH_eq]
    rfl
  obtain ⟨h1, h2⟩ := hM.bounds (S.dq_fill φ p) (H := fun j => rowL j (S.dH φ p)) (rowL_zero _) h
  refine ⟨h1, fun i => ?_⟩
  have h3 := h2 (i+1) (by omega) (by omega)
  rw [← S.dT_cpl φ hsg p i] at h3
  exact h3

theorem dH_norm (hsg : S.sg 1 = 1) {M : BInt} (hM : S.Major repE φ M) (p : ℝ × ℝ) (i : Fin J) :
    ‖S.dH φ p i‖ ≤ ‖M‖ := by
  have h := (S.dens_bounds φ hsg hM p).1 (i+1) (by omega)
  rw [rowL_succ] at h
  refine (norm_le_norm_of_abs_le_abs ?_).trans (S.maj_norm repE M (i+1))
  rw [abs_of_nonneg h.1]
  exact h.2.trans (le_abs_self _)

theorem dT_nonneg (hsg : S.sg 1 = 1) {M : BInt} (hM : S.Major repE φ M) (p : ℝ × ℝ) (i : Fin J) :
    0 ≤ S.dT φ p i := by
  have h := S.dens_bounds φ hsg hM p
  refine le_trans ?_ (h.2 i).1
  refine add_nonneg ?_ (cvE_pos _ _ (h.1 i (by omega)).1)
  unfold Rows.inp
  split_ifs
  · exact hM.φ_nonneg
  · exact le_rfl

theorem dT_norm (hsg : S.sg 1 = 1) {M : BInt} (hM : S.Major repE φ M) (p : ℝ × ℝ) (i : Fin J) :
    ‖S.dT φ p i‖ ≤ ‖M‖ := by
  have h := (S.dens_bounds φ hsg hM p).2 i
  refine (norm_le_norm_of_abs_le_abs ?_).trans (S.maj_norm repE M (i+1))
  rw [abs_of_nonneg (S.dT_nonneg φ hsg hM p i)]
  exact h.2.trans (le_abs_self _)

/-- |l - l⁰| ≤ |y| ‖M‖ in L¹ ∩ C_b. -/
theorem dw_norm (hsg : S.sg 1 = 1) {M : BInt} (hM : S.Major repE φ M) (y z : ℝ) (i : Fin J) :
    ‖S.dw φ (y, z) i‖ ≤ |y| * ‖M‖ := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := 0) (y := y)
    (C := ‖M‖) (fun t _ => (S.hasDerivAt_dw φ t z i).hasDerivWithinAt) (fun t _ => by
      rw [norm_smul, Real.norm_eq_abs, S.sg_abs, one_mul]
      exact S.dT_norm φ hsg hM (t, z) i) convex_univ trivial trivial
  have h2 : S.dw φ (0, z) i = 0 := by rw [dw_zero]; rfl
  rw [h2, sub_zero, sub_zero, Real.norm_eq_abs, mul_comm] at h1
  exact h1

end Line

#print axioms dens_bounds
#print axioms dw_norm
end XXZ.AnnalsGibbs.TBA.Plane.Sys
end
