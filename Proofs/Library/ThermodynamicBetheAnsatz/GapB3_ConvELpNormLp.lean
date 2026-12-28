import AnnalsGibbs.ClaudeTBAGapB2
import AnnalsGibbs.ClaudeTBAScatI

/-!
The inverse of I - 𝒦q on a finite table (08_easyplane.tex:122-128, 151-153).  For a filling with 0 ≤ q_j ≤ m_j the equation
u = f + 𝒦(q u) has exactly one solution in L¹ + L^∞ for every f in this class, and one constant bounds the solution operator on
every L^p, 1 ≤ p ≤ ∞.  The same holds for the transposed equation of the densities.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Convolutions of L^p with the kernels -/

theorem LL.of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℝ → ℝ} (h : MemLp F p volume) : LL F := by
  by_cases ht : p = ∞
  · subst ht; exact LL.of_top h
  · have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hi := h.integrable_norm_rpow h0 ht
    have hr : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ht hp
    refine ⟨h.aestronglyMeasurable, 1, fun x => ‖F x‖ ^ p.toReal, hi, Eventually.of_forall fun x => ?_⟩
    change |F x| ≤ 1 + ‖F x‖ ^ p.toReal
    rw [Real.norm_eq_abs]
    rcases le_total (|F x|) 1 with h1 | h1
    · have := Real.rpow_nonneg (abs_nonneg (F x)) p.toReal
      linarith
    · have h2 : |F x| ≤ |F x| ^ p.toReal := by simpa using Real.rpow_le_rpow_of_exponent_le h1 hr
      linarith

theorem LL.bmul {F : ℝ → ℝ} (h : LL F) (q : ℝ →ᵇ ℝ) : LL fun x => q x * F x := by
  refine h.of_le ((map_continuous q).aestronglyMeasurable.mul h.1) (A := 0) (B := ‖q‖) (norm_nonneg _)
    (Eventually.of_forall fun x => ?_)
  rw [zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_right (q.norm_coe_le_norm x) (abs_nonneg _)

section Conv
variable {k F : ℝ → ℝ} {p : ℝ≥0∞} {A : ℝ}

theorem dens_le_one (hk : Den k) (hm : ∫ x, k x ≤ 1) : dens k univ ≤ 1 := by
  have := hk.finite
  have h1 := dens_real hk
  rw [← ENNReal.ofReal_toReal (measure_ne_top (dens k) univ)]
  change ENNReal.ofReal ((dens k).real univ) ≤ 1
  rw [h1, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hm

/-- |(k * F)(x)| ≤ A ‖F‖_p for a density of mass at most one bounded by A ≥ 1. -/
theorem conv_sup_Lp (hk : Den k) (hm : ∫ x, k x ≤ 1) (hA1 : 1 ≤ A) (hA : ∀ x, k x ≤ A) (h1 : 1 ≤ p)
    (hF : MemLp F p volume) (x : ℝ) : ‖conv k F x‖ₑ ≤ ENNReal.ofReal A * eLpNorm F p volume := by
  have hA2 : 1 ≤ ENNReal.ofReal A := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hA1
  have := hk.finite
  have hν := dens_le_one hk hm
  obtain ⟨G, hG⟩ : ∃ G, G = hF.aestronglyMeasurable.mk F := ⟨_, rfl⟩
  have hGm : Measurable G := by rw [hG]; exact hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hFG : F =ᵐ[volume] G := by rw [hG]; exact hF.aestronglyMeasurable.ae_eq_mk
  rw [conv_congr_ae hFG x, eLpNorm_congr_ae hFG, conv_eq hk]
  have hsm : Measurable fun y => G (x - y) := hGm.comp (measurable_const.sub measurable_id)
  by_cases ht : p = ∞
  · subst ht
    rw [eLpNorm_exponent_top hGm.aestronglyMeasurable]
    have h2 : ∀ᵐ y, ‖G (x - y)‖ₑ ≤ eLpNormEssSup G volume := by
      have h3 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae
        (ae_le_eLpNormEssSup (f := G) (μ := volume))
      exact h3
    have h4 : ∀ᵐ y ∂dens k, ‖G (x - y)‖ₑ ≤ eLpNormEssSup G volume := (withDensity_absolutelyContinuous _ _).ae_le h2
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae h4).trans ?_)
    rw [lintegral_const, mul_comm]
    exact mul_le_mul_left (hν.trans hA2) _
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
    obtain ⟨r, hr⟩ : ∃ r, r = p.toReal := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by rw [hr, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono ht h1
    have h0 : 0 < r := by linarith
    refine (ENNReal.rpow_le_rpow_iff h0).1 ?_
    refine (mcv_rpow_le (dens k) hr1 hGm x).trans ?_
    have hgm : Measurable fun y => ‖G (x - y)‖ₑ ^ r := hsm.eNorm.pow_const r
    have e1 : ∫⁻ y, ‖G (x - y)‖ₑ ^ r ∂dens k ≤ ENNReal.ofReal A * ∫⁻ y, ‖G y‖ₑ ^ r := by
      rw [lintegral_dens hk hgm]
      calc _ ≤ ∫⁻ y, ENNReal.ofReal A * ‖G (x - y)‖ₑ ^ r :=
            lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hA y)) _
        _ = _ := by
            rw [lintegral_const_mul _ hgm, lintegral_sub_left_eq_self (fun y => ‖G y‖ₑ ^ r) x]
    have e2 : ∫⁻ y, ‖G y‖ₑ ^ r = eLpNorm G p volume ^ r := by
      rw [eLpNorm_eq_eLpNorm' hp0 ht hGm.aestronglyMeasurable, ← hr, lintegral_rpow_eNorm_eq_rpow_eLpNorm' h0]
    rw [e2] at e1
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le]
    calc _ ≤ 1 * (ENNReal.ofReal A * eLpNorm G p volume ^ r) :=
          mul_le_mul' (ENNReal.rpow_le_one hν (by linarith)) e1
      _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_left ?_ _
          nth_rewrite 1 [← ENNReal.rpow_one (ENNReal.ofReal A)]
          exact ENNReal.rpow_le_rpow_of_exponent_le hA2 hr1

/-- ‖k * F‖_p ≤ ‖F‖_p for a density of mass at most one. -/
theorem conv_eLpNorm_Lp (hk : Den k) (hd : Dom k) (hm : ∫ x, k x ≤ 1) (h1 : 1 ≤ p) (ht : p ≠ ∞)
    (hF : MemLp F p volume) : eLpNorm (conv k F) p volume ≤ eLpNorm F p volume := by
  have := hk.finite
  have hν := dens_le_one hk hm
  obtain ⟨G, hG⟩ : ∃ G, G = hF.aestronglyMeasurable.mk F := ⟨_, rfl⟩
  have hGm : Measurable G := by rw [hG]; exact hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hFG : F =ᵐ[volume] G := by rw [hG]; exact hF.aestronglyMeasurable.ae_eq_mk
  have e : conv k F = mcv (dens k) G := funext fun x => by rw [conv_congr_ae hFG x, conv_eq hk]
  have hc : AEStronglyMeasurable (mcv (dens k) G) volume := by
    rw [← e]; exact ((LL.of_memLp h1 hF).conv_continuous hk hd).aestronglyMeasurable
  rw [e, eLpNorm_congr_ae hFG]
  refine (eLpNorm_mcv_le (dens k) h1 ht hGm hc).trans ?_
  calc _ ≤ 1 * eLpNorm G p volume := mul_le_mul_left hν _
    _ = _ := one_mul _

end Conv

/-! ### The spaces on which the elimination acts -/

/-- A space on which the elimination acts and which contains the convolutions of L^p. -/
structure LpRep {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (ρ : Rep E) : Prop where
  lift : ∀ {k : ℝ → ℝ}, Den k → Dom k → ∫ x, k x ≤ 1 → ∀ {A : ℝ}, 1 ≤ A → (∀ x, k x ≤ A) → ∀ {F : ℝ → ℝ} {M : ℝ≥0∞},
    M ≠ ∞ → eLpNorm F p volume ≤ M → ∃ w : E, (∀ x, ρ.fn w x = conv k F x) ∧ ‖w‖ ≤ A * M.toReal
  norm : ∀ w : E, eLpNorm (ρ.fn w) p volume ≤ ENNReal.ofReal ‖w‖

theorem toReal_enorm (a : ℝ) : ‖a‖ₑ.toReal = |a| := by rw [toReal_eNorm, Real.norm_eq_abs]

theorem lpRep_top : LpRep ∞ repB where
  lift {k} hk hd hm {A} hA1 hA {F} {M} hM hF := by
    have hFm : MemLp F ∞ volume := hF.trans_lt (lt_top_iff_ne_top.2 hM)
    obtain ⟨w, hw⟩ := (LL.of_top hFm).conv hk hd
    refine ⟨w, fun x => (hw x).symm, (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_⟩
    have h1 := (conv_sup_Lp hk hm hA1 hA le_top hFm x).trans (mul_le_mul_right hF _)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) h1
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
    rw [← hw]; exact h2
  norm w := by
    rw [eLpNorm_exponent_top (map_continuous _).aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    change ‖w x‖ₑ ≤ ENNReal.ofReal ‖w‖
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.norm_coe_le_norm w x)

theorem lpRep_lt {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (ht : p ≠ ∞) : LpRep p (repP ht) where
  lift {k} hk hd hm {A} hA1 hA {F} {M} hM hF := by
    have hFm : MemLp F p volume := hF.trans_lt (lt_top_iff_ne_top.2 hM)
    obtain ⟨w, hw⟩ := (LL.of_memLp hp.out hFm).conv hk hd
    have e : conv k F = w := funext hw
    have h3 := (conv_eLpNorm_Lp hk hd hm hp.out ht hFm).trans hF
    rw [e] at h3
    have h4 : MemLp w p volume := h3.trans_lt (lt_top_iff_ne_top.2 hM)
    refine ⟨BP.mk w h4, fun x => (hw x).symm, BP.norm_le ?_ ?_⟩
    · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      have h1 := (conv_sup_Lp hk hm hA1 hA hp.out hFm x).trans (mul_le_mul_right hF _)
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) h1
      rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
      rw [BP.fn_mk, ← hw]; exact h2
    · rw [BP.fn_mk]
      exact (ENNReal.toReal_mono hM h3).trans (le_mul_of_one_le_left ENNReal.toReal_nonneg hA1)
  norm w := by
    change eLpNorm (BP.fn w) p volume ≤ _
    rw [← ENNReal.ofReal_toReal w.memLp.ne]
    exact ENNReal.ofReal_le_ofReal w.eLpNorm_le

/-! ### The equation u = g + 𝒦(q u) in a space E -/

section Solve
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [NormedSpace ℝ E]
  [CompleteSpace E] (ρ : Rep E) {J : ℕ} {α : ℝ}

theorem K_rep (S : Sys J) (Y : ℕ → E) (j : ℕ) : ρ.fn (S.K ρ Y j) = S.K repB (fun i => ρ.fn (Y i)) j := by
  unfold Sys.K
  split_ifs <;> simp only [map_add, map_smul, ρ.fn_cv, map_zero] <;> rfl

/-- ‖𝒦Y‖ ≤ 3/2 sup ‖Y‖. -/
theorem K_le (S : Sys J) {Y : ℕ → E} {M : ℝ} (hM : 0 ≤ M) (hY : ∀ i, i ≤ J → ‖Y i‖ ≤ M) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    ‖S.K ρ Y j‖ ≤ 3 / 2 * M := by
  have hs : ∀ i f, ‖f‖ ≤ M → ‖ρ.cv (S.s i) f‖ ≤ 1 / 2 * M := fun i f hf =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((ρ.cv_norm _).trans (S.s_mass i)) hf (norm_nonneg _) (by norm_num))
  have hP : ‖ρ.cv S.P (Y j)‖ ≤ 1 / 2 * M := by
    by_cases h : S.two
    · rw [ρ.cv_eq_zero (S.last_two h).1]
      simpa using hM
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (S.P_norm ρ h) (hY j h2) (norm_nonneg _) (by norm_num))
  have hD : ‖ρ.cv (S.s (j+1) ∗ S.V (j+1)) (Y j)‖ ≤ 1 / 2 * M := by
    rw [ρ.cv_conv]
    refine hs (j+1) _ ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    calc _ ≤ 1 * M := mul_le_mul ((ρ.cv_norm _).trans (S.V_mass _)) (hY j h2) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have h3 : ‖(S.sg j * S.sg (j-1)) • ρ.cv (S.s j) (Y (j-1))‖ ≤ 1 / 2 * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, S.sg_abs, S.sg_abs, one_mul, one_mul]
    exact hs j _ (hY (j-1) (by omega))
  unfold Sys.K
  by_cases a : j = J
  · rw [ite_eq_left a]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [ite_eq_right a]
    have h4 := hs (j+1) (Y (j+1)) (hY (j+1) (by omega))
    by_cases b : S.sw j
    · rw [ite_eq_left b]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (ρ.cv (S.s (j+1)) (Y (j+1))) (ρ.cv (S.s (j+1) ∗ S.V (j+1)) (Y j))])
    · rw [ite_eq_right b, add_zero]
      exact (norm_add_le _ _).trans (by linarith)

/-- 𝒦 of the text on functions of the space E. -/
theorem KP_rep (h : Complete α J) {q : ℕ → ℝ →ᵇ ℝ} {v Y : ℕ → E} (h0 : Y 0 = 0)
    (hY : ∀ j, 1 ≤ j → j ≤ J → Y j = ρ.mu (q j) (v j)) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    KP α J (fun i y => q i y * ρ.fn (v i) y) j x = ρ.fn ((tableSys h.toAdm).K ρ Y j) x := by
  have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  have e : KP α J (fun i y => q i y * ρ.fn (v i) y) j x = KP α J (fun i y => ρ.fn (Y i) y) j x :=
    KP_congr (fun i h3 h4 y => by rw [hY i h3 (by exact_mod_cast h4), ρ.mu_apply]) h1 h2' x
  rw [e, KP_KB h.isLen h1 h2', K_rep, KB_eq h.toAdm le_rfl (by rw [h0, map_zero]) h1 h2,
    ite_eq_right fun h3 => lt_irrefl _ h3.2, add_zero]

/-- Existence and bound in E. -/
theorem solve_exists (h : Complete α J) {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys h.toAdm).Fill q) (g : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j, 1 ≤ j → j ≤ J → ‖g j‖ ≤ B) : ∃ v : ℕ → E, ∀ j, 1 ≤ j → j ≤ J →
      (∀ x, ρ.fn (v j) x = ρ.fn (g j) x + KP α J (fun i y => q i y * ρ.fn (v i) y) j x) ∧ ‖v j‖ ≤ (1 + 6 * J ^ 2) * B := by
  set S := tableSys h.toAdm with hS
  obtain ⟨Y, h0, hY⟩ := S.lin_exists ρ hq fun j => ρ.mu (q j) (g j)
  have hN : ∀ i, i ≤ J → ‖Y i‖ ≤ 4 * J ^ 2 * B := fun i hi => by
    refine (S.lin_norm ρ hq h0 hY (B := 2 * B) (fun i a b => ?_) (by positivity) i hi).trans ?_
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (ρ.mu_norm (hq.nonneg i) (hq.le_two i)) (hg i a b) (norm_nonneg _) zero_le_two)
    · have h3 : (i:ℝ) ≤ J := by exact_mod_cast hi
      calc (i:ℝ) * (2 * J * (2 * B)) ≤ J * (2 * J * (2 * B)) := by gcongr
        _ = _ := by ring
  refine ⟨fun j => g j + S.K ρ Y j, fun j h1 h2 => ⟨fun x => ?_, ?_⟩⟩
  · rw [KP_rep ρ h (v := fun j => g j + S.K ρ Y j) h0 (fun i h3 h4 => by rw [map_add]; exact hY i h3 h4) h1 h2 x, map_add]
    rfl
  · refine (norm_add_le _ _).trans ?_
    have h3 := K_le ρ S (by positivity) hN h1 h2
    have h4 := hg j h1 h2
    linarith

/-- Uniqueness of bounded continuous solutions. -/
theorem solve_unique (h : Complete α J) {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys h.toAdm).Fill q) {g : ℕ → ℝ → ℝ} {v v' : ℕ → ℝ →ᵇ ℝ}
    (hv : ∀ j, 1 ≤ j → j ≤ J → ∀ x, v j x = g j x + KP α J (fun i y => q i y * v i y) j x)
    (hv' : ∀ j, 1 ≤ j → j ≤ J → ∀ x, v' j x = g j x + KP α J (fun i y => q i y * v' i y) j x) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    v j = v' j := by
  set S := tableSys h.toAdm with hS
  set Y : ℕ → ℝ →ᵇ ℝ := fun j => if j = 0 then 0 else repB.mu (q j) (v j - v' j) with hYd
  have h0 : Y 0 = 0 := ite_eq_left rfl
  have hY1 : ∀ j, 1 ≤ j → j ≤ J → Y j = repB.mu (q j) (v j - v' j) := fun j h1 _ => ite_eq_right (by omega)
  have hd : ∀ j, 1 ≤ j → j ≤ J → v j - v' j = S.K repB Y j := fun j h1 h2 => BoundedContinuousFunction.ext fun x => by
    have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
    have e1 := KP_rep repB h (v := fun j => v j - v' j) h0 hY1 h1 h2 x
    have e2 : KP α J (fun i y => q i y * (v i - v' i) y) j x =
        KP α J (fun i y => q i y * v i y) j x - KP α J (fun i y => q i y * v' i y) j x := by
      have a1 := KP_KB h.isLen h1 h2' (fun i => q i * v i) x
      have a2 := KP_KB h.isLen h1 h2' (fun i => q i * v' i) x
      have a3 := KP_KB h.isLen h1 h2' (fun i => q i * v i - q i * v' i) x
      rw [KB_sub] at a3
      have a4 : KP α J (fun i y => q i y * (v i - v' i) y) j x = KP α J (fun i y => (q i * v i - q i * v' i) y) j x :=
        KP_congr (fun i _ _ y => mul_sub _ _ _) h1 h2' x
      rw [a4, a3, sub_apply, ← a1, ← a2]
      rfl
    change KP α J (fun i y => q i y * (v i - v' i) y) j x = S.K repB Y j x at e1
    rw [← e1, e2, sub_apply, hv j h1 h2 x, hv' j h1 h2 x]
    ring
  have hz : ∀ i, i ≤ J → Y i = 0 := fun i hi =>
    S.lin_unique repB hq (g := fun _ => 0) (Y' := fun _ => 0) h0 rfl
      (fun i a b => by rw [zero_add, ← hd i a b, hY1 i a b])
      (fun i a b => by
        have : S.K repB (fun _ => (0 : ℝ →ᵇ ℝ)) i = 0 := by
          have := K_le repB S (Y := fun _ => (0 : ℝ →ᵇ ℝ)) le_rfl (fun _ _ => by simp) a b
          rw [mul_zero] at this
          exact norm_le_zero_iff.1 this
        rw [this, map_zero, add_zero]) hi
  have h3 : S.K repB Y j = 0 := by
    have := K_le repB S (Y := Y) le_rfl (fun i hi => by rw [hz i hi, norm_zero]) h1 h2
    rw [mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact sub_eq_zero.1 ((hd j h1 h2).trans h3)

end Solve

#print axioms lpRep_lt
#print axioms lpRep_top
#print axioms solve_exists
#print axioms solve_unique
end XXZ.AnnalsGibbs.TBA.Plane
end
