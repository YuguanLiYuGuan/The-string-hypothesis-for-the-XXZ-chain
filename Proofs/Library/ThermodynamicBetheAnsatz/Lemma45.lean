import AnnalsGibbs.ClaudeTBAPlaneUniq
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-!
Lemma 4.5 (lem:plane).  For 0 < α ≤ 1/2 whose table is complete with J rows, equation (planeNL)
has a unique solution.  The functions l - l⁰, T, H are real analytic in (b, z) with values in
L¹ ∩ C_b, hence in every L^p, and they are bounded there by max(1, 1/(2πα)), up to the factor
4π |b| sin(πα) for l - l⁰.  The bounds do not depend on the number of rows.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### The inclusion in L^p -/

theorem BInt.eLpNorm_le (f : BInt) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f.fn p volume ≤ ENNReal.ofReal ‖f‖ := by
  have hm : AEStronglyMeasurable f.fn volume := (map_continuous f.fn).aestronglyMeasurable
  have hb : ∀ x, ‖f.fn x‖ₑ ≤ ENNReal.ofReal ‖f‖ := fun x => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (f.abs_le_norm x)
  by_cases hT : p = ⊤
  · subst hT
    rw [eLpNorm_exponent_top hm]
    exact essSup_le_of_ae_le _ (Eventually.of_forall hb)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hT hp
      simpa using this
    have h1 : ∫⁻ x, ‖f.fn x‖ₑ ≤ ENNReal.ofReal ‖f‖ := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm f.integrable]
      exact ENNReal.ofReal_le_ofReal f.integral_abs_le
    have h2 : ∫⁻ x, ‖f.fn x‖ₑ ^ p.toReal ≤ ENNReal.ofReal ‖f‖ ^ p.toReal := by
      have e : ∀ y : ℝ≥0∞, y ^ p.toReal = y ^ (p.toReal - 1) * y := fun y => by
        nth_rewrite 3 [← ENNReal.rpow_one y]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      calc ∫⁻ x, ‖f.fn x‖ₑ ^ p.toReal
          ≤ ∫⁻ x, ENNReal.ofReal ‖f‖ ^ (p.toReal - 1) * ‖f.fn x‖ₑ := by
            refine lintegral_mono fun x => ?_
            rw [e]
            exact mul_le_mul_left (ENNReal.rpow_le_rpow (hb x) (by linarith)) _
        _ = ENNReal.ofReal ‖f‖ ^ (p.toReal - 1) * ∫⁻ x, ‖f.fn x‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal ‖f‖ ^ (p.toReal - 1) * ENNReal.ofReal ‖f‖ := by gcongr
        _ = _ := (e _).symm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hT hm]
    calc _ ≤ (ENNReal.ofReal ‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow h2 (by positivity)
      _ = _ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]

theorem BInt.memLp (f : BInt) {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp f.fn p volume :=
  (f.eLpNorm_le hp).trans_lt ENNReal.ofReal_lt_top

/-- The inclusion of L¹ ∩ C_b in L^p, 1 ≤ p ≤ ∞, of norm at most one. -/
def BInt.toLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : BInt →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (f.memLp hp.out).toLp f.fn
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    change ‖(f.memLp hp.out).toLp f.fn‖ ≤ _
    rw [Lp.norm_toLp, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (f.eLpNorm_le hp.out)

theorem BInt.toLp_ae (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : BInt) : BInt.toLp p f =ᵐ[volume] f.fn :=
  (f.memLp hp.out).coeFn_toLp

theorem BInt.toLp_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : BInt) : ‖BInt.toLp p f‖ ≤ ‖f‖ := by
  have h := (BInt.toLp p).le_opNorm f
  refine h.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### The lemma -/

variable {α : ℝ} {J : ℕ}

theorem Adm.W_analytic (h : Adm α J) (j : ℕ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => Sys.rowL j (h.W p)) univ :=
  ((Sys.rowL (J := J) j).contDiff.comp (contDiff_pi.2 fun i => h.W_contDiff i)).analyticOnNhd

theorem Adm.T_analytic (h : Adm α J) (j : ℕ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => Sys.rowL j (h.T p)) univ :=
  ((Sys.rowL (J := J) j).contDiff.comp (contDiff_pi.2 fun i => h.T_contDiff i)).analyticOnNhd

theorem Adm.H_analytic (h : Adm α J) (j : ℕ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => Sys.rowL j (h.H p)) univ :=
  ((Sys.rowL (J := J) j).contDiff.comp (contDiff_pi.2 fun i => h.H_contDiff i)).analyticOnNhd

/-- The constants l⁰ are real analytic in z. -/
theorem lP0_analytic (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    AnalyticOnNhd ℝ (fun z => lP0 α z j) univ := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  suffices h : ContDiff ℝ ω fun z => lP0 α z j from h.analyticOnNhd
  unfold lP0 Step.refE Step.refL
  split_ifs
  · exact ((chi_contDiff _).div (chi_contDiff _) fun z => (chi_pos z hv).ne').log
      fun z => (div_pos (chi_pos z hu) (chi_pos z hv)).ne'
  · exact (((chi_contDiff _).mul (chi_contDiff _)).div ((chi_contDiff _).pow 2)
      fun z => (pow_pos (chi_pos z hv) 2).ne').log
      fun z => (div_pos (mul_pos (chi_pos z hu) (chi_pos z (by omega)))
        (pow_pos (chi_pos z hv) 2)).ne'

/-- The bound is uniform for α in compact subsets of (0, 1/2]. -/
theorem bdC_anti {α₀ α : ℝ} (h0 : 0 < α₀) (h : α₀ ≤ α) : bdC α ≤ bdC α₀ := by
  unfold bdC
  have : 1 / (2*π*α) ≤ 1 / (2*π*α₀) := by
    have := Real.pi_pos
    gcongr
  exact max_le_max le_rfl this

/-- Lemma 4.5.  Let 0 < α ≤ 1/2 and let the table of α be complete with J rows. -/
theorem lemma_4_5 (h : Complete α J) :
    ∃ w T H : ℕ → ℝ × ℝ → BInt,
      -- existence
      (∀ b z, PlaneSol α J b z (fun j x => lP0 α z j + (w j (b, z)).fn x)
        (fun j x => (T j (b, z)).fn x) (fun j x => (H j (b, z)).fn x)) ∧
      -- uniqueness for l - l⁰ in L² ∩ L^∞ and T in L²
      (∀ b z, ∀ l' T' H' : ℕ → ℝ → ℝ,
        (∀ j, 1 ≤ j → j ≤ J → MemLp (fun x => l' j x - lP0 α z j) 2 ∧
          MemLp (fun x => l' j x - lP0 α z j) ⊤ ∧ MemLp (T' j) 2) →
        (∀ j, 1 ≤ j → j ≤ J → (∀ᵐ x, l' j x =
            (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
              KP α J (fun i y => hP α z i (l' i y)) j x) ∧
          (∀ᵐ x, T' j x = (if j = 1 then sP α x else 0) + KPt α J H' j x) ∧
          ∀ᵐ x, H' j x = qP α z j (l' j x) * T' j x) →
        ∀ j, 1 ≤ j → j ≤ J → l' j =ᵐ[volume] (fun x => lP0 α z j + (w j (b, z)).fn x) ∧
          T' j =ᵐ[volume] (T j (b, z)).fn ∧ H' j =ᵐ[volume] (H j (b, z)).fn) ∧
      -- joint real analyticity in (b, z) with values in L¹ ∩ C_b, and of the constants l⁰ in z
      (∀ j, AnalyticOnNhd ℝ (w j) univ ∧ AnalyticOnNhd ℝ (T j) univ ∧ AnalyticOnNhd ℝ (H j) univ) ∧
      (∀ j, 1 ≤ j → AnalyticOnNhd ℝ (fun z => lP0 α z j) univ) ∧
      -- positivity, the derivative in b and the bounds
      ∀ b z j, 1 ≤ j → j ≤ J →
        (∀ x, 0 < (T j (b, z)).fn x ∧ 0 < (H j (b, z)).fn x) ∧
        HasDerivAt (fun b => w j (b, z))
          ((4 * π * Real.sin (π * α) * (row α j).σ) • T j (b, z)) b ∧
        ‖T j (b, z)‖ ≤ max 1 (1 / (2*π*α)) ∧ ‖H j (b, z)‖ ≤ max 1 (1 / (2*π*α)) ∧
        ‖w j (b, z)‖ ≤ 4 * π * Real.sin (π * α) * max 1 (1 / (2*π*α)) * |b| := by
  refine ⟨fun j p => Sys.rowL j (h.toAdm.W p), fun j p => Sys.rowL j (h.toAdm.T p),
    fun j p => Sys.rowL j (h.toAdm.H p), fun b z => h.planeSol b z, ?_, fun j =>
    ⟨h.toAdm.W_analytic j, h.toAdm.T_analytic j, h.toAdm.H_analytic j⟩,
    fun j hj => lP0_analytic α hj, fun b z j h1 h2 => ?_⟩
  · intro b z l' T' H' hm he j h1 h2
    have cast : ∀ {j : ℕ}, (j:ℕ∞) ≤ (J:ℕ∞) → j ≤ J := fun h => by exact_mod_cast h
    exact h.unique (b := b) (z := z) ⟨fun j h1 h2 => LL.of_top (hm j h1 (cast h2)).2.1,
      fun j h1 h2 => LL.of_two (hm j h1 (cast h2)).2.2, fun j h1 h2 => (he j h1 (cast h2)).1,
      fun j h1 h2 => (he j h1 (cast h2)).2.1, fun j h1 h2 => (he j h1 (cast h2)).2.2⟩ h1 h2
  · refine ⟨fun x => h.toAdm.pos_t b z j h1 h2 x, ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    simp only [Sys.rowL_succ]
    exact ⟨h.toAdm.hasDerivAt_W b z i, h.toAdm.T_norm _ i, h.toAdm.H_norm _ i,
      h.toAdm.W_norm b z i⟩

/-- For rational α in (0, 1/2] the table is complete, so that Lemma 4.5 applies. -/
theorem lemma_4_5_table (p s : ℕ) (hs : 0 < s) (h0 : (0:ℝ) < p / s) (h : (p:ℝ) / s ≤ 1/2) :
    ∃ J, Complete (p / s : ℝ) J := exists_complete p s hs rfl h0 h

#print axioms lemma_4_5
end XXZ.AnnalsGibbs.TBA.Plane
end
