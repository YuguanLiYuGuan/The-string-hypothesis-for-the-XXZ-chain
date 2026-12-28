import AnnalsGibbs.ClaudeTBAPotK

/-!
(5.2) of 09_segments.tex at Δ = 1: weak convergence on the sphere implies convergence of the potentials in L¹ on
bounded sets, with the potential V and the kernel 𝓛 of Lemma 5.3.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open scoped LogQuad

/-- The box of side 2R in the coordinates (Re w, Im w). -/
def box (R : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))

instance (R : ℝ) : IsFiniteMeasure (box R) := by unfold box; infer_instance

/-- w = x + iu. -/
def wL (q : ℝ × ℝ) : ℂ := (q.1:ℂ) + q.2 * Complex.I

theorem wL_meas : Measurable wL := by unfold wL; fun_prop
theorem wL_re (q : ℝ × ℝ) : (wL q).re = q.1 := by simp [wL]
theorem wL_norm {R : ℝ} {q : ℝ × ℝ} (h1 : q.1 ∈ Icc (-R) R) (h2 : q.2 ∈ Icc (-R) R) : ‖wL q‖ ≤ 2 * R := by
  unfold wL
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := abs_le.2 h1
  have a2 := abs_le.2 h2
  linarith

theorem comp2 {Z : Type*} [MeasurableSpace Z] {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) {a b : Z → ℂ}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun z => f (a z) (b z) := hf.comp (ha.prodMk hb)

def kL0 (q : ℝ × ℝ) (p : OnePoint ℂ) : ℝ := p.elim 0 (LogQuad.ker (wL q))
def kLr (n : ℕ) (q : ℝ × ℝ) (p : OnePoint ℂ) : ℝ := p.elim 0 (kerR (eps n) (wL q))

theorem kL0_meas : Measurable fun s : (ℝ × ℝ) × OnePoint ℂ => kL0 s.1 s.2 :=
  meas_elim₀ (f := fun q : ℝ × ℝ => LogQuad.ker (wL q)) 
    (comp2 (f := LogQuad.ker) LogQuad.measurable_ker (a := fun s : (ℝ × ℝ) × ℂ => wL s.1) (b := fun s : (ℝ × ℝ) × ℂ => s.2)
      (wL_meas.comp measurable_fst) measurable_snd)

theorem kLr_meas (n : ℕ) : Measurable fun s : (ℝ × ℝ) × OnePoint ℂ => kLr n s.1 s.2 :=
  meas_elim₀ (f := fun q : ℝ × ℝ => kerR (eps n) (wL q)) 
    (comp2 (f := kerR (eps n)) (kerR_meas (eps n)) (a := fun s : (ℝ × ℝ) × ℂ => wL s.1) (b := fun s : (ℝ × ℝ) × ℂ => s.2)
      (wL_meas.comp measurable_fst) measurable_snd)

theorem box_mem (R : ℝ) : ∀ᵐ q ∂(box R), q.1 ∈ Icc (-R) R ∧ q.2 ∈ Icc (-R) R := by
  unfold box
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq using hq

theorem kLr_bound (R : ℝ) (n : ℕ) : ∀ᵐ q ∂(box R), ∀ p, |kLr n q p| ≤ |Real.log ((1 + 2*R)/eps n + 1)| := by
  filter_upwards [box_mem R] with q hq p
  induction p using OnePoint.rec with
  | infty => simp [kLr]
  | coe w => exact (kerR_bound (eps_pos n) (eps_le n) (wL_norm hq.1 hq.2) w).trans (le_abs_self _)

theorem kL_err (R : ℝ) (n : ℕ) (p : OnePoint ℂ) : ∫⁻ q, ENNReal.ofReal |kL0 q p - kLr n q p| ∂(box R) ≤ etaL R n := by
  induction p using OnePoint.rec with
  | infty => simp [kL0, kLr]
  | coe w' =>
    have h1 : ∀ q : ℝ × ℝ, q.1 ≠ w'.re → ENNReal.ofReal |kL0 q w' - kLr n q w'| ≤ ENNReal.ofReal (2 * √(eps n/|q.1 - w'.re|)) := by
      intro q hq
      refine ENNReal.ofReal_le_ofReal ?_
      have := ker_sub_kerR (eps_pos n).le (w := wL q) (w' := w') (by rwa [wL_re])
      rwa [wL_re] at this
    have hm : Measurable fun s : ℝ × ℝ => ENNReal.ofReal |kL0 s w' - kLr n s w'| :=
      (continuous_abs.measurable.comp ((kL0_meas.comp (measurable_id.prodMk measurable_const)).sub
        ((kLr_meas n).comp (measurable_id.prodMk measurable_const)))).ennreal_ofReal
    unfold box
    rw [lintegral_prod_symm' _ hm]
    calc ∫⁻ u in Icc (-R) R, ∫⁻ x in Icc (-R) R, ENNReal.ofReal |kL0 (x, u) w' - kLr n (x, u) w'|
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal (2 * √(eps n)) * ((∫⁻ s, sqi s) + ENNReal.ofReal (2*R)) := by
          refine lintegral_mono fun u => le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) (err_interval (eps_pos n).le R w'.re)
          filter_upwards [Measure.ae_ne volume w'.re] with x hx using h1 (x, u) hx
      _ = etaL R n := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
          unfold etaL
          congr 2; ring

/-- **(5.2) at Δ = 1.**  Weak convergence on the sphere implies convergence of the potentials in L¹ on bounded sets. -/
theorem pot_line {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)} (h : Tendsto m atTop (𝓝 m₀)) (R : ℝ) :
    Tendsto (fun L => ∫⁻ p, ENNReal.ofReal |Axis.VL (m L : Measure (OnePoint ℂ)) p.1 p.2 - Axis.VL (m₀ : Measure (OnePoint ℂ)) p.1 p.2| ∂(box R))
      atTop (𝓝 0) := by
  have hmass : Tendsto (fun L => (m L).mass) atTop (𝓝 m₀.mass) := h.mass
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  have h1 : ∀ L, (m L : Measure (OnePoint ℂ)) univ ≤ ((C ⊔ m₀.mass : NNReal) : ℝ≥0∞) := fun L => by
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 ((hC (mem_range_self L)).trans le_sup_left)
  have h2 : (m₀ : Measure (OnePoint ℂ)) univ ≤ ((C ⊔ m₀.mass : NNReal) : ℝ≥0∞) := by
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 le_sup_right
  refine pot_tendsto (lam := box R) (m := fun L => (m L : Measure (OnePoint ℂ))) (m₀ := (m₀ : Measure (OnePoint ℂ))) (k := kL0) (kr := kLr)
    ENNReal.coe_ne_top h1 h2 kL0_meas kLr_meas (kLr_bound R) (kL_err R) (etaL_ne R) (etaL_lim R) fun n => Eventually.of_forall fun q => ?_
  have h3 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) (BoundedContinuousFunction.mkOfCompact ⟨kLr n q, kerR_cont (eps_pos n) (wL q)⟩)
  exact h3

#print axioms pot_line

end XXZ.AnnalsGibbs.TBA.Lim
