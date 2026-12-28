import AnnalsGibbs.ClaudeTBAEqDens
import AnnalsGibbs.ClaudeTBAWrong

/-!
(1.6) at Δ = 1.  Section 5.2 is applied to a conjugation invariant measure on the sphere of mass
Σ_j j∫ρ_j.  The property of Lemma 5.2 is an explicit hypothesis on the potential of μ; all other steps
are proved here and in the modules imported above.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis
open LogQuad
open scoped LogQuad

theorem meas_reim : Measurable fun w : ℂ => (w.re, w.im) := by fun_prop

/-- The finite part of μ in the coordinates (Re w, Im w). -/
def mL (μ : Measure (OnePoint ℂ)) : Measure (ℝ × ℝ) := (fin μ).map fun w => (w.re, w.im)

instance (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : IsFiniteMeasure (mL μ) := by
  unfold mL; infer_instance

theorem mL_symm {μ : Measure (OnePoint ℂ)} (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) :
    (mL μ).map (fun p : ℝ × ℝ => (p.1, -p.2)) = mL μ := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1, -p.2)) := by fun_prop
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold mL
  rw [Measure.map_map hm meas_reim]
  conv_rhs => rw [← fin_conj hμ, Measure.map_map meas_reim hc]
  rfl

theorem fin_eq (μ : Measure (OnePoint ℂ)) :
    fin μ = (mL μ).map fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
  unfold mL
  rw [Measure.map_map hm meas_reim]
  have e : (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ∘ (fun w : ℂ => (w.re, w.im)) = id := by
    funext w; exact Complex.re_add_im w
  rw [e, Measure.map_id]

theorem ker_sub (x u₁ u₂ : ℝ) (w : ℂ) :
    ker (x + u₁ * Complex.I) w - ker (x + u₂ * Complex.I) w = lineHeights.Phi u₁ u₂ x (w.re, w.im) := by
  have e : ∀ u : ℝ, Real.log ‖((x:ℂ) + u * Complex.I - w) / 2‖ = ULine (x - w.re) |u - w.im| := by
    intro u
    rw [ULine_abs]
    unfold ULine
    congr 3
    apply Complex.ext <;> simp
  change (Real.log _ - _) - (Real.log _ - _) = ULine (x - w.re) |u₁ - w.im| - ULine (x - w.re) |u₂ - w.im|
  rw [e, e]; ring

theorem meas_Phi_line (u₁ u₂ x : ℝ) : Measurable (lineHeights.Phi u₁ u₂ x) := by
  have e : ∀ u : ℝ, Measurable fun p : ℝ × ℝ => ULine (x - p.1) |u - p.2| := by
    intro u
    simp only [ULine_eq]
    fun_prop
  exact (e u₁).sub (e u₂)

/-- V(x+iu₁) - V(x+iu₂) for almost every x and all heights. -/
theorem line_V_sub (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : ∀ᵐ x : ℝ, ∀ u₁ u₂ : ℝ,
    VL μ x u₁ - VL μ x u₂ = lineHeights.W (mL μ) u₁ u₂ x := by
  filter_upwards [ae_good (fin μ)] with x hx u₁ u₂
  have h1 := hx.2 u₁
  have h2 := hx.2 u₂
  change V μ (x + u₁ * Complex.I) - V μ (x + u₂ * Complex.I) = ∫ p, lineHeights.Phi u₁ u₂ x p ∂(mL μ)
  unfold mL
  rw [V_eq h1, V_eq h2, ← integral_sub h1 h2,
    integral_map meas_reim.aemeasurable (meas_Phi_line u₁ u₂ x).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun w => ker_sub x u₁ u₂ w)

section
variable {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] {H ρ : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ}

theorem line_identify (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (hν : μ.real univ ≤ 1/2)
    (D : Densities lineModel H ρ) (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    (hI : lineHeights.Momentum H I)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) : mL μ = strM volume 1 ρ := by
  refine Heights.identify (h := lineHeights) lineJoint D hH hI (mL_symm hμ) fun n => ?_
  have h1 := line_E_zero hμ hν hH hp hlow hI hP (n₀ := n+1) (by omega)
  have h2 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))), ∀ u₁ u₂ : ℝ,
      VL μ p.1 u₁ - VL μ p.1 u₂ = lineHeights.W (mL μ) u₁ u₂ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (line_V_sub μ)
  refine ae_iter (P := fun p : ℝ × ℝ => I (n+2) p.1 p.2 = lineHeights.W (mL μ)
    (((n+1 : ℕ):ℝ) * lineHeights.t + p.2) (((n+1 : ℕ):ℝ) * lineHeights.t - p.2) p.1) ?_
  filter_upwards [h1, h2] with p a1 a2
  rw [← a2]
  unfold Heights.E at a1
  linarith

theorem strM_real {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {t : ℝ} {ρ : ℕ → X → ℝ}
    (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x)
    (hs : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ) :
    (strM μ t ρ).real univ = ∑' j : ℕ, (j:ℝ) * ∫ x, ρ j x ∂μ := by
  rw [measureReal_def, strM_univ hi h0 hs, ENNReal.toReal_ofReal]
  refine tsum_nonneg fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact mul_nonneg (Nat.cast_nonneg j) (integral_nonneg_of_ae (h0 j hj))

/-- (1.6) at Δ = 1 with the mass at infinity: μ is the string measure plus an atom at infinity. -/
theorem line_target (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (hν : μ.real univ ≤ 1/2)
    (D : Densities lineModel H ρ) (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    (hI : lineHeights.Momentum H I)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    μ = target volume 1 ρ (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) +
      μ {OnePoint.infty} • Measure.dirac OnePoint.infty ∧
    μ.real univ = (∑' j : ℕ, (j:ℝ) * ∫ x, ρ j x) + μ.real {OnePoint.infty} := by
  have h1 := line_identify hμ hν D hH hp hlow hI hP
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
  have hco : Measurable ((↑) : ℂ → OnePoint ℂ) := OnePoint.continuous_coe.measurable
  have hf : fin μ = (strM volume 1 ρ).map fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by
    rw [← h1]; exact fin_eq μ
  constructor
  · conv_lhs => rw [split μ]
    rw [hf, Measure.map_map hco hm]
    congr 1
    exact strM_map (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) 1 ρ (hco.comp hm)
  · rw [mass_split μ]
    congr 1
    rw [← strM_real D.intρ D.nonneg D.summ (t := 1), hf, measureReal_def, measureReal_def,
      Measure.map_apply hm MeasurableSet.univ, preimage_univ]

end

section Common
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ}

/-- ν' = Σ_j j∫ρ_j ≤ 1/2 for every competitor. -/
theorem densityTBA_eq {H T : ℕ → X → ℝ} (C : Competitor μ M.S.s H T) :
    densityTBA μ H T = ∑' j : ℕ, (j:ℝ) * ∫ x, (T j x - H j x) ∂μ ∧ densityTBA μ H T ≤ 1/2 := by
  have D := Densities.of_competitor C
  constructor
  · rw [D.summ.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
    unfold densityTBA
    exact tsum_congr fun j => by push_cast; rfl
  · obtain ⟨H', T', C', he⟩ := M.exists_comp C
    obtain ⟨c, hc0, _, hc⟩ := C'.exists_limit
    rw [(M.functionals_congr he).2.2, Model.dens_eq C' hc]
    linarith

variable {z b : ℝ} {l T : ℕ → X → ℝ}

theorem holes_eq (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) (n : ℕ) :
    holes l T (n+1) = M.H z b (n+1) := by
  funext x
  rw [holes, (M.solution_eq hl hT (by omega) x).1, (M.solution_eq hl hT (by omega) x).2]; rfl

variable (M) in
theorem holes_data (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) :
    (∀ n, BM (holes l T (n+1))) ∧ ∀ n x, 0 < holes l T (n+1) x :=
  ⟨fun n => by rw [holes_eq hl hT]; exact M.H_bm z b (n+1),
    fun n x => by rw [holes_eq hl hT]; exact M.H_pos z b n x⟩

variable (M) in
/-- ν' = 1/2 at z = 0. -/
theorem density_zero (hl : NonlinearTBA μ M.S.s M.g b 0 l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) : densityTBA μ (holes l T) T = 1/2 := by
  have h1 : ∀ n, holes l T (n+1) =ᵐ[μ] M.H 0 b (n+1) ∧ T (n+1) =ᵐ[μ] M.T 0 b (n+1) := fun n =>
    ⟨Eventually.of_forall fun x => congrFun (holes_eq hl hT n) x,
      Eventually.of_forall fun x => (M.solution_eq hl hT (by omega) x).2⟩
  rw [(M.functionals_congr h1).2.2, Model.dens_eq (M.equilibrium_comp 0 b) (M.mass_zero b), sub_zero]

end Common

/-- **(1.6) at Δ = 1.**  Let l, T be the solution of (4.2)-(4.4) at Δ = 1, H = q T and ρ = T - H, let I
satisfy (4.14), and let μ be a conjugation invariant measure on the sphere of mass ν = Σ_j j∫ρ_j whose
potential V has the property of Lemma 5.2 almost everywhere.  Then
μ = Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = 2k-j-1, without mass at infinity. -/
theorem strings_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ)
    (hν : μ.real univ = densityTBA volume (holes l T) T)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    μ = target volume 1 (fun j x => T j x - holes l T j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hlow := fun (K : Set ℝ) (hK : IsCompact K) => lemma_4_2_isotropic hl hT hK
  rw [← hs] at hl hT
  have C : Competitor volume lineModel.S.s (holes l T) T := equilibrium_competitor lineModel hl hT
  have hd := holes_data lineModel hl hT
  obtain ⟨e1, e2⟩ := densityTBA_eq C
  obtain ⟨h1, h2⟩ := line_target hμ (by rw [hν]; exact e2) (Densities.of_competitor C)
    hd.1 hd.2 hlow hI hP
  have h3 : μ.real {OnePoint.infty} = 0 := by rw [← e1, ← hν] at h2; linarith
  have h4 : μ {OnePoint.infty} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  rw [h4, zero_smul, add_zero] at h1
  exact h1

/-- At z = 0 the condition ν = Σ_j j∫ρ_j follows from ν ≤ 1/2. -/
theorem strings_isotropic_zero {b : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b 0 l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ] (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ)
    (hν : μ.real univ ≤ 1/2)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) 1))),
      lineHeights.Propagates (VL μ) I p.1 p.2) :
    μ = target volume 1 (fun j x => T j x - holes l T j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) := by
  refine strings_isotropic hl hT hI hμ ?_ hP
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hlow := fun (K : Set ℝ) (hK : IsCompact K) => lemma_4_2_isotropic hl hT hK
  rw [← hs] at hl hT
  have C : Competitor volume lineModel.S.s (holes l T) T := equilibrium_competitor lineModel hl hT
  have hd := holes_data lineModel hl hT
  obtain ⟨e1, e2⟩ := densityTBA_eq C
  obtain ⟨_, h2⟩ := line_target hμ hν (Densities.of_competitor C)
    hd.1 hd.2 hlow hI hP
  have e3 : densityTBA volume (holes l T) T = 1/2 := density_zero lineModel hl hT
  rw [← e1, e3] at h2
  have := measureReal_nonneg (μ := μ) (s := {OnePoint.infty})
  rw [e3]; linarith

#print axioms strings_isotropic
#print axioms strings_isotropic_zero
end XXZ.AnnalsGibbs.TBA.Axis
