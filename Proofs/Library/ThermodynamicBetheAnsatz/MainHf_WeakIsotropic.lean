import AnnalsGibbs.ClaudeTBAMainHe
import AnnalsGibbs.ClaudeTBAMainHt
import AnnalsGibbs.ClaudeTBAMainB2

/-!
Theorem A(i) for Δ ≥ 1 in the notation of `ClaudeTBAMainA` and `ClaudeTBAMainH`: the functions I_D of (3.16), the Baxter
polynomials and the input (3.15) are carried over to the functions used in the proof.  The statements are in `ClaudeTBAMainH2`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Raw Axis Lim Regime

universe u

/-! ### The functions I_D -/

section Line
variable {l T : ℕ → ℝ → ℝ} {b z : ℝ}

theorem data_line (hl : Class44 z l ∧ Eq42 sLin 1 b l) (hT : BddRows T ∧ Eq43 sLin l T) {I : ℕ → ℝ → ℝ → ℝ}
    (h1 : ∀ x y, I 1 x y = 0)
    (h2 : ∀ n, 1 ≤ n → NormalData 1 (fun x => 2 * ∫ y, sLin (x - y) * (aLin n y - hole l T n y)) (I (n+1))) :
    lineHeights.Momentum (holes l T) I := by
  have hH : ∀ n, BM (holes l T (n+1)) := fun n => (line_holes (nonlinear_iff.2 hl) (linear_iff.2 hT) n).2
  refine (dataLine_iff hH).1 ⟨h1, fun n => (h2 (n+1) (by omega)).harm, fun n => (h2 (n+1) (by omega)).zero, fun n x => ?_⟩
  have h3 := (h2 (n+1) (by omega)).normal x
  rwa [lineModel.XAx_eq (by omega) (hH n), HalfKernel.cv_swap, ← sLin_eq]

end Line

section Circle
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → Circ → ℝ} {b z : ℝ}

theorem data_circ (hl : Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l)
    (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T) {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (h2 : ∀ n, 1 ≤ n → NormalData (Real.arcosh Δ) (fun x : ℝ => 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) *
      (aCir (Real.arcosh Δ) n y - hole l T n y)) (I (n+1))) :
    (circHeights Δ hΔ).Momentum (holes l T) ((circHeights Δ hΔ).IM (holes l T)) ∧
      ∀ D, 1 ≤ D → ∀ (x : ℝ) {y : ℝ}, |y| < Real.arcosh Δ → I D x y = (circHeights Δ hΔ).IM (holes l T) D (x : Circ) y := by
  rw [sCir_eq] at hl hT h2
  have hl' := nonlinear_iff.2 hl
  have hT' := linear_iff.2 hT
  have hH : ∀ n, Continuous (holes l T (n+1)) := fun n => circ_holes hΔ hl' hT' n
  have hb : ∀ n, BM (holes l T (n+1)) := fun n => (Reg.of_circ (hH n)).bm
  have hM := (circHeights Δ hΔ).IM_momentum hb
  have hD := (dataCirc_iff hΔ hH).2 hM
  refine ⟨hM, fun D hD1 x y hy => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hD1
  rcases n with _ | n
  · rw [zero_add, h1, hD.one]
  · refine (h2 (n+1) (by omega)).unique (Real.arcosh_pos hΔ) ⟨hD.harm n, fun x => hD.zero n x, fun x => ?_⟩ x hy
    have h3 := hD.normal n (x : Circ)
    rwa [(circleModel Δ hΔ).XAx_eq (by omega) (hb n), HalfKernel.cv_swap] at h3

end Circle

/-! ### The Baxter polynomials -/

theorem Qline_eq {m : ℕ} (r : Fin m → ℂ ⊕ Unit) : Qline (fun i => toSph (r i)) = rational.Q r := by
  have h : ∀ (v : ℂ) (y : ℂ ⊕ Unit), ((toSph y).elim 1 fun w' => (v - w') / 2) =
      Sum.elim (fun x => rational.s ((v - x) / 2)) (fun e => rational.atE e v) y := by rintro v (x | a) <;> rfl
  exact funext fun v => Finset.prod_congr rfl fun i _ => h v (r i)

theorem Qcirc_eq {Δ : ℝ} {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : Qcirc r = (trigonometric Δ).Q r := by
  have h : ∀ (v : ℂ) (y : ℂ ⊕ Bool), facC v y =
      Sum.elim (fun x => (trigonometric Δ).s ((v - x) / 2)) (fun e => (trigonometric Δ).atE e v) y := by
    rintro v (x | a)
    · rfl
    · change Complex.exp (cond a 1 (-1) * (Complex.I * v / 2)) =
        Complex.exp (if a then Complex.I * v / 2 else -(Complex.I * v / 2))
      cases a <;> simp
  exact funext fun v => Finset.prod_congr rfl fun i _ => h v (r i)

/-! ### Theorem A(i), (ii) -/

section Laws
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m : ∀ n, Ω n → ℕ}

theorem weak_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData 1 (fun x => 2 * ∫ y, sLin (x - y) * (aLin n y - hole (l z b) (T z b) n y)) (I (n+1)))
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} (hw : rational.ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → rational.Limit315A P e w D 0 1 (I D)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - hole (l z b) (T z b) j x)) ν ∧
    rational.RootsConverge P e w (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1)
      fun j x => T z b j x - hole (l z b) (T z b) j x) := by
  have hl' := fun z b => nonlinear_iff.2 (hl z b)
  have hT' := fun z b => linear_iff.2 (hT z b)
  have C : Competitor volume lineModel.S.s (holes (l z b) (T z b)) (T z b) :=
    equilibrium_competitor lineModel (by rw [← sLin_eq]; exact hl' z b) (by rw [← sLin_eq]; exact hT' z b)
  simp only [pressureP_eq] at hd
  have h315 := limitAB_of (R := rational) lineHeights rfl (pr := id) (fun x u => rfl) (mX := volume)
    (fun A => le_of_eq (by rw [Measure.volume_eq_prod])) differentiable_id (differentiable_const _) rfl one_ne_zero
    ⟨1, one_ne_zero⟩ (I := I) h
  have e1 : ((rational.t : ℝ) : ℂ) * Complex.I = Complex.I := by
    change ((1:ℝ):ℂ) * Complex.I = _
    rw [Complex.ofReal_one, one_mul]
  rw [e1] at h315
  have A := thmA_isotropic_ends (fun L => P (L-2)) hz hl' hT' hd (data_line (hl z b) (hT z b) hI1 hI)
    e (fun L ω i => toSph (w (L-2) ω i)) (fun L ω => hw.line _ ω) hν.shift (by simp only [Qline_eq]; exact h315)
  exact ⟨A.1, roots_line (Dn.of_competitor (M := lineModel) C) A.2⟩

theorem limit_circ {Δ : ℝ} (hΔ : 1 < Δ) {I : ℕ → Circ → ℝ → ℝ} {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
    (h : ∀ D, 1 ≤ D → (trigonometric Δ).Limit315A P e w D 0 (Real.arcosh Δ) fun x y => I D (x : Circ) y) :
    LimitAB (circHeights Δ hΔ) (fun L => P (L-2)) I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused ((e.toEnds L).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (w (L-2) ω)) (Real.arcosh Δ) := by
  have h1 : ∀ A : Set (ℝ × ℝ), ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume) A ≤ volume A := fun A => by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl A
  have h2 : (trigonometric Δ).c 0 ≠ 0 := by change Complex.cos 0 ≠ 0; rw [Complex.cos_zero]; exact one_ne_zero
  have h3 : ∃ v, (trigonometric Δ).s v ≠ 0 :=
    ⟨((π/2 : ℝ) : ℂ), by change Complex.sin _ ≠ 0; rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp⟩
  have h315 := limitAB_of (R := trigonometric Δ) (circHeights Δ hΔ) rfl (pr := fun x : ℝ => (x : Circ)) (fun x u => rfl) h1
    Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero h2 h3 h
  simp only [Qcirc_eq (Δ := Δ)]
  exact h315

theorem roots_axis {Δ t : ℝ} {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ρ : ℕ → Circ → ℝ}
    (hD : Dn volume (fun j : ℕ => j) ρ) (hρ : ∀ j, 1 ≤ j → Measurable (ρ j))
    (h : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ w (L-2) ω)) -
        ∫ q, f (zeta q) ∂(Axis.target volume t ρ (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0)) :
    (trigonometric Δ).RootsConverge P e w ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * t)
      fun j x => ρ j (x : Circ)) := roots_circ hD hρ h

theorem dens_circ {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → Circ → ℝ} {b z : ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    Dn volume (fun j : ℕ => j) (fun j x => T j x - holes l T j x) ∧ ∀ j, 1 ≤ j → Measurable fun x => T j x - holes l T j x := by
  refine ⟨Dn.of_competitor (M := circleModel Δ hΔ) (equilibrium_competitor (circleModel Δ hΔ) hl hT), fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (hT.meas (n+1) (by omega)).sub (circ_holes hΔ hl hT n).measurable

theorem weak_circ {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I)
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw : (trigonometric Δ).ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → (trigonometric Δ).Limit315A P e w D 0 (Real.arcosh Δ) fun x y => I D (x : Circ) y) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ w (L-2) ω)) -
        ∫ q, f (zeta q) ∂(Axis.target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) :=
  thmA_easyAxis_ends (fun L => P (L-2)) hz hΔ hl hT hd hI e (fun L => w (L-2)) (fun L ω => hw.circ _ ω) hν.shift
    (limit_circ hΔ h)

theorem weak_circ2 {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I)
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw : (trigonometric Δ).ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → (trigonometric Δ).Limit315A P e w D 0 (Real.arcosh Δ) fun x y => I D (x : Circ) y) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    (trigonometric Δ).RootsConverge P e w ((trigonometric Δ).target (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
      fun j x => T z b j (x : Circ) - holes (l z b) (T z b) j (x : Circ)) :=
  have A := weak_circ hΔ hl hT hz hd hI hw hν h
  ⟨A.1, roots_axis (ρ := fun j x => T z b j x - holes (l z b) (T z b) j x) (dens_circ hΔ (hl z b) (hT z b)).1
    (dens_circ hΔ (hl z b) (hT z b)).2 A.2⟩

theorem weak_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z) {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData (Real.arcosh Δ) (fun x : ℝ => 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) *
      (aCir (Real.arcosh Δ) n y - hole (l z b) (T z b) n y)) (I (n+1)))
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw : (trigonometric Δ).ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → (trigonometric Δ).Limit315A P e w D 0 (Real.arcosh Δ) (I D)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - hole (l z b) (T z b) j x)) ν ∧
    (trigonometric Δ).RootsConverge P e w ((trigonometric Δ).target (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => T z b j x - hole (l z b) (T z b) j x) := by
  obtain ⟨hM, hE⟩ := data_circ hΔ (hl z b) (hT z b) hI1 hI
  have hl' : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b) := fun z b => by
    rw [← sCir_eq]; exact nonlinear_iff.2 (hl z b)
  have hT' : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b) := fun z b => by
    rw [← sCir_eq]; exact linear_iff.2 (hT z b)
  simp only [pressureP_eq, sCir_eq] at hd
  exact weak_circ2 hΔ hl' hT' hz hd hM hw hν fun D hD => (h D hD).congr fun q hq => congrArg _ (hE D hD q.1 hq)

end Laws

#print axioms weak_isotropic
#print axioms weak_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
