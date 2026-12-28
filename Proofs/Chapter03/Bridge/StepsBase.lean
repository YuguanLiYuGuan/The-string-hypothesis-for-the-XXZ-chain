import Bridge.Rational
import Bridge.ThmAAxis
import AnnalsGibbs.ClaudeTBAGapC30
import AnnalsGibbs.ClaudeTBASplitC8

/-!
The inputs of Section 3.2 for the finite chains, in the form of the premises of the ClaudeTBA library.

The samples are the vectors of an orthonormal basis V_L of joint eigenvectors of the transfer matrices in the sector N = m_L, with
Baxter polynomials of Lemma 2.1 and their roots r_L.  The law is the Gibbs law e^{-bE} of the sector, m_L/L → ν ∈ (0,1) and
p_z(b,z) = ν - 1/2.  The chains are periodic with a twist or open with two end fields, and b is an arbitrary real number.  For
Δ = cos πα, 0 < α ≤ 1/2, for Δ = 1 and for Δ > 1 the following statements have no premise on the chain.

* `conj_*`, `hol_*`: the roots are invariant under conjugation, and the fused eigenvalues F_ij (02_spectrum.tex:300-301) are
  holomorphic without the excluded lines and given by the sums (2.8) with the Baxter polynomial (Lemma 2.1).
* `rate_*`: Proposition 3.2, first sentence: |p_D - 1| ≤ Ce^{-γL} on a compact set with probability tending to one.
* `mean_*`: E|p_D - 1| → 0 uniformly on compact sets, without the rate.  The means with the exponential rate (`mean_rate_*`),
  the bound for C_*/h_0 and the norm of the matrix 𝐩_D are in `StepsNorm.lean` and `StepsNormAxis.lean`.
* `sec_*`: the inputs of Section 3.2 for all dimensions of the table: p_D → 1 in probability, the estimate before (3.14)
  (04_inversion.tex:325-328) without its rate, and Im d_D = πf_D on the real line.  (3.14) is `split_*` in `StepsSplit.lean` and
  `StepsSplitAxis.lean`.
* `lim_*`: (3.15) in measure for the product of the law and area, with the functions I_D of (3.16): both lines for Δ < 1; for
  Δ ≥ 1 the first line, for every F_ij, i < j, in the strip about its own midline.  Both lines at the same w for Δ ≥ 1 are
  `pot_*` in `StepsSplitAxis.lean` and `lim_two_*` in `StepsSeq.lean`.
* `num`: the number of the roots divided by rL converges to ν.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Axis (Cyl conjCyl lineHeights circHeights DataLine DataCirc)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.SplitIX (interior_of_strip)
open Gibbs.Bond (pressure)
open AxPass (dRat dSin)

/-! ### The rate of Proposition 3.2 -/

section Rate
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
  {w : StringsIX.Prob.Weights ι}

/-- `Inversion.Control` contains the bound ‖F‖ ≤ 2e^{-γL/2} on K with probability tending to one. -/
theorem control_rate {U : Set ℂ} {F : ∀ L, ι L → ℂ → ℂ} {γ : ℝ} (h : Inversion.Control w.p F U γ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C γ' : ℝ, 0 < γ' ∧
      Tendsto (fun L => lawM w L {i | ¬ ∀ ζ ∈ K, ‖F L i ζ‖ ≤ C * Real.exp (-(γ' * L))}) atTop (𝓝 0) := by
  obtain ⟨hγ, -, hb⟩ := h
  refine ⟨2, γ/2, half_pos hγ, ?_⟩
  have h1 := ENNReal.tendsto_ofReal (hb K hKU hK)
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le) fun L => ?_
  have h2 : Real.exp (-(γ/2) * L) < 2 * Real.exp (-(γ/2 * L)) := by
    rw [neg_mul]; linarith [Real.exp_pos (-(γ/2 * L))]
  refine (measure_mono fun i hi => ?_).trans (lawM_le_bad (w := w) (F := F L) (K := K) h2)
  obtain ⟨ζ, h3⟩ := not_forall.1 hi
  obtain ⟨h4, h5⟩ := Classical.not_imp.1 h3
  exact ⟨ζ, h4, (not_le.1 h5).le⟩
end Rate

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ}

/-- The number of the roots divided by rL converges to ν. -/
theorem num [∀ L, Nonempty (Sector L (m L))] (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (P : ∀ L, Measure (Sector L (m L)))
    [∀ L, IsProbabilityMeasure (P L)] (e : Lim.Ends) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {_i | ε ≤ |((e.r * m L : ℕ) : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0) :=
  Bax.number (M := fun L _ => m L) P e fun ε hε => number_const hn P ε hε

/-! ### Δ = cos πα, 0 < α ≤ 1/2 -/

section EasyPlane
variable {α : ℝ} {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)

include hF hr in
/-- The roots with the losses of degree at the two ends are invariant under w ↦ conj w. -/
theorem conj_plane (L : ℕ) (i : Sector L (m L)) :
    ∃ σ : Equiv.Perm (Fin ((ends per a g).r * m L)), ∀ k, cylP (r L i (σ k)) = reflCyl (cylP (r L i k)) :=
  (Bax.Solves.plane (fixed_solves (hF L) i) (hr L i)).1

include hF hr in
/-- The fused eigenvalues F_ij(w), i < j, are holomorphic for Re w ≠ 0 and given by the sums (2.8). -/
theorem hol_plane (L : ℕ) (i : Sector L (m L)) :
    HolExt ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) (π*α) {0}
      (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) :=
  (Bax.Solves.plane (fixed_solves (hF L) i) (hr L i)).2

variable [∀ L, Nonempty (Sector L (m L))] (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L)

include hF h0 h1 hm in
/-- **Proposition 3.2, first sentence**, for the dimensions D_j, phases φ_{D_j} and strips |Im ζ| < πc_j of all rows. -/
theorem rate_plane (hi : Gibbs.Bond.Interior m) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    RateP (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (dimR α j) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (hF L) i
  rw [hM]
  intro K hK hKU
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  obtain ⟨U, -, hKU', -, γ, hγ⟩ := StringsIX.Resonance.Opp.General.product_control b
    (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) ht hF hm hi hp hd _ (hK.image h2)
    (((maps_phase (parityD α j) (π * (row α j).c)).mono_left hKU).image_subset)
  obtain ⟨C, γ', hγ', h3⟩ := control_rate hγ (hK.image h2) hKU'
  refine ⟨C, γ', hγ', h3.congr fun L => ?_⟩
  change gibbs per (π*α) a g V b L _ = _
  congr 1
  ext i
  simp only [mem_ofPred_eq, forall_mem_image]
  refine not_congr (forall_congr' fun ζ => imp_congr_right fun _ => ?_)
  rw [Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) ((hQ L i).fused_pi 0 (M+2))
    ((hQ L i).fused_pi 1 (M+2+1))) hk, ← prod_eq]
  rfl

include hF h0 h1 hm in
/-- **E|p_D - 1| → 0** uniformly on compact sets, for all rows, without the rate; with the rate: `mean_rate_plane`. -/
theorem mean_plane (hi : Gibbs.Bond.Interior m) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    EstM (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (dimR α j) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (hF L) i
  rw [hM]
  have h2 := mean_zero (StringsIX.SplitIX.thermal_product b ht hF hm hi hp hd)
    (g := fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I) (by fun_prop) (maps_phase (parityD α j) _)
  intro K hK hKU
  refine (h2 K hK hKU).congr fun L => ?_
  refine iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun i => ?_
  dsimp only
  rw [Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) ((hQ L i).fused_pi 0 (M+2))
    ((hQ L i).fused_pi 1 (M+2+1))) hk, ← prod_eq]

variable (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)

include hF h0 h1 hm hν hν' hn hz in
/-- **The inputs of Section 3.2 for all rows** of the table: p_D → 1 uniformly on compact sets in probability, the estimate before
(3.14) without its rate, and Im d_D = πf_D on the real line, with the holomorphic functions d_D = `dMean`. -/
theorem sec_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    SecEst (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (fun L => (ends per a g).r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (dMean (dimR α j - 2) (π*α) (parityD α j) b z) :=
  secEst_row h0 h1 hj hj2 hF hm (clusters b z _) hν hν' hn hz
    ((Rows.mid_iff (isLen_len h0 h1)).1 (mid428 h0 h1 (isLen_len h0 h1)) j hj hj2)

include hF hr h0 h1 hm hν hν' hn hz in
/-- **(3.15) in measure**, both lines, for all rows, with the functions I_{D_j} of (3.16), (4.28). -/
theorem lim_plane {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I j)) :
    LimitABp (len α) α I (gibbs per (π*α) a g V b) (fun L => (((ends per a g).r * L : ℕ) : ℝ)) fun L i =>
      fused ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L i)) (π*α) :=
  limitABp_of_est _ (isLen_len h0 h1) b z _ (ends_unit per a g) r (conj_plane hF hr) (hol_plane hF hr)
    (fun _ h2 h3 => sec_plane hF h0 h1 hm hν hν' hn hz h2 h3) hI
end EasyPlane

/-! ### Δ = 1 -/

section Isotropic
variable {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ}
  (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w)

include hF hr in
/-- The roots with the losses of degree at ∞ are invariant under w ↦ conj w. -/
theorem conj_isotropic (L : ℕ) (i : Sector L (m L)) :
    ∃ σ : Equiv.Perm (Fin ((ends per a g).r * m L)), ∀ k, r L i (σ k) = OnePoint.map (starRingEnd ℂ) (r L i k) := by
  obtain ⟨C, hC, h1⟩ := hr L i
  exact Bax.conj_line ((hF L).solves_rat i).real hC h1

include hF hr in
/-- The fused eigenvalues F_ij(w), i < j, are holomorphic for Re w ≠ 0 and given by the sums (2.8). -/
theorem hol_isotropic (L : ℕ) (i : Sector L (m L)) :
    HolExt ((ends per a g).h id (fun _ => 1) Complex.I L) (Qline (r L i)) 1 {0}
      (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) := by
  obtain ⟨C, hC, h1⟩ := hr L i
  exact ((hF L).solves_rat i).hol_line hC h1

variable [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L)

include hF hm in
/-- **Proposition 3.2, first sentence**, at Δ = 1, D ≥ 2. -/
theorem rate_isotropic (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    RateP (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  intro K hK hKU
  obtain ⟨W, -, h2, -, γ, h3⟩ := control_isotropic b (fun L => (hF L).joint) hm hi M K hK hKU
  obtain ⟨C, γ', hγ', h4⟩ := control_rate h3 hK h2
  refine ⟨C, γ', hγ', h4.congr fun L => ?_⟩
  simp only [(quot_wron_rat per M L a g _ _).1]
  rfl

include hF hm in
/-- **E|p_D - 1| → 0** uniformly on compact sets at Δ = 1, D ≥ 2, without the rate; with the rate: `mean_rate_isotropic`. -/
theorem mean_isotropic (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    EstM (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have h1 := mean_zero (inMean_isotropic b (fun L => (hF L).joint) hm hi M) (g := fun ζ => ζ) continuousOn_id (mapsTo_id _)
  intro K hK hKU
  refine (h1 K hK hKU).congr fun L => ?_
  simp only [(quot_wron_rat per M L a g _ _).1]
  rfl

variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)

include hF hm hl hT hν hν' hn hz in
/-- **The inputs of Section 3.2 for all D ≥ 2** at Δ = 1: p_D → 1 uniformly on compact sets in probability, the estimate before
(3.14) without its rate, and Im d_D = πf_D on the real line, with the holomorphic functions d_D = `AxPass.dRat`. -/
theorem sec_isotropic {D : ℕ} (hD : 2 ≤ D) :
    SecEst (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (fun L => (ends per a g).r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (dRat b z D) :=
  have h2 := AxPass.der_dRat (fun L => (hF L).joint) hm hν hν' hn hz hD
  ⟨estP_isotropic b (fun L => (hF L).joint) hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD, h2.1, h2.2,
    fun _ hx => PairAxis.im_dRat (hl z) (hT z) hD hx b⟩

omit [∀ L, Nonempty (Sector L (m L))] in
include hl hT in
/-- The functions I_D of (3.16) exist. -/
theorem data_isotropic (b z : ℝ) : ∃ I, DataLine (lineModel.XAx (holes (l z b) (T z b))) I :=
  ⟨_, (Axis.dataLine_iff fun n => (Axis.line_holes (hl z b) (hT z b) n).2).2
    (lineHeights.IM_momentum fun n => (Axis.line_holes (hl z b) (hT z b) n).2)⟩

include hF hr hm hl hT hν hν' hn hz in
/-- **(3.15), first line, in measure** at Δ = 1 for every F_ij, i < j, in the strip about its midline, with the functions I_D of
(3.16).  Both lines at the same w: `lim_two_isotropic`, `pot_isotropic`. -/
theorem lim_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) :
    LimitAB lineHeights (gibbsD 1 per a g V b) I id volume (fun L => (((ends per a g).r * L : ℕ) : ℝ)) fun L i =>
      fused ((ends per a g).h id (fun _ => 1) Complex.I L) (Qline (r L i)) 1 :=
  limitAB_isotropic _ _ (ends_unit per a g) r (conj_isotropic hF hr) (hol_isotropic hF hr)
    (fun _ hD => sec_isotropic hF hm hl hT hν hν' hn hz hD) hI
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w)

include hF hr in
/-- The roots with the losses of degree at the two ends are invariant under w ↦ conj w. -/
theorem conj_easyAxis (L : ℕ) (i : Sector L (m L)) :
    ∃ σ : Equiv.Perm (Fin ((ends per a g).r * m L)), ∀ k, cyl (r L i (σ k)) = conjCyl (cyl (r L i k)) := by
  obtain ⟨C, hC, h1⟩ := hr L i
  exact Bax.conj_circ ((hF L).solves_sin i).real hC h1

include hF hr in
/-- The fused eigenvalues F_ij(w), i < j, are holomorphic for Re w ∉ πℤ and given by the sums (2.8). -/
theorem hol_easyAxis (L : ℕ) (i : Sector L (m L)) :
    HolExt ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L i)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) := by
  obtain ⟨C, hC, h1⟩ := hr L i
  exact ((hF L).solves_sin i).hol_circ hC h1

variable [∀ L, Nonempty (Sector L (m L))] (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L)

include hF hΔ hm in
/-- **Proposition 3.2, first sentence**, at Δ > 1, D ≥ 2. -/
theorem rate_easyAxis (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    RateP (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  intro K hK hKU
  obtain ⟨W, -, h2, -, γ, h3⟩ := control_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm hi M K hK hKU
  rw [Real.cosh_arcosh hΔ.le] at h3
  obtain ⟨C, γ', hγ', h4⟩ := control_rate h3 hK h2
  refine ⟨C, γ', hγ', h4.congr fun L => ?_⟩
  simp only [(quot_wron_sin per M L (Real.arcosh Δ) a g _ _).1]
  rfl

include hF hΔ hm in
/-- **E|p_D - 1| → 0** uniformly on compact sets at Δ > 1, D ≥ 2, without the rate; with the rate: `mean_rate_easyAxis`. -/
theorem mean_easyAxis (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    EstM (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have h0 := inMean_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm hi M
  rw [Real.cosh_arcosh hΔ.le] at h0
  have h1 := mean_zero h0 (g := fun ζ => ζ) continuousOn_id (mapsTo_id _)
  intro K hK hKU
  refine (h1 K hK hKU).congr fun L => ?_
  simp only [(quot_wron_sin per M L (Real.arcosh Δ) a g _ _).1]
  rfl

variable {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)

include hF hm hl hT hν hν' hn hz in
/-- **The inputs of Section 3.2 for all D ≥ 2** at Δ > 1: p_D → 1 uniformly on compact sets in probability, the estimate before
(3.14) without its rate, and Im d_D = πf_D on the real line, with the holomorphic functions d_D = `AxPass.dSin`. -/
theorem sec_easyAxis {D : ℕ} (hD : 2 ≤ D) :
    SecEst (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (fun L => (ends per a g).r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (dSin hΔ b z D) := by
  have h2 := AxPass.der_dSin hΔ (fun L => (hF L).joint) hm hν hν' hn hz hD
  have h1 := estP_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD
  rw [Real.cosh_arcosh hΔ.le] at h1
  exact ⟨h1, h2.1, h2.2, fun _ hx => PairAxis.im_dSin hΔ (hl z) (hT z) hD (ExtraAxis.half_ne hx) b⟩

omit [∀ L, Nonempty (Sector L (m L))] in
include hl hT in
/-- The functions I_D of (3.16) exist. -/
theorem data_easyAxis (b z : ℝ) : ∃ I, DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I :=
  ⟨_, (Axis.dataCirc_iff hΔ (Axis.circ_holes hΔ (hl z b) (hT z b))).2
    ((circHeights Δ hΔ).IM_momentum fun n => (Axis.Reg.of_circ (Axis.circ_holes hΔ (hl z b) (hT z b) n)).bm)⟩

include hF hr hm hl hT hν hν' hn hz in
/-- **(3.15), first line, in measure** at Δ > 1 for every F_ij, i < j, in the strip about its midline, with the functions I_D of
(3.16).  Both lines at the same w: `lim_two_easyAxis`, `pot_easyAxis`. -/
theorem lim_easyAxis {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I) :
    LimitAB (circHeights Δ hΔ) (gibbsD Δ per a g V b) I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc 0 (2*π)))
      (fun L => (((ends per a g).r * L : ℕ) : ℝ)) fun L i =>
        fused ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L i)) (Real.arcosh Δ) :=
  limitAB_easyAxis _ hΔ _ (ends_unit per a g) r (conj_easyAxis hF hr) (hol_easyAxis hF hr)
    (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD) hI
end EasyAxis

#print axioms control_rate
#print axioms rate_plane
#print axioms mean_plane
#print axioms sec_plane
#print axioms lim_plane
#print axioms rate_isotropic
#print axioms mean_isotropic
#print axioms sec_isotropic
#print axioms lim_isotropic
#print axioms rate_easyAxis
#print axioms mean_easyAxis
#print axioms sec_easyAxis
#print axioms lim_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
