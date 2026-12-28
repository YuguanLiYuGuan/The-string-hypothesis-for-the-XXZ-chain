import AnnalsGibbs.ClaudeTBASplitC
import AnnalsGibbs.ClaudeTBAThmA

/-!
(3.15) and Theorem A(i) for Δ ≥ 1, from the two estimates of Section 3.2 and the boundary values (4.14).

For every dimension D ≥ 2 the premises are (P1), Proposition 3.2 as convergence p_D → 1 in probability on compact subsets of the
strip |y| < t without the excluded lines, (P2), the estimate before (3.14) with a function d_D holomorphic on this set, and (P3),
Im d_D(x) = πf_D(x) with the function f_D of (4.14), for the real x that are not excluded (`SecEst`).  The excluded lines are
x = 0 for Δ = 1 and x ∈ πℤ for Δ > 1.
The roots are invariant under conjugation, the fields are real and |𝔱| = 1.  The functions F_ij are holomorphic off the excluded
lines and given there by the sums (2.8) (`HolExt`).

`limitAB_isotropic` and `limitAB_easyAxis` give (3.15) for all segments (i,j), and `thmA_isotropic_of_est`, `thmA_easyAxis_of_est`
give Theorem A(i) without the premise (3.15).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Lim Seg Axis InnerProductSpace Smooth Har
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-! ### Δ = 1 -/

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

/-- **(3.15) at Δ = 1, from (P1), (P2) and (P3)**, for the functions I_D with the data (3.16): for all segments (i,j) the
normalized logarithms of the sums (2.8) converge in measure to 𝓗(x, y+(i-j)) + I_{j-i}(x,y). -/
theorem limitAB_isotropic (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D))
    {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes l T)) I) :
    LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 := by
  have e1 : ((lineHeights.t : ℝ) : ℂ) * Complex.I = Complex.I := by
    rw [show lineHeights.t = 1 from rfl, Complex.ofReal_one, one_mul]
  have key := limitAB_of_est (P := P) lineHeights (pr := id) (mX := volume) (s := id) (c := fun _ => 1) (ε := 1) (E := {0})
    (Q := fun L ω => Qline (r L ω)) (F := F) (f := fun D => lineModel.fAx (holes l T) (D-1)) (d := d) (I := I)
    differentiable_id (differentiable_const _) (fun w l => by rw [e1]; exact id_edge w l) (measure_singleton _) e he
    (fun L ω => geo_line (hr L ω)) (by rw [e1]; exact hF) (fun D hD ζ hζ h0 => ?_) (by rw [e1]; exact h34) hI.one ?_ ?_ ?_
  · rw [e1] at key
    exact key
  · have h1 := congrArg Complex.im h0
    have h2 : (shiftD lineHeights.t 0 D ζ / 2).im = (ζ.im + (0 - D * 1)) / 2 := by
      have := shiftD_im lineHeights.t 0 D ζ
      rw [show lineHeights.t = 1 from rfl] at this ⊢
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, this]
    rw [id, h2, Complex.zero_im] at h1
    have h3 : |ζ.im| < 1 := hζ
    have h4 : (2:ℝ) ≤ D := by exact_mod_cast hD
    linarith [(abs_lt.1 h3).2]
  · intro D hD
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    exact hI.harm m
  · intro D hD x
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    exact hI.zero m x
  · intro D hD x
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    have h1 := hI.normal m x
    unfold Model.XAx at h1
    rw [ite_eq_right (by omega)] at h1
    exact h1

end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}

/-- The countable set of the excluded lines is null. -/
theorem sin_null : (volume.restrict (Ioc (0:ℝ) (2*π))) {x | Real.sin x = 0} = 0 :=
  ((countable_range fun k : ℤ => (k:ℝ) * π).mono fun x hx => Real.sin_eq_zero_iff.1 hx).measure_zero _

/-- **(3.15) for Δ > 1, from (P1), (P2) and (P3)**, for the functions I_D with the data (3.16); t = arcosh Δ. -/
theorem limitAB_easyAxis (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D))
    {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes l T)) I) :
    LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ) := by
  have ht := Real.arcosh_pos hΔ
  refine limitAB_of_est (P := P) (circHeights Δ hΔ) (pr := fun x : ℝ => (x : Circ)) (mX := volume.restrict (Ioc (0:ℝ) (2*π)))
    (s := Complex.sin) (c := Complex.cos) (ε := 1) (E := {x | Real.sin x = 0})
    (Q := fun L ω => Qcirc (r L ω)) (F := F) (f := fun D => (circleModel Δ hΔ).fAx (holes l T) (D-1)) (d := d) (I := I)
    Complex.differentiable_sin Complex.differentiable_cos (sin_edge _) sin_null e he
    (fun L ω => geo_circ _ (hr L ω)) hF (fun D hD ζ hζ h0 => ?_) h34 hI.one ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
    have h1 := congrArg Complex.im hk
    have h2 : (shiftD (Real.arcosh Δ) 0 D ζ / 2).im = (ζ.im + (0 - D * Real.arcosh Δ)) / 2 := by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]
    have h3 : ((k:ℂ) * π).im = 0 := by simp
    change (shiftD (Real.arcosh Δ) 0 D ζ / 2).im = _ at h1
    rw [h2, h3] at h1
    have h4 : |ζ.im| < Real.arcosh Δ := hζ
    have h5 : (2:ℝ) ≤ D := by exact_mod_cast hD
    nlinarith [(abs_lt.1 h4).2]
  · intro D hD
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    exact hI.harm m
  · intro D hD x
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    exact hI.zero m x
  · intro D hD x
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
    have h1 := hI.normal m x
    unfold Model.XAx at h1
    rw [ite_eq_right (by omega)] at h1
    exact h1

end EasyAxis

/-! ### Theorem A(i) -/

/-- **Theorem A(i) at Δ = 1, from the estimates of Section 3.2.**  Let z ≤ 0 satisfy P_z(b,z) = ν - 1/2, and let ρ_j = T_j - H_j
be the equilibrium densities at (b,z).  Let the rM roots be invariant under conjugation, let their number divided by rL converge
to ν in probability, and let the fields be real, |𝔱| = 1.  Let F_ij be the fused eigenvalues, holomorphic for Re w ≠ 0 and given
by the sums (2.8), and let (P1), (P2), (P3) hold for every D ≥ 2 on the strip |y| < 1 without the line x = 0: p_D → 1 in
probability, E_L|p_D((B'/B - A'/A)/(2rL) - d_D)| → 0, and Im d_D(x) = πf_D(x) for x ≠ 0 with f_D from (4.14).  Then
Σ_j j∫ρ_j = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the sphere to
Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = 2k-j-1; no mass escapes to infinity. -/
theorem thmA_isotropic_of_est {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D)) :
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have hM := lineHeights.IM_momentum fun n => (line_holes (hl z b) (hT z b) n).2
  exact thmA_isotropic hl hT hz hd hM e P r hr hν
    (limitAB_isotropic P e he r hr hF h34 ((dataLine_iff fun n => (line_holes (hl z b) (hT z b) n).2).2 hM))

/-- **Theorem A(i) for Δ > 1, from the estimates of Section 3.2.**  As `thmA_isotropic_of_est`, with t = arcosh Δ,
φ(w) = sin(w/2), the strip |y| < t without the lines x ∈ πℤ, rapidities on the circle ℝ/2πℤ and θ_{j,k} = (2k-j-1)t; weak
convergence on the cylinder with its two ends, that is of the images under w ↦ e^{iw} on the sphere. -/
theorem thmA_easyAxis_of_est {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D)) :
    (∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  have hH := circ_holes hΔ (hl z b) (hT z b)
  have hM := (circHeights Δ hΔ).IM_momentum fun n => (Reg.of_circ (hH n)).bm
  exact thmA_easyAxis hΔ hl hT hz hd hM e P r hr hν (limitAB_easyAxis P hΔ e he r hr hF h34 ((dataCirc_iff hΔ hH).2 hM))

#print axioms limitAB_isotropic
#print axioms limitAB_easyAxis
#print axioms thmA_isotropic_of_est
#print axioms thmA_easyAxis_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end
