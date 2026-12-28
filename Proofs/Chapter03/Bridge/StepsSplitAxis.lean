import Bridge.StepsSplit

/-!
(3.14)-(3.16) for the finite chains with Δ ≥ 1, with the lines of 04_inversion.tex and the notation of `StepsSplit.lean`:
A = F_{0D} and B = F_{1,D+1} at w = ζ - Dη for the joint eigenvector i of the sector N = m_L, D ≥ 2, |Im ζ| < t without the lines
Re ζ = 0 (Δ = 1, t = 1) and Re ζ ∈ πℤ (Δ > 1, t = arcosh Δ).  The function d_D is the thermal mean `AxPass.dRat`, `AxPass.dSin`,
and l, T are the solutions of (4.2)-(4.4).  There is no premise on the chain.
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
open Gibbs.Bond (pressure)
open AxPass (dRat dSin)

theorem strip_line {D : ℕ} (hD : 2 ≤ D) {ζ : ℂ} (hζ : ζ ∈ Smooth.strip 1) : (id (shiftD 1 0 D ζ / 2) : ℂ) ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.im h0
  have h2 : (shiftD 1 0 D ζ / 2).im = (ζ.im + (0 - D * 1)) / 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]
  rw [id, h2, Complex.zero_im] at h1
  have h3 : |ζ.im| < 1 := hζ
  have h4 : (2:ℝ) ≤ D := by exact_mod_cast hD
  linarith [(abs_lt.1 h3).2]

theorem strip_circ {t : ℝ} {D : ℕ} (hD : 2 ≤ D) {ζ : ℂ} (hζ : ζ ∈ Smooth.strip t) : Complex.sin (shiftD t 0 D ζ / 2) ≠ 0 :=
  fun h0 => by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
  have h1 := congrArg Complex.im hk
  have h2 : (shiftD t 0 D ζ / 2).im = (ζ.im + (0 - D * t)) / 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]
  have h3 : ((k:ℂ) * π).im = 0 := by simp
  rw [h2, h3] at h1
  have h4 : |ζ.im| < t := hζ
  have h5 : (2:ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [(abs_lt.1 h4).2, (abs_lt.1 h4).1]

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-! ### Δ = 1 -/

section Isotropic
variable (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b 1) (ν-1/2) z)
  {D : ℕ} (hD : 2 ≤ D)

local notation "𝐅[" L ", " i "]" => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)
local notation "𝐰[" ζ "]" => shiftD 1 0 D ζ
local notation "𝐆[" ζ "]" => edge0 id 1 0 D ζ * edgeD id 1 0 D ζ

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.14), Δ = 1**, D ≥ 2: B'/(rLB) → G_D'/(2G_D) + d_D and A'/(rLA) → G_D'/(2G_D) - d_D. -/
theorem split_isotropic {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ ζ ∈ K,
      𝐅[L, i] 0 D 𝐰[ζ] ≠ 0 ∧ 𝐅[L, i] 1 (D+1) 𝐰[ζ] ≠ 0 ∧
      ‖logDeriv (𝐅[L, i] 1 (D+1)) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dRat b z D ζ)‖ < δ ∧
      ‖logDeriv (𝐅[L, i] 0 D) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dRat b z D ζ)‖ < δ}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  have hS := sec_isotropic hF hm hl hT hν hν' hn hz hD
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have key := eq_314 (P := gibbsD 1 per a g V b) (s := id) (c := fun _ => 1) (t := 1) (φ := 0) (T := 1) (ε := 1) (E := {0})
    (Q := fun L i => Qline (r L i)) (F := fun L i => 𝐅[L, i]) (d := dRat b z D) (D := D) differentiable_id
    (differentiable_const _) (ends per a g) one_pos (fun L i => geo_line (conj_isotropic hF hr L i))
    (by rw [e1]; exact hol_isotropic hF hr) (by omega) hS.hol (fun ζ hζ => strip_line hD hζ) (by rw [e1]; exact hS.p1)
    (by rw [e1]; exact hS.p2) hK hKU hδ
  exact key

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.14) in absolute mean after multiplication by p_D**, Δ = 1: AB'/(rLh_0h_D) and A'B/(rLh_0h_D). -/
theorem split_mean_isotropic :
    MeanZero (gibbsD 1 per a g V b) (offLines 1 {0}) (fun L i ζ =>
      𝐅[L, i] 0 D 𝐰[ζ] * deriv (𝐅[L, i] 1 (D+1)) 𝐰[ζ] /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 𝐰[ζ] * (ends per a g).h id (fun _ => 1) Complex.I L D 𝐰[ζ]) /
          (((ends per a g).r * L : ℕ) : ℂ) - (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dRat b z D ζ)) ∧
    MeanZero (gibbsD 1 per a g V b) (offLines 1 {0}) fun L i ζ =>
      deriv (𝐅[L, i] 0 D) 𝐰[ζ] * 𝐅[L, i] 1 (D+1) 𝐰[ζ] /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 𝐰[ζ] * (ends per a g).h id (fun _ => 1) Complex.I L D 𝐰[ζ]) /
          (((ends per a g).r * L : ℕ) : ℂ) - (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dRat b z D ζ) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  have hS := sec_isotropic hF hm hl hT hν hν' hn hz hD
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have i0 : Sector 0 (m 0) := Classical.arbitrary _
  have hM := mean_isotropic (b := b) hF hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD
  have key := eq_314_mean (P := gibbsD 1 per a g V b) (s := id) (c := fun _ => 1) (t := 1) (φ := 0) (T := 1) (ε := 1) (E := {0})
    (Q := fun L i => Qline (r L i)) (F := fun L i => 𝐅[L, i]) (d := dRat b z D) (D := D) differentiable_id
    (differentiable_const _) (ends per a g) (Q₀ := Qline (r 0 i0)) (geo_line (conj_isotropic hF hr 0 i0))
    (fun ζ hζ => strip_line hD hζ) (by rw [e1]; exact hol_isotropic hF hr) (by omega) hS.hol.continuousOn
    (by rw [e1]; exact hM) (by rw [e1]; exact hS.p2)
  rw [e1] at key
  exact key

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.15) with the functions I_D of (3.16)**, Δ = 1: uniformly in probability on compact sets, log|A|/(rL) → log|u_0| + I_D and
log|B|/(rL) → log|u_D| - I_D.  I_D is harmonic for |y| < 1 and zero for y = 0, and its normal derivative there is πX_D. -/
theorem pot_isotropic {I : ℕ → ℝ → ℝ → ℝ} (hI : DataLine (lineModel.XAx (holes (l z b) (T z b))) I) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD 1 per a g V b L {i | ¬ ∀ ζ ∈ K,
      (𝐅[L, i] 0 D 𝐰[ζ] ≠ 0 ∧
        |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 0 D 𝐰[ζ]) - (Real.log ‖𝐰[ζ] / 2‖ + I D ζ.re ζ.im)| < δ) ∧
      𝐅[L, i] 1 (D+1) 𝐰[ζ] ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 1 (D+1) 𝐰[ζ]) -
        (Real.log ‖𝐰[ζ] / 2 + D * Complex.I‖ - I D ζ.re ζ.im)| < δ}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  have hS := sec_isotropic hF hm hl hT hν hν' hn hz hD
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have key := limit_row (P := gibbsD 1 per a g V b) (s := id) (c := fun _ => 1) (t := 1) (φ := 0) (T := 1) (ε := 1) (E := {0})
    (Q := fun L i => Qline (r L i)) (F := fun L i => 𝐅[L, i]) (d := dRat b z (n+2)) (D := n+2) differentiable_id
    (differentiable_const _) (ends per a g) (ends_unit per a g) one_pos (fun L i => geo_line (conj_isotropic hF hr L i))
    (by rw [e1]; exact hol_isotropic hF hr) (by omega) hS.hol (fun ζ hζ => strip_line hD hζ) (by rw [e1]; exact hS.p1)
    (by rw [e1]; exact hS.p2) (I := fun w => I (n+2) w.re w.im) ((hI.harm n).mono (offLines_sub 1 {0}))
    (fun x _ => by simpa using hI.zero n x)
    (fun x _ => edge_axis lineHeights (pr := id) (s := id) (fun w l => by
      rw [show ((lineHeights.t : ℝ) : ℂ) * Complex.I = Complex.I from e1]; exact Har.id_edge w l) (show 0 < n+2 by omega) x)
    (fun x hx => by
      have h3 := hI.normal n x
      unfold Model.XAx at h3
      rw [ite_eq_right (by omega)] at h3
      rw [hS.p3 x hx]
      have h4 : (fun y : ℝ => I (n+2) ((x:ℂ) + y * Complex.I).re ((x:ℂ) + y * Complex.I).im) = I (n+2) x := by
        funext y; simp
      rw [h4]
      refine h3.congr_deriv ?_
      rw [show id x = x from rfl]
      ring) K hK hKU δ hδ
  simp only [e1] at key
  exact key
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hΔ : 1 < Δ) (hm : ∀ L, m L ≤ L)
  {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
  {D : ℕ} (hD : 2 ≤ D)

local notation "𝐅[" L ", " i "]" => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)
local notation "𝐰[" ζ "]" => shiftD (Real.arcosh Δ) 0 D ζ
local notation "𝐆[" ζ "]" => edge0 Complex.sin (Real.arcosh Δ) 0 D ζ * edgeD Complex.sin (Real.arcosh Δ) 0 D ζ

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.14), Δ > 1**, D ≥ 2: B'/(rLB) → G_D'/(2G_D) + d_D and A'/(rLA) → G_D'/(2G_D) - d_D. -/
theorem split_easyAxis {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ ζ ∈ K,
      𝐅[L, i] 0 D 𝐰[ζ] ≠ 0 ∧ 𝐅[L, i] 1 (D+1) 𝐰[ζ] ≠ 0 ∧
      ‖logDeriv (𝐅[L, i] 1 (D+1)) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dSin hΔ b z D ζ)‖ < δ ∧
      ‖logDeriv (𝐅[L, i] 0 D) 𝐰[ζ] / (((ends per a g).r * L : ℕ) : ℂ) -
        (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dSin hΔ b z D ζ)‖ < δ}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  have hS := sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD
  exact eq_314 (Q := fun L i => Qcirc (r L i)) Complex.differentiable_sin Complex.differentiable_cos _ (Real.arcosh_pos hΔ)
    (fun L i => geo_circ _ (conj_easyAxis hF hr L i)) (hol_easyAxis hF hr) (by omega) hS.hol (fun ζ hζ => strip_circ hD hζ)
    hS.p1 hS.p2 hK hKU hδ

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.14) in absolute mean after multiplication by p_D**, Δ > 1: AB'/(rLh_0h_D) and A'B/(rLh_0h_D). -/
theorem split_mean_easyAxis :
    MeanZero (gibbsD Δ per a g V b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}) (fun L i ζ =>
      𝐅[L, i] 0 D 𝐰[ζ] * deriv (𝐅[L, i] 1 (D+1)) 𝐰[ζ] /
        ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 𝐰[ζ] *
          (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D 𝐰[ζ]) /
          (((ends per a g).r * L : ℕ) : ℂ) - (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 + dSin hΔ b z D ζ)) ∧
    MeanZero (gibbsD Δ per a g V b) (offLines (Real.arcosh Δ) {x | Real.sin x = 0}) fun L i ζ =>
      deriv (𝐅[L, i] 0 D) 𝐰[ζ] * 𝐅[L, i] 1 (D+1) 𝐰[ζ] /
        ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 𝐰[ζ] *
          (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D 𝐰[ζ]) /
          (((ends per a g).r * L : ℕ) : ℂ) - (logDeriv (fun ζ => 𝐆[ζ]) ζ / 2 - dSin hΔ b z D ζ) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  have hS := sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD
  have i0 : Sector 0 (m 0) := Classical.arbitrary _
  exact eq_314_mean (Q := fun L i => Qcirc (r L i)) Complex.differentiable_sin Complex.differentiable_cos _
    (Q₀ := Qcirc (r 0 i0)) (geo_circ _ (conj_easyAxis hF hr 0 i0)) (fun ζ hζ => strip_circ hD hζ) (hol_easyAxis hF hr) (by omega)
    hS.hol.continuousOn (mean_easyAxis hF hΔ hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD) hS.p2

include hF hm hl hT hν hν' hn hz hD in
/-- **(3.15) with the functions I_D of (3.16)**, Δ > 1: uniformly in probability on compact sets, log|A|/(rL) → log|sin u_0| + I_D
and log|B|/(rL) → log|sin u_D| - I_D.  I_D is harmonic for |y| < t and zero for y = 0, and its normal derivative there is πX_D. -/
theorem pot_easyAxis {I : ℕ → Circ → ℝ → ℝ} (hI : DataCirc (Real.arcosh Δ) ((circleModel Δ hΔ).XAx (holes (l z b) (T z b))) I)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => gibbsD Δ per a g V b L {i | ¬ ∀ ζ ∈ K,
      (𝐅[L, i] 0 D 𝐰[ζ] ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 0 D 𝐰[ζ]) -
        (Real.log ‖Complex.sin (𝐰[ζ] / 2)‖ + I D (ζ.re : Circ) ζ.im)| < δ) ∧
      𝐅[L, i] 1 (D+1) 𝐰[ζ] ≠ 0 ∧ |lg (((ends per a g).r * L : ℕ) : ℝ) (𝐅[L, i] 1 (D+1) 𝐰[ζ]) -
        (Real.log ‖Complex.sin (𝐰[ζ] / 2 + D * (Real.arcosh Δ * Complex.I))‖ - I D (ζ.re : Circ) ζ.im)| < δ})
      atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  have hS := sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  exact limit_row (Q := fun L i => Qcirc (r L i)) (P := gibbsD Δ per a g V b) Complex.differentiable_sin
    Complex.differentiable_cos _
    (ends_unit per a g) (Real.arcosh_pos hΔ) (fun L i => geo_circ _ (conj_easyAxis hF hr L i)) (hol_easyAxis hF hr) (by omega)
    hS.hol (fun ζ hζ => strip_circ hD hζ) hS.p1 hS.p2 (I := fun w => I (n+2) (w.re : Circ) w.im)
    ((hI.harm n).mono (offLines_sub _ _)) (fun x _ => by simpa using hI.zero n x)
    (fun x _ => edge_axis (circHeights Δ hΔ) (pr := fun x : ℝ => (x : Circ)) (s := Complex.sin) (Har.sin_edge _)
      (show 0 < n+2 by omega) x)
    (fun x hx => by
      have h3 := hI.normal n x
      unfold Model.XAx at h3
      rw [ite_eq_right (by omega)] at h3
      rw [hS.p3 x hx]
      have h4 : (fun y : ℝ => I (n+2) (((x:ℂ) + y * Complex.I).re : Circ) ((x:ℂ) + y * Complex.I).im) = I (n+2) x := by
        funext y; simp
      rw [h4]
      refine h3.congr_deriv ?_
      ring) K hK hKU δ hδ
end EasyAxis

/-! ### The real axis -/

section Imag
omit [∀ L, Nonempty (Sector L (m L))]

/-- **d_D(x) = iπf_D(x)** (3.16), Δ = 1, for all real b, z and x ≠ 0 and D ≥ 2; d_D is the thermal mean of (eq:local) and f_D the
function of (4.14). -/
theorem imag_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) (b z : ℝ)
    {D : ℕ} (hD : 2 ≤ D) {x : ℝ} (hx : x ≠ 0) :
    dRat b z D x = Complex.I * (π * lineModel.fAx (holes (l z b) (T z b)) (D-1) x : ℝ) := by
  obtain ⟨ν, m, hν, hν', hm, hn, hz⟩ := AxPass.exists_density b z 1
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_jointZ (z := 0) (Or.inl (map_zero _)) false L (m L) 1 0 0
  choose q hF using fun L => (hV L).fixed (Or.inl (map_zero _))
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  have hS := sec_isotropic hF hm hl hT hν hν' hn hz hD
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have h2 := (eq_316 (P := gibbsD 1 false 0 0 V b) (s := id) (c := fun _ => 1) (t := 1) (φ := 0) (T := 1) (ε := 1) (E := {0})
    (Q := fun L i => Qline (r L i)) (F := fun L i => fusedT (ends false 0 0) id (fun _ => 1) 1 L (f L i)) (d := dRat b z D)
    (D := D)
    differentiable_id (differentiable_const _) (ends false 0 0) (ends_unit false 0 0) one_pos
    (fun L i => geo_line (conj_isotropic hF hr L i)) (by rw [e1]; exact hol_isotropic hF hr) (by omega) hS.hol
    (fun ζ hζ => strip_line hD hζ) (by rw [e1]; exact hS.p1) (by rw [e1]; exact hS.p2)).1 x hx
  refine Complex.ext ?_ ?_
  · rw [h2, Complex.re_mul_ofReal, Complex.I_re, zero_mul]
  · rw [hS.p3 x hx, Complex.im_mul_ofReal, Complex.I_im, one_mul]

/-- **d_D(x) = iπf_D(x)** (3.16), Δ > 1, for all real b, z and x ∉ πℤ and D ≥ 2. -/
theorem imag_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) (b z : ℝ) {D : ℕ} (hD : 2 ≤ D)
    {x : ℝ} (hx : Real.sin x ≠ 0) :
    dSin hΔ b z D x = Complex.I * (π * (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ) : ℝ) := by
  obtain ⟨ν, m, hν, hν', hm, hn, hz⟩ := AxPass.exists_density b z Δ
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_jointZ (z := Complex.I) (Or.inr Complex.conj_I) false L (m L) (Real.arcosh Δ) 0 0
  choose q hF using fun L => (hV L).fixed (Or.inr Complex.conj_I)
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  have hS := sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD
  have h2 := (eq_316 (Q := fun L i => Qcirc (r L i)) (P := gibbsD Δ false 0 0 V b) Complex.differentiable_sin
    Complex.differentiable_cos _ (ends_unit false 0 0) (Real.arcosh_pos hΔ) (fun L i => geo_circ _ (conj_easyAxis hF hr L i))
    (hol_easyAxis hF hr) (by omega) hS.hol (fun ζ hζ => strip_circ hD hζ) hS.p1 hS.p2).1 x hx
  refine Complex.ext ?_ ?_
  · rw [h2, Complex.re_mul_ofReal, Complex.I_re, zero_mul]
  · rw [hS.p3 x hx, Complex.im_mul_ofReal, Complex.I_im, one_mul]
end Imag

#print axioms split_isotropic
#print axioms split_mean_isotropic
#print axioms pot_isotropic
#print axioms split_easyAxis
#print axioms split_mean_easyAxis
#print axioms pot_easyAxis
#print axioms imag_isotropic
#print axioms imag_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
