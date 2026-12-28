import Bridge.ThmA
import Bridge.Uncond
import Bridge.AxisSplitThm
import Bridge.PairAxisResp

/-!
Theorem A(i), (ii) for the joint eigenvectors of the finite chain, Δ ≥ 1.

The samples are the vectors of an orthonormal basis V_L of joint eigenvectors of the transfer matrices in the sector N = m_L, with
the weight 𝗌(u) = u, η = i for Δ = 1 and 𝗌 = sin, η = it, t = arcosh Δ for Δ > 1 (`JointZ`; such bases exist, `exists_jointZ`),
with Baxter polynomials of Lemma 2.1 (`FixedZ`; they exist, `JointZ.fixed`) and their roots (`exists_roots_isotropic`,
`exists_roots_easyAxis`).  The law is the Gibbs law e^{-bE} of the sector.

`thmA_isotropic` and `thmA_easyAxis` have no premise on the chain.  The inputs of Section 3.2 are theorems: Lemma 2.1,
Proposition 3.2 (`estP_isotropic`, `estP_easyAxis`), (3.14) with the holomorphic functions d_D = `AxPass.dRat`, `AxPass.dSin`,
D ≥ 2 (`AxPass.der_dRat`, `AxPass.der_dSin`), the boundary values (P3) Im d_D = πf_D on the real axis (`PairAxis.im_dRat`,
`PairAxis.im_dSin`), and the identity p = P of the physical pressure and the function of the TBA equation (`pressure_isotropic`,
`pressure_easyAxis`).

`chain_isotropic` and `chain_easyAxis` are the same statements with (P3) as an explicit premise.
-/

set_option linter.unusedSectionVars false

set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Lim Seg Axis Inv
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open AxPass (dRat dSin)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {b z ν a g : ℝ}

/-- A series of real numbers with the value ν > 0 of `tsum` converges to ν, since `tsum` is zero for a divergent series. -/
theorem hasSum_of_pos {u : ℕ → ℝ} (hν : 0 < ν) (h : ∑' j, u j = ν) : HasSum u ν := by
  have h1 : Summable u := by
    by_contra h2
    rw [tsum_eq_zero_of_not_summable h2] at h
    exact hν.ne h
  rw [← h]
  exact h1.hasSum

/-! ### Δ = 1 -/

section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}

/-- Δ = 1: the 2m_L (periodic: m_L) roots of the Baxter polynomials on the sphere, with the losses of degree at ∞. -/
theorem exists_roots_isotropic (h : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) :
    ∃ r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ, ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w := by
  choose r hr using fun L i => Bax.roots_line (ends per a g) ((h L).solves_rat i).ne
  exact ⟨r, hr⟩

variable [∀ L, Nonempty (Sector L (m L))]

/-- **Theorem A(i), (ii) for the finite chain at Δ = 1, from (P3).**  Let V_L be an orthonormal basis of joint eigenvectors of the
transfer matrices in the sector N = m_L (periodic with a twist, or open with two end fields), with Baxter polynomials as in Lemma
2.1; let m_L/L → ν ∈ (0,1), and let the physical pressure p satisfy p_z(b,z) = ν - 1/2, z ≤ 0.  Let l, T be the solutions of
(4.2)-(4.4).  Assume (P3), Im d_D(x) = πf_D(x) for D ≥ 2 and real x ≠ 0, for the functions d_D of (3.14).  Then for the Gibbs law
e^{-bE} on the eigenvectors the measures of the roots converge weakly in probability to the string measure (1.6), of mass ν and
without mass at ∞, the series ∑_j j∫ρ_j converges to ν, and the roots form strings as in Theorem A(ii). -/
theorem chain_isotropic (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz0 : z ≤ 0) (hz : HasDerivAt (Gibbs.Bond.pressure b 1) (ν-1/2) z)
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, x ≠ 0 → (dRat b z D x).im = π * lineModel.fAx (holes (l z b) (T z b)) (D-1) x)
    (r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ)
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w) :
    (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbsD 1 per a g V b L
      {i | ε ≤ |∫ p, φ p ∂(rootM ((ends per a g).r * L) (r L i)) -
        ∫ p, φ p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned (gibbsD 1 per a g V b) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH 1)
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfR (ends per a g)) fun L ω i => Asg.posR (r L ω i) := by
  have h2 := fun D hD => AxPass.der_dRat (fun L => (hF L).joint) hm hν hν' hn hz (D := D) hD
  have h4 := Bax.thmA_isotropic (M := fun L _ => m L) (gibbsD 1 per a g V b) hl hT hz0
    (hz.congr_of_eventuallyEq (Eventually.of_forall fun y => (pressure_isotropic (hl y) b).symm.trans (press_eq 1 b y)))
    (ends_unit per a g) (fun L i => (hF L).solves_rat i) (fun ε hε => number_const hn _ ε hε)
    (fun D hD => ⟨estP_isotropic b (fun L => (hF L).joint) hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD,
      (h2 D hD).1, (h2 D hD).2, fun x hx => h3 D hD x hx⟩) r hr
  exact ⟨⟨hasSum_of_pos hν h4.1.1, h4.1.2⟩, h4.2⟩

/-- **Theorem A(i), (ii) for the finite chain at Δ = 1, without premise on the chain**: every orthonormal basis of joint
eigenvectors of the transfer matrices in the sectors N = m_L, periodic chains with a twist and open chains with two end fields,
every real b, m_L/L → ν ∈ (0,1), at the field z ≤ 0 with p_z(b,z) = ν - 1/2. -/
theorem thmA_isotropic (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz0 : z ≤ 0) (hz : HasDerivAt (Gibbs.Bond.pressure b 1) (ν-1/2) z)
    (r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → OnePoint ℂ)
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (q L i) (ends per a g) w = C * Qline (r L i) w) :
    (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbsD 1 per a g V b L
      {i | ε ≤ |∫ p, φ p ∂(rootM ((ends per a g).r * L) (r L i)) -
        ∫ p, φ p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned (gibbsD 1 per a g V b) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH 1)
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfR (ends per a g)) fun L ω i => Asg.posR (r L ω i) :=
  chain_isotropic hl hT hF hm hν hν' hn hz0 hz (fun _ hD _ hx => PairAxis.im_dRat (hl z) (hT z) hD hx b) r hr
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} {l T : ℝ → ℝ → ℕ → Circ → ℝ}

/-- Δ > 1: the 2m_L (periodic: m_L) roots of the Baxter polynomials on the cylinder, with the losses of degree at the two ends. -/
theorem exists_roots_easyAxis (h : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) :
    ∃ r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool, ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w := by
  choose r hr using fun L i => Bax.roots_circ (ends per a g) ((h L).solves_sin i).ne
  exact ⟨r, hr⟩

variable [∀ L, Nonempty (Sector L (m L))]

/-- **Theorem A(i), (ii) for the finite chain at Δ > 1, from (P3)**, with t = arcosh Δ: as `chain_isotropic`, for the transfer
matrices with the weight 𝗌 = sin and η = it, with (P3) at the real points with sin x ≠ 0, with rapidities on the circle ℝ/2πℤ and
weak convergence on the cylinder with its two ends. -/
theorem chain_easyAxis (hΔ : 1 < Δ)
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz0 : z ≤ 0) (hz : HasDerivAt (Gibbs.Bond.pressure b Δ) (ν-1/2) z)
    (h3 : ∀ D : ℕ, 2 ≤ D → ∀ x : ℝ, Real.sin x ≠ 0 →
      (dSin hΔ b z D x).im = π * (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ))
    (r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool)
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w) :
    (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbsD Δ per a g V b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends per a g).r * L) (cyl ∘ r L i)) -
        ∫ q, φ (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned (gibbsD Δ per a g V b) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfC (ends per a g)) fun L ω i => Asg.posC (r L ω i) := by
  have h1 : ∀ D : ℕ, 2 ≤ D → EstP (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D := fun D hD => by
    have h2 := estP_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm (Gibbs.Bond.interior_of_limit hν hν' hn) hD
    rwa [Real.cosh_arcosh hΔ.le] at h2
  have h2 := fun D hD => AxPass.der_dSin hΔ (fun L => (hF L).joint) hm hν hν' hn hz (D := D) hD
  have h4 := Bax.thmA_easyAxis (M := fun L _ => m L) (gibbsD Δ per a g V b) hΔ hl hT hz0
    (hz.congr_of_eventuallyEq (Eventually.of_forall fun y => (pressure_easyAxis hΔ (hl y) b).symm.trans (press_eq Δ b y)))
    (ends_unit per a g) (fun L i => (hF L).solves_sin i) (fun ε hε => number_const hn _ ε hε)
    (fun D hD => ⟨h1 D hD, (h2 D hD).1, (h2 D hD).2, fun x hx => h3 D hD x hx⟩) r hr
  exact ⟨⟨hasSum_of_pos hν h4.1.1, h4.1.2⟩, h4.2⟩

/-- **Theorem A(i), (ii) for the finite chain at Δ > 1, without premise on the chain**: every orthonormal basis of joint
eigenvectors of the transfer matrices in the sectors N = m_L, periodic chains with a twist and open chains with two end fields,
every real b, m_L/L → ν ∈ (0,1), at the field z ≤ 0 with p_z(b,z) = ν - 1/2. -/
theorem thmA_easyAxis (hΔ : 1 < Δ)
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz0 : z ≤ 0) (hz : HasDerivAt (Gibbs.Bond.pressure b Δ) (ν-1/2) z)
    (r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool)
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sin Complex.cos (q L i) (ends per a g) w = C * Qcirc (r L i) w) :
    (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbsD Δ per a g V b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends per a g).r * L) (cyl ∘ r L i)) -
        ∫ q, φ (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
          (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned (gibbsD Δ per a g V b) (ends per a g).r volume (fun j : ℕ => j) (Asg.axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfC (ends per a g)) fun L ω i => Asg.posC (r L ω i) :=
  chain_easyAxis hΔ hl hT hF hm hν hν' hn hz0 hz
    (fun _ hD _ hx => PairAxis.im_dSin hΔ (hl z) (hT z) hD (ExtraAxis.half_ne hx) b) r hr
end EasyAxis

#print axioms exists_roots_isotropic
#print axioms exists_roots_easyAxis
#print axioms chain_isotropic
#print axioms thmA_isotropic
#print axioms chain_easyAxis
#print axioms thmA_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge
end
