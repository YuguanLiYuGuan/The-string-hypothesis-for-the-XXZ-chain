import AnnalsGibbs.ClaudeTBABaxB
import AnnalsGibbs.ClaudeTBASplitC6

/-!
Theorem A(i) and (ii) from Lemma 2.1 and the two estimates of Section 3.2.

The theorems `thmA_*_of_est`, `thmAii_*_of_est` have as premises that the rM roots are invariant under conjugation, that their
number divided by rL tends to ν, and that the fused eigenvalues are holomorphic off the excluded lines and given there by the sums
(2.8).  The first follows from Lemma 2.1: (eq:TQ) has a nonzero solution Q of the form stated there with Q(w̄) = conj Q(w).  The
third follows from Lemma 2.1 and because the eigenvalue function τ of the transfer matrix is entire, by (2.1), (2.2) (`Solves`).
The second is the density of the magnetization, M/L → ν, since the list of the roots has rM entries; it remains as a premise
together with Section 3.2.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bax
open Lim Seg Axis Inv
open scoped LogQuad

/-- **Lemma 2.1** for one eigenvector in the sector M of the chain of length L: the eigenvalue function τ of the transfer matrix
is entire (by (2.1), (2.2)), and the function Q with the coefficients q, of the form of Lemma 2.1, is not zero, satisfies
Q(w̄) = conj Q(w) and solves (eq:TQ), τ(u)Q(2u+η) = a(u)Q(2u-η) + d(u)Q(2u+3η). -/
structure Solves (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) {M : ℕ} (τ : ℂ → ℂ) (q : Fin (M+1) → ℂ) : Prop where
  ne : poly s c q e ≠ 0
  real : ∀ w, poly s c q e (conj w) = conj (poly s c q e w)
  hol : Differentiable ℂ τ
  TQ : ∀ u, e.d s c η L u ≠ 0 → τ u * poly s c q e (2*u + η) =
    e.a s c η L u * poly s c q e (2*u - η) + e.d s c η L u * poly s c q e (2*u + 3*η)

section One
variable {e : Ends} {s c : ℂ → ℂ} {η : ℂ} {L M : ℕ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ}

/-- (eq:TQ) does not depend on the constant factor of Q. -/
theorem Solves.scale (h : Solves e s c η L τ q) {Q : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0) (hQ : ∀ w, poly s c q e w = C * Q w) (u : ℂ)
    (hu : e.d s c η L u ≠ 0) :
    τ u * Q (2*u + η) = e.a s c η L u * Q (2*u - η) + e.d s c η L u * Q (2*u + 3*η) := by
  have h1 := h.TQ u hu
  rw [hQ, hQ, hQ] at h1
  exact mul_left_cancel₀ hC (by linear_combination h1)

/-- Δ = 1: the fused eigenvalues of the recursion 02_spectrum.tex, 300-301, are holomorphic for Re w ≠ 0 and given by (2.8). -/
theorem Solves.hol_line (h : Solves e id (fun _ => 1) Complex.I L τ q) {r : Fin (e.r * M) → OnePoint ℂ} {C : ℂ} (hC : C ≠ 0)
    (hr : ∀ w, poly id (fun _ => 1) q e w = C * Qline r w) :
    HolExt (e.h id (fun _ => 1) Complex.I L) (Qline r) 1 {0} (fusedT e id (fun _ => 1) 1 L τ) :=
  holExt_isotropic e r L h.hol (h.scale hC hr)

/-- Δ > 1: the fused eigenvalues are holomorphic for Re w ∉ πℤ and given by (2.8). -/
theorem Solves.hol_circ {t : ℝ} (h : Solves e Complex.sin Complex.cos (t * Complex.I) L τ q) {r : Fin (e.r * M) → ℂ ⊕ Bool}
    {C : ℂ} (hC : C ≠ 0) (hr : ∀ w, poly Complex.sin Complex.cos q e w = C * Qcirc r w) :
    HolExt (e.h Complex.sin Complex.cos (t * Complex.I) L) (Qcirc r) t {x | Real.sin x = 0}
      (fusedT e Complex.sin Complex.cos t L τ) :=
  holExt_easyAxis t e r L h.hol (h.scale hC hr)

/-- Δ < 1: the fused eigenvalues are holomorphic for Re w ≠ 0 and given by (2.8). -/
theorem Solves.hol_plane {t : ℝ} (h : Solves e Complex.sinh Complex.cosh (t * Complex.I) L τ q) {r : Fin (e.r * M) → ℂ ⊕ Bool}
    {C : ℂ} (hC : C ≠ 0) (hr : ∀ w, poly Complex.sinh Complex.cosh q e w = C * Qplane r w) :
    HolExt (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t {0} (fusedT e Complex.sinh Complex.cosh t L τ) :=
  holExt_easyPlane t e r L h.hol (h.scale hC hr)

end One

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {e : Ends} {M : ∀ L, Ω L → ℕ} {τ : ∀ L, Ω L → ℂ → ℂ} {q : ∀ L ω, Fin (M L ω + 1) → ℂ}

/-- The number of roots divided by rL is M/L. -/
theorem number (e : Ends) {ν : ℝ} (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |((e.r * M L ω : ℕ) : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0) := fun ε hε => by
  refine (hM ε hε).congr fun L => ?_
  have h1 : (e.r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 e.r_pos.ne'
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ h1]

/-- **Theorem A(i), (ii) at Δ = 1 from Lemma 2.1 and Section 3.2.**  Let z ≤ 0 satisfy P_z(b,z) = ν - 1/2, and let the sector
numbers satisfy M/L → ν in probability.  Let every sample have an entire eigenvalue function τ and a real nonzero solution Q of
(eq:TQ) of the form of Lemma 2.1, and let the estimates (P1), (P2), (P3) of Section 3.2 hold for the fused eigenvalues of τ and
every D ≥ 2. Then for the roots of Q, with multiplicity and with the losses of degree at infinity, the measures μ_L converge
weakly in probability on the sphere to the string measure (1.6), and the roots form strings as in Theorem A(ii). -/
theorem thmA_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z) (he : UnitTwist e)
    (hQ : ∀ L ω, Solves e id (fun _ => 1) Complex.I L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L)
      (fun L ω => fusedT e id (fun _ => 1) 1 L (τ L ω)) (fun L => e.r * L) D
      (lineModel.fAx (holes (l z b) (T z b)) (D-1)) (d D))
    (r : ∀ L ω, Fin (e.r * M L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly id (fun _ => 1) (q L ω) e w = C * Qline (r L ω) w) :
    ((∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) {OnePoint.infty} = 0 ∧
    (target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun j : ℕ => j) (Asg.axisH 1) (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfR e)
      fun L ω i => Asg.posR (r L ω i) := by
  have h1 : ∀ L ω, ∃ σ : Equiv.Perm (Fin (e.r * M L ω)), ∀ i,
      r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i) := fun L ω => by
    obtain ⟨C, hC, h⟩ := hr L ω
    exact conj_line (hQ L ω).real hC h
  have h2 : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (fusedT e id (fun _ => 1) 1 L (τ L ω)) :=
    fun L ω => by
      obtain ⟨C, hC, h⟩ := hr L ω
      exact (hQ L ω).hol_line hC h
  exact ⟨thmA_isotropic_of_est P hl hT hz hd e he r h1 (number P e hM) h2 h34,
    thmAii_isotropic_of_est P hl hT hz hd e he r h1 (number P e hM) h2 h34⟩

/-- **Theorem A(i), (ii) for Δ > 1 from Lemma 2.1 and Section 3.2.**  As `thmA_isotropic`, with t = arcosh Δ, φ(w) = sin(w/2), the
rapidities on the circle ℝ/2πℤ, and weak convergence on the cylinder with its two ends. -/
theorem thmA_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z) (he : UnitTwist e)
    (hQ : ∀ L ω, Solves e Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ D : ℕ, 2 ≤ D → SecEst P (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L ω => fusedT e Complex.sin Complex.cos (Real.arcosh Δ) L (τ L ω)) (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes (l z b) (T z b)) (D-1) (x : Circ)) (d D))
    (r : ∀ L ω, Fin (e.r * M L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sin Complex.cos (q L ω) e w = C * Qcirc (r L ω) w) :
    ((∑' j : ℕ, (j:ℝ) * ∫ x, (T z b j x - holes (l z b) (T z b) j x)) = ν ∧
    (∀ i : Bool, target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl)) {Sum.inr i} = 0) ∧
    (target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
      (fun x v => (Sum.inl (x, v) : Cyl))).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun j : ℕ => j) (Asg.axisH (Real.arcosh Δ))
      (fun j x => T z b j x - holes (l z b) (T z b) j x) (Asg.halfC e) fun L ω i => Asg.posC (r L ω i) := by
  have h1 : ∀ L ω, ∃ σ : Equiv.Perm (Fin (e.r * M L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)) := fun L ω => by
    obtain ⟨C, hC, h⟩ := hr L ω
    exact conj_circ (hQ L ω).real hC h
  have h2 : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (fusedT e Complex.sin Complex.cos (Real.arcosh Δ) L (τ L ω)) := fun L ω => by
    obtain ⟨C, hC, h⟩ := hr L ω
    exact (hQ L ω).hol_circ hC h
  exact ⟨thmA_easyAxis_of_est P hΔ hl hT hz hd e he r h1 (number P e hM) h2 h34,
    thmAii_easyAxis_of_est P hΔ hl hT hz hd e he r h1 (number P e hM) h2 h34⟩

#print axioms thmA_isotropic
#print axioms thmA_easyAxis
end XXZ.AnnalsGibbs.TBA.Bax
end
