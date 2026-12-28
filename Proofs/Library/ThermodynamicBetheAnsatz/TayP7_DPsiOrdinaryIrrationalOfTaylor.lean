import AnnalsGibbs.ClaudeTBATayP5
import AnnalsGibbs.ClaudeTBASplitC6
import AnnalsGibbs.ClaudeTBASplitC7

/-!
(3.15), (6.1) and Theorem A for 0 ≤ Δ < 1 from the two estimates of Section 3.2 and the second line of (3.19).

The modules on Section 3.2 for Δ = cos πα assume for every row j of the table of Section 4.3, D = D_j, on the strip |y| < πc_j
without the line x = 0: (P1), Proposition 3.2 as convergence p_D → 1 in probability, (P2), the estimate before (3.14) with a
function d_D holomorphic there, and (P3), the boundary values Im d_D(x) = πf_D(x) for real x ≠ 0 with f_D from (4.28).  Here (P3)
is replaced by (3.19).  At a rational angle the input is `RespPlane`: d_D(x; b, z) is real analytic in b, and its derivatives at
b = 0 are the mixed coefficients of log Λ.  At an irrational angle it is `RespAngle`: this input at the rational angles, and
continuity of d_D(x; b, z) in the angle.  The functions I_D are those with the data (3.16) (`NormalData`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {α : ℝ}

/-- The point x₀ + iφ_{D_j} at which the extra pair of (3.19) is centred is the point ζ = x₀ of the midline of Section 3.2: the
phases φ_{D_j} of the two descriptions of the arc of D_j agree, and so do the dimensions. -/
theorem centre_eq (α : ℝ) (j : ℕ) : Plane.phD α j = Ang.phD α j ∧ Src.dimD α j = dimR α j := by
  refine ⟨?_, rfl⟩
  unfold Plane.phD phU phV tU Ang.phD Step.d
  ring

section Row
variable {b z : ℝ} {h : ℕ → ℕ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {N : ℕ → ℕ} {j : ℕ}

/-- The premises of Section 3.2 for the row j at a rational angle: the boundary values (P3) follow from the second line of
(3.19). -/
theorem secEst_rational (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {d : ℝ → ℂ → ℂ}
    (p1 : EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F (dimR α j))
    (hh : DifferentiableOn ℂ (d b) (offLines (π * (row α j).c) {0}))
    (p2 : EstDer P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F (dimR α j) N (d b))
    (h3 : ∀ x₀ : ℝ, x₀ ≠ 0 → RespPlane α z j x₀ fun b => d b x₀) :
    SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F N (dimR α j) (fDf α (fun i => (hole α b z i).fn) j) (d b) :=
  ⟨p1, hh, p2, fun x hx => by rw [← ((h3 x hx).response h0 h1 hq hj hj2 b).2, mul_div_cancel₀ _ Real.pi_ne_zero]⟩

/-- The premises of Section 3.2 for the row j at an irrational angle α, for the function d(ζ; a, b) of the angle a and of b. -/
theorem secEst_irrational (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hj : 1 ≤ j) {d : ℝ → ℝ → ℂ → ℂ}
    (p1 : EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F (dimR α j))
    (hh : DifferentiableOn ℂ (d α b) (offLines (π * (row α j).c) {0}))
    (p2 : EstDer P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F (dimR α j) N (d α b))
    (h3 : ∀ x₀ : ℝ, x₀ ≠ 0 → RespAngle α b z j x₀ fun a b => d a b x₀) :
    SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0} h F N (dimR α j) (fDf α (fun i => (hole α b z i).fn) j) (d α b) :=
  ⟨p1, hh, p2, fun x hx => by rw [← ((h3 x hx).response h0 h1 hi hj).2, mul_div_cancel₀ _ Real.pi_ne_zero]⟩

end Row

/-! ### Rational angles -/

section Rational
variable {J : ℕ} (hJ : Complete α J) {b z : ℝ} (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ}
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℝ → ℂ → ℂ}
  (p1 : ∀ j : ℕ, 1 ≤ j → j ≤ J → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j))
  (hh : ∀ j : ℕ, 1 ≤ j → j ≤ J → DifferentiableOn ℂ (d j b) (offLines (π * (row α j).c) {0}))
  (p2 : ∀ j : ℕ, 1 ≤ j → j ≤ J → EstDer P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j) (fun L => e.r * L) (d j b))
  (h3 : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x₀ : ℝ, x₀ ≠ 0 → RespPlane α z j x₀ fun b => d j b x₀)

include hJ p1 hh p2 h3 in
theorem secEst_rows (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ J) : SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j b) :=
  secEst_rational P hJ.pos hJ.isLen.le_half (complete_rational hJ) hj (by rw [← hJ.isLen.eq_len]; exact_mod_cast hj2)
    (p1 j hj hj2) (hh j hj hj2) (p2 j hj hj2) (h3 j hj hj2)

include hJ h3 in
theorem dataRow_rows {j : ℕ} (hj : 1 ≤ j) (hj2 : j ≤ J) {I : ℝ → ℝ → ℝ} (hI : NormalData α j (fun x => d j b x) I) :
    DataRow α b z j I :=
  have h2 : (j:ℕ∞) ≤ len α := by rw [← hJ.isLen.eq_len]; exact_mod_cast hj2
  (normalData_iff hJ.pos hJ.isLen.le_half hj h2 fun x hx =>
    ((h3 j hj hj2 x hx).response hJ.pos hJ.isLen.le_half (complete_rational hJ) hj h2 b).2).1 hI

include hJ he hr hF p1 hh p2 h3

/-- **(3.15) at a rational angle, from Section 3.2 and (3.19).**  Let 0 < α ≤ 1/2 be rational, Δ = cos πα; the table of Section
4.3 has J rows.  Let the roots be invariant under conjugation and the fields real, |𝔱| = 1, and let F_ij be the fused eigenvalues,
holomorphic for Re w ≠ 0 and given by the sums (2.8).  For every row j let (P1) and (P2) hold on the strip |y| < πc_j without the
line x = 0, p_D → 1 in probability and E_L|p_D((B'/B - A'/A)/(2rL) - d_D)| → 0 with D = D_j and d_D(·; b, z) holomorphic there,
and for real x₀ ≠ 0 let b ↦ d_D(x₀; b, z) be real analytic with the second line of (3.19) (`RespPlane`).  Let I_D have the data
(3.16).  Then the normalized logarithms of F_{0D} and F_{1,D+1} converge in measure to H_0 + I_D and H_D - I_D for D = D_j. -/
theorem limitABp_rational_of_taylor {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → j ≤ J → NormalData α j (fun x => d j b x) (I j)) :
    LimitABp (J:ℕ∞) α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) :=
  limitABp_of_est P hJ.isLen b z e he r hr hF
    (fun j h1 h2 => secEst_rows P hJ e p1 hh p2 h3 j h1 (by exact_mod_cast h2))
    fun j h1 h2 => dataRow_rows hJ h3 h1 (by exact_mod_cast h2) (hI j h1 (by exact_mod_cast h2))

/-- **Theorem A(i) at rational angles, from Section 3.2, (3.19) and (5.23)**: the statement of `thmA_rational_of_est` with the
second line of (3.19) (`RespPlane`) in place of the boundary values Im d_{D_j}(x) = πf_{D_j}(x).  Here (5.23) holds with 𝒫 given
by (5.21) and (5.24), where I_s = I_{D_J} has the data (3.16).  In probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the
cylinder with its two ends to the measure of the strings of Definition 1.1, both terminal species included, of mass ν. -/
theorem thmA_rational_of_taylor {ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {Is : ℝ → ℝ → ℝ} (hIs : NormalData α J (fun x => d J b x) Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) :=
  thmA_rational_of_est P hJ hd e he r hr hν hF (secEst_rows P hJ e p1 hh p2 h3) (dataRow_rows hJ h3 hJ.one_le le_rfl hIs) h523

/-- **Theorem A(ii) at rational angles, from Section 3.2, (3.19) and (5.23)**: the statement of `thmAii_rational_of_est` with the
second line of (3.19) in place of the boundary values. -/
theorem thmAii_rational_of_taylor {ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {Is : ℝ → ℝ → ℝ} (hIs : NormalData α J (fun x => d J b x) Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    Asg.Assigned P e.r volume (fun i : Sp J => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) :=
  thmAii_rational_of_est P hJ hd e he r hr hν hF (secEst_rows P hJ e p1 hh p2 h3) (dataRow_rows hJ h3 hJ.one_le le_rfl hIs) h523

/-- **(6.1), ordinary rows at a rational angle, from Section 3.2 and (3.19)**: under the premises of
`limitABp_rational_of_taylor`, if the number of roots divided by rL converges in probability and 0 ∉ [x₁,x₂], then 𝔇Ψ_U tends in
probability to -2σT_R, uniformly on [x₁,x₂]. -/
theorem DPsi_ordinary_rational_of_taylor {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {R : ℕ} (h1 : 1 ≤ R) (h2 : R+1 ≤ J) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v)
        ((x : ℂ) - hgtO α R * Complex.I) - -(2 * (row α R).σ * TE α b z R x)|}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_ordinary_of_est P hJ.isLen b z e he r hr hν hF
    (fun j h1 h2 => secEst_rows P hJ e p1 hh p2 h3 j h1 (by exact_mod_cast h2)) h1 (by exact_mod_cast h2) hx
  simpa only [a1] using a2 ε hε

/-- **(6.1), the terminal pair, from Section 3.2 and (3.19)**: under the same premises 𝔇Ψ_U of Ψ_U = ω_*F_{0,u}/F_{u,s},
|ω_*| = 1, tends in probability to -2σT_J, uniformly on [x₁,x₂] if 0 ∉ [x₁,x₂]. -/
theorem DPsi_terminal_of_taylor {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {ς : ∀ L, Ω L → ℂ} (hς : ∀ L ω, ‖ς L ω‖ = 1) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ) (PsiT (ς L ω) (F L ω) (row α J).u (row α J).v)
      ((x : ℂ) - hgtT α J * Complex.I) - -(2 * (row α J).σ * TE α b z J x)|}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_terminal_of_est P hJ.isLen b z e he r hr hν hF
    (fun j h1 h2 => secEst_rows P hJ e p1 hh p2 h3 j h1 (by exact_mod_cast h2)) rfl hς hx
  simpa only [a1] using a2 ε hε

end Rational

/-- **Theorem A at rational angles 1/2 < α < 1, from Section 3.2, (3.19) and (5.23)**: the statement of
`thmA_rational_large_of_est` with the second line of (3.19) at the transformed parameters (1-α, -b, z) in place of the boundary
values. -/
theorem thmA_rational_large_of_taylor {J : ℕ} (h : 1/2 < α) (h1 : α < 1) (hJ : Complete (1-α) J) {b z ν : ℝ}
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)) {0} (F L ω))
    {d : ℕ → ℝ → ℂ → ℂ}
    (p1 : ∀ j : ℕ, 1 ≤ j → j ≤ J → EstP P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (dimR (1-α) j))
    (hh : ∀ j : ℕ, 1 ≤ j → j ≤ J → DifferentiableOn ℂ (d j (-b)) (offLines (π * (row (1-α) j).c) {0}))
    (p2 : ∀ j : ℕ, 1 ≤ j → j ≤ J → EstDer P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (dimR (1-α) j) (fun L => e.r * L) (d j (-b)))
    (h3 : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x₀ : ℝ, x₀ ≠ 0 → RespPlane (1-α) z j x₀ fun b => d j b x₀)
    {Is : ℝ → ℝ → ℝ} (hIs : NormalData (1-α) J (fun x => d J (-b) x) Is)
    (h523 : LimitDp (1-α) (π * (row (1-α) J).c) (calP ((row (1-α) J).u + (row (1-α) J).v : ℕ) Is fun x =>
      TE (1-α) (-b) z J x - rhoE J (1-α) (-b) z J x - tauE J (1-α) (-b) z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) :=
  thmA_rational_large_of_est P h h1 hJ hd e he r hr hν hF (secEst_rows P hJ e p1 hh p2 h3)
    (dataRow_rows hJ h3 hJ.one_le le_rfl hIs) h523

/-! ### Irrational angles -/

section Irrational
variable (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z : ℝ} (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ}
  (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℝ → ℝ → ℂ → ℂ}
  (p1 : ∀ j : ℕ, 1 ≤ j → EstP P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j))
  (hh : ∀ j : ℕ, 1 ≤ j → DifferentiableOn ℂ (d j α b) (offLines (π * (row α j).c) {0}))
  (p2 : ∀ j : ℕ, 1 ≤ j → EstDer P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (dimR α j) (fun L => e.r * L) (d j α b))
  (h3 : ∀ j : ℕ, 1 ≤ j → ∀ x₀ : ℝ, x₀ ≠ 0 → RespAngle α b z j x₀ fun a b => d j a b x₀)

include h0 h hi p1 hh p2 h3 in
theorem secEst_tail (j : ℕ) (hj : 1 ≤ j) : SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j α b) :=
  secEst_irrational P h0 h hi hj (p1 j hj) (hh j hj) (p2 j hj) (h3 j hj)

include h0 h hi he hr hF p1 hh p2 h3

/-- **(3.15) at an irrational angle, from Section 3.2 and (3.19).**  Let 0 < α ≤ 1/2 be irrational, Δ = cos πα.  The premises on
the roots, the fields, the functions F_ij, (P1) and (P2) are those of `limitABp_rational_of_taylor`, for every row j of the
infinite table, with a function d_{D_j}(ζ; a, b) of the angle a and of b.  For real x₀ ≠ 0 let it satisfy the second line of
(3.19) at the rational angles and be continuous in the angle at α (`RespAngle`).  Let I_D have the data (3.16) at α.  Then the
normalized logarithms of F_{0D} and F_{1,D+1} converge in measure to H_0 + I_D and H_D - I_D for every D = D_j. -/
theorem limitABp_irrational_of_taylor {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → NormalData α j (fun x => d j α b x) (I j)) :
    LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) :=
  limitABp_of_est P (inf_of_irrational h0 h hi) b z e he r hr hF (fun j h1 _ => secEst_tail P h0 h hi e p1 hh p2 h3 j h1)
    fun j h1 _ => (normalData_iff h0 h h1 (by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top) fun x hx =>
      ((h3 j h1 x hx).response h0 h hi h1).2).1 (hI j h1)

/-- **Theorem A(i) at irrational angles, from Section 3.2 and (3.19)**: the statement of `thmA_irrational_of_est` with the second
line of (3.19) at the rational angles and the continuity in the angle (`RespAngle`) in place of the boundary values
Im d_{D_j}(x) = πf_{D_j}(x). -/
theorem thmA_irrational_of_taylor {ν : ℝ} (hz : z ≤ 0) (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) :
    HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, rhoE ⊤ α b z (j+1) x) ν ∧
    (∀ i : Bool, ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) :=
  thmA_irrational_of_est P h0 h hi hz hd e he r hr hν hF (secEst_tail P h0 h hi e p1 hh p2 h3)

/-- **Theorem A(ii) at irrational angles, from Section 3.2 and (3.19)**: the statement of `thmAii_irrational_of_est` with the same
replacement. -/
theorem thmAii_irrational_of_taylor {ν : ℝ} (hz : z ≤ 0) (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) :
    Asg.Assigned P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) :=
  thmAii_irrational_of_est P h0 h hi hz hd e he r hr hν hF (secEst_tail P h0 h hi e p1 hh p2 h3)

/-- **(6.1), ordinary rows at an irrational angle, from Section 3.2 and (3.19)**: under the premises of
`limitABp_irrational_of_taylor`, if the number of roots divided by rL converges in probability and 0 ∉ [x₁,x₂], then 𝔇Ψ_U tends
in probability to -2σT_R, uniformly on [x₁,x₂]. -/
theorem DPsi_ordinary_irrational_of_taylor {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {R : ℕ} (h1 : 1 ≤ R) {x₁ x₂ : ℝ} (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ∃ x ∈ Icc x₁ x₂, ε ≤ |DD ((e.r * L : ℕ) : ℝ)
      (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v)
        ((x : ℂ) - hgtO α R * Complex.I) - -(2 * (row α R).σ * TE α b z R x)|}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_ordinary_of_est P (inf_of_irrational h0 h hi) b z e he r hr hν hF
    (fun j h1 _ => secEst_tail P h0 h hi e p1 hh p2 h3 j h1) h1 le_top hx
  simpa only [a1] using a2 ε hε

/-- **Two types at an irrational angle, from Section 3.2 and (3.19)**: the statement of `close_psi_irrational_of_est` with the
same replacement. -/
theorem close_psi_irrational_of_taylor {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {x₁ x₂ δ : ℝ} {ε : ℕ → ℝ}
    (hjk : ∀ c : ℝ, {x ∈ Icc x₁ x₂ | TE α b z j x = c * TE α b z k x}.Finite) (h12 : x₁ ≤ x₂) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
    (hε : Tendsto (fun L => ((e.r * L : ℕ) : ℝ) * ε L) atTop (𝓝 0)) (hδ : 0 < δ) :
    let A := fun L ω => Pairs.Close
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α j).u (row α j).v) x₁ x₂
        (hgtO α j))
      (Pairs.PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α k).u (row α k).v) x₁ x₂
        (hgtO α k)) (ε L)
    Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ ((A L ω).ncard : ℝ) ≤ δ * (e.r * L : ℕ))}) atTop (𝓝 0) :=
  close_psi_irrational_of_est P h0 h hi b z e he r hr hν hF (secEst_tail P h0 h hi e p1 hh p2 h3) hj hk hjk h12 hx hε hδ

end Irrational

/-- **Theorem A at irrational angles 1/2 < α < 1, from Section 3.2 and (3.19)**: the statement of `thmA_irrational_large_of_est`
with the input `RespAngle` at the transformed parameters (1-α, -b, z) in place of the boundary values. -/
theorem thmA_irrational_large_of_taylor (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)) {0} (F L ω))
    {d : ℕ → ℝ → ℝ → ℂ → ℂ}
    (p1 : ∀ j : ℕ, 1 ≤ j → EstP P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (dimR (1-α) j))
    (hh : ∀ j : ℕ, 1 ≤ j → DifferentiableOn ℂ (d j (1-α) (-b)) (offLines (π * (row (1-α) j).c) {0}))
    (p2 : ∀ j : ℕ, 1 ≤ j → EstDer P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) F (dimR (1-α) j) (fun L => e.r * L)
      (d j (1-α) (-b)))
    (h3 : ∀ j : ℕ, 1 ≤ j → ∀ x₀ : ℝ, x₀ ≠ 0 → RespAngle (1-α) (-b) z j x₀ fun a b => d j a b x₀) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) :=
  thmA_irrational_large_of_est P h h1 hi hz hd e he r hr hν hF
    (secEst_tail P (by linarith) (by linarith) (by simpa using hi.natCast_sub 1) e p1 hh p2 h3)

#print axioms centre_eq
#print axioms secEst_rational
#print axioms secEst_irrational
#print axioms limitABp_rational_of_taylor
#print axioms thmA_rational_of_taylor
#print axioms thmAii_rational_of_taylor
#print axioms DPsi_ordinary_rational_of_taylor
#print axioms DPsi_terminal_of_taylor
#print axioms thmA_rational_large_of_taylor
#print axioms limitABp_irrational_of_taylor
#print axioms thmA_irrational_of_taylor
#print axioms thmAii_irrational_of_taylor
#print axioms DPsi_ordinary_irrational_of_taylor
#print axioms close_psi_irrational_of_taylor
#print axioms thmA_irrational_large_of_taylor
end XXZ.AnnalsGibbs.TBA.Inv
end
