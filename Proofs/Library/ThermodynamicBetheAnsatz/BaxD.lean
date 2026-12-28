import AnnalsGibbs.ClaudeTBABaxC

/-!
Theorem A(i) and (ii) for |Δ| < 1 from Lemma 2.1 and the estimates of Section 3.2; at rational angles (5.23) is an additional
premise.

As in ClaudeTBABaxC the premises on the number of the roots, on their invariance under conjugation and on the fused eigenvalues
are replaced by Lemma 2.1 (`Solves`) and by the density of the magnetization.  For 1/2 < α < 1 the premises are stated at the
transformed parameters (1-α, -b, z) and for the transformed chain, with the twist φ + πL or the boundary fields -g, and the
conclusion concerns the points w + iπ.  The roots of the original chain are iπ - w (02_spectrum.tex:279), see ClaudeTBABaxF.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bax
open Lim Seg Plane Ang Inv
open Axis (Cyl)
open scoped LogQuad

section One
variable {e : Ends} {L M : ℕ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ}

/-- The conditions on one list of roots that follow from Lemma 2.1, Δ < 1. -/
theorem Solves.plane {t : ℝ} (h : Solves e Complex.sinh Complex.cosh (t * Complex.I) L τ q) {r : Fin (e.r * M) → ℂ ⊕ Bool}
    (hr : ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh q e w = C * Qplane r w) :
    (∃ σ : Equiv.Perm (Fin (e.r * M)), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) ∧
    HolExt (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t {0} (fusedT e Complex.sinh Complex.cosh t L τ) := by
  obtain ⟨C, hC, h1⟩ := hr
  exact ⟨conj_plane h.real hC h1, h.hol_plane hC h1⟩
end One

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {e : Ends} {M : ∀ L, Ω L → ℕ} {τ : ∀ L, Ω L → ℂ → ℂ} {q : ∀ L ω, Fin (M L ω + 1) → ℂ}
  {α : ℝ}

/-- **Theorem A(i), (ii) at irrational angles 0 < α < 1/2 from Lemma 2.1 and Section 3.2.**  Let z ≤ 0 satisfy P_z(b,z) = ν - 1/2,
let M/L → ν in probability, let every sample have an entire eigenvalue function τ and a real nonzero solution Q of (eq:TQ) of the
form of Lemma 2.1, and let (P1), (P2), (P3) hold for the fused eigenvalues of τ and the lengths D_j of all rows.  Then for the
roots of Q, with multiplicity and with the losses of degree at the ends, μ_L converges weakly in probability on the cylinder with
its two ends to the string measure (1.6), and the roots form strings as in Theorem A(ii). -/
theorem thmA_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (he : UnitTwist e)
    (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh (π*α) L (τ L ω)) (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (r : ∀ L ω, Fin (e.r * M L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh (q L ω) e w = C * Qplane (r L ω) w) :
    (HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, rhoE ⊤ α b z (j+1) x) ν ∧
    (∀ i : Bool, ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp ⊤ => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) :=
  ⟨thmA_irrational_of_est P h0 h hi hz hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
      (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34,
    thmAii_irrational_of_est P h0 h hi hz hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
      (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34⟩

/-- **Theorem A(i), (ii) at rational angles 0 < α ≤ 1/2 from Lemma 2.1, Section 3.2 and (5.23).**  As `thmA_irrational`, with the
J rows of the table, α = p/s, both species of the terminal row included, and with the additional premise (5.23): the normalized
logarithmic derivative of Q at the terminal edge converges in measure to 𝒫 of (5.21), (5.24). -/
theorem thmA_rational {J : ℕ} (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (he : UnitTwist e) (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh (π*α) L (τ L ω)) (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    (r : ∀ L ω, Fin (e.r * M L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh (q L ω) e w = C * Qplane (r L ω) w)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    ((∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp J => i.1.len α) (fun i k => ((angle α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (r L ω i) :=
  ⟨thmA_rational_of_est P hJ hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
      (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34 hIs h523,
    thmAii_rational_of_est P hJ hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
      (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34 hIs h523⟩

/-- **Theorem A(i), (ii) at irrational angles 1/2 < α < 1 from Lemma 2.1 and Section 3.2**, with the premises at the transformed
parameters (1-α, -b, z): the points w + iπ have the string measure (1.6) at (α, b, z) as limit and form strings with the lengths,
angles and densities of Definition 1.1 at (α, b, z).  The roots of the original chain are iπ - w; for them see
`thmA_irrational_original`. -/
theorem thmA_irrational_large (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (he : UnitTwist e)
    (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh (π*(1-α)) L (τ L ω)) (fun L => e.r * L) (dimR (1-α) j)
      (fDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j) (d j))
    (r : ∀ L ω, Fin (e.r * M L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh (q L ω) e w = C * Qplane (r L ω) w) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) :=
  thmA_irrational_large_of_est P h h1 hi hz hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
    (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34

/-- **Theorem A(i), (ii) at rational angles 1/2 < α < 1 from Lemma 2.1, Section 3.2 and (5.23)**, with the premises at the
transformed parameters (1-α, -b, z), both terminal species included.  The conclusion concerns the points w + iπ; for the roots
iπ - w of the original chain see `thmA_rational_original`. -/
theorem thmA_rational_large {J : ℕ} (h : 1/2 < α) (h1 : α < 1) (hJ : Complete (1-α) J) {b z ν : ℝ}
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) (he : UnitTwist e)
    (hQ : ∀ L ω, Solves e Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L (τ L ω) (q L ω))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(M L ω : ℝ) / L - ν|}) atTop (𝓝 0))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*(1-α)) (Ang.phD (1-α) j) (π * (row (1-α) j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L)
      (fun L ω => fusedT e Complex.sinh Complex.cosh (π*(1-α)) L (τ L ω)) (fun L => e.r * L) (dimR (1-α) j)
      (fDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j) (d j))
    (r : ∀ L ω, Fin (e.r * M L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh (q L ω) e w = C * Qplane (r L ω) w)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow (1-α) (-b) z J Is)
    (h523 : LimitDp (1-α) (π * (row (1-α) J).c) (calP ((row (1-α) J).u + (row (1-α) J).v : ℕ) Is fun x =>
      TE (1-α) (-b) z J x - rhoE J (1-α) (-b) z J x - tauE J (1-α) (-b) z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Asg.Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (Asg.halfR e) fun L ω i => Asg.posP (shiftP (r L ω i)) :=
  thmA_rational_large_of_est P h h1 hJ hd e he r (fun L ω => ((hQ L ω).plane (hr L ω)).1) (number P e hM)
    (fun L ω => ((hQ L ω).plane (hr L ω)).2) h34 hIs h523

#print axioms thmA_irrational
#print axioms thmA_rational
#print axioms thmA_irrational_large
#print axioms thmA_rational_large
end XXZ.AnnalsGibbs.TBA.Bax
end
