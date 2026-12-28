import Bridge.TermActual
import Bridge.Rellich
import Bridge.ThmAPlane
import Bridge.LinesThm

/-!
**Theorem A(i), (ii) (01_statement.tex:122-143) for the finite chains with Δ = ±cos πα at rational angles α = p/s, without a
premise.**

The theorems of `ThmAPlane.lean` and `LinesThm.lean` for rational α have two premises, Rellich's theorem (`hr`) and the relation
(5.24) for the return observables (`h524`).  Both are proved: `Rel.rellich_sector` (Rellich.lean) and `Rows.returns524_actual`
(TermActual.lean).  Here they are inserted, and the auxiliary model c of the angle is removed from the statements: the angle is
given by α = p/s, or 1 - α = p/s if α > 1/2, with p and s coprime.

**The eigenbasis.**  At rational angles the theorems are statements on the joint eigenbases and the projective Baxter polynomials
of the prescription 02_spectrum.tex:197-211, not on every joint eigenbasis.  The prescription is `Selection.Prescribed` of
StringsIX, for every length L and every sector:
* if the multiplier (2.4) is not identically one, the vectors, the eigenvalues and the polynomials are the values at the angle πα
  of branches that are analytic in the angle, at fixed boundary parameters;
* if it is identically one, the vectors and the polynomials are limits of such values, where the twist φ, or the boundary
  parameter of one end, tends to the given value through values for which the multiplier is not identically one.
Such bases exist for every chain (`exists_frames`, `exists_frames_large`, `exists_basis`, `exists_basis_large`).  At irrational
angles the theorems `thmA_plane_irrational`, `Lines.theorem_A_irrational` and `Lines.theorem_A_irrational_large` hold for every
joint eigenbasis.

* `thmA_plane`, `thmA_plane_large`: the chains in the notation of StringsIX, open ends with arbitrary end fields and periodic ends
  with an arbitrary twist, for all laws conditioned on N = m_L with m_L/L → ν, and for the full Gibbs law.
* `theorem_A`, `theorem_A_large`: the form of the statement files, for the chain (1.1) with arbitrary J ≠ 0, h, end fields or
  twist.  The boundary terms `e.conv …` enter the conclusions only through r and the set of the centres.
The number b is an arbitrary real number, and p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2; there is exactly one such z ≤ 0
(`Gibbs.Bond.field_unique`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rational
open Ang Plane Rows
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Prescribed)
open XXZ.StringsIX.Resonance.Opp.General (Frames)
open XXZ.StringsIX.LineMeasures.Cylinder (embed)
open XXZ.StringsIX.LineMeasures (Rows.model)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {α b z ν : ℝ} {p s : ℕ}

/-- The model of StringsIX for the angle α = p/s ∈ (0,1/2] in lowest terms; s = u_K + v_K is the sum of the lengths of the last
two types of Definition 1.1. -/
theorem model_of (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2) :
    ∃ (K : ℕ) (c : XXZ.StringsIX.Resonance.Model),
      Complete α K ∧ c.strip ∧ c.t = π * α ∧ c.s = Src.dimD α K ∧ c.p = p ∧ c.s = s := by
  have hq : ¬ Irrational α := by
    rw [hα, show (p:ℝ) / s = ((p / s : ℚ) : ℝ) by push_cast; rfl]
    exact Rat.not_irrational _
  obtain ⟨K, c, hK, hs, hc, hsK⟩ := exists_model h0 h hq
  have hs0 : (s:ℝ) ≠ 0 := by
    intro e
    rw [hα, e, div_zero] at h0
    exact lt_irrefl _ h0
  have e1 : (c.s:ℝ) * p = c.p * s := by
    have e2 := c.hp
    rw [hc, hα] at e2
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    calc (c.s:ℝ) * p * π = c.s * (π * (p / s)) * s := by field_simp
      _ = c.p * s * π := by rw [e2]; ring
  have e3 : c.s * p = c.p * s := by exact_mod_cast e1
  have d1 : s ∣ c.s := hps.symm.dvd_of_dvd_mul_right (Dvd.intro_left _ e3.symm)
  have d2 : c.s ∣ s := hs.1.symm.dvd_of_dvd_mul_left (Dvd.intro _ e3)
  have e4 : c.s = s := Nat.dvd_antisymm d2 d1
  refine ⟨K, c, hK, hs, hc, hsK, ?_, e4⟩
  rw [e4, mul_comm] at e3
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun e => hs0 (by rw [e, Nat.cast_zero])) e3).symm

/-! ### The chains in the notation of StringsIX -/

section Frames
variable {per : Bool} {t a g : ℝ}

/-- **The prescription of 02_spectrum.tex:197-211 at the angle t = πp/s**, for all lengths and all sectors. -/
def PresetAt (p s : ℕ) (G : Frames per t a g) : Prop :=
  ∀ L (k : Fin (L+1)), Prescribed per L k p s t a g (G.V L k) (G.F L k) (G.Q L k)

/-- **The images of the prescribed bases at the angle π - t = πp/s under the conjugation of 02_spectrum.tex:268-284**: at every
length the polynomials of G are multiples of Q(iπ - w) with the polynomials Q of prescribed frames at π - t, and the energies are
the negatives (`Rows.Turn`).  For periodic ends the twist at π - t depends on the parity of L, so there are two such frames. -/
def TurnedAt (p s : ℕ) (G : Frames per t a g) : Prop :=
  ∃ (a₀ g₀ a₁ g₁ : ℝ) (G₀ : Frames per (π - t) a₀ g₀) (G₁ : Frames per (π - t) a₁ g₁),
    PresetAt p s G₀ ∧ PresetAt p s G₁ ∧ ∀ L, (∀ k, Turn G₀ G L k) ∨ ∀ k, Turn G₁ G L k

/-- `Rows.Turned` and `TurnedAt` agree for the model c of the angle π - t. -/
theorem turned_iff {c : XXZ.StringsIX.Resonance.Model} (h : π - t = c.t) (G : Frames per t a g) :
    Turned c G ↔ TurnedAt c.p c.s G := by
  unfold Turned TurnedAt
  rw [h]
  rfl

/-- **The prescribed bases exist**, for all lengths, sectors, end fields and twists. -/
theorem exists_frames (h0 : 0 < α) (h1 : α < 1) (p : ℕ) {s : ℕ} (hs : 0 < s) (per : Bool) (a g : ℝ) :
    ∃ G : Frames per (π*α) a g, PresetAt p s G :=
  Frames.select Rel.rellich_sector (Lines.sinh_ne h0 h1) per a g p s hs

/-- The images of the prescribed bases exist for 1/2 < α < 1, 1 - α = p/s, for all end fields and all twists. -/
theorem exists_frames_large (h : 1/2 < α) (h1 : α < 1) (hps : p.Coprime s) (hα : 1 - α = p / s) (a g φ : ℝ) :
    (∃ G : Frames false (π*α) a g, TurnedAt p s G) ∧ ∃ P : Frames true (π*α) φ 0, TurnedAt p s P := by
  obtain ⟨K, c, -, -, hc, -, rfl, rfl⟩ := model_of hps hα (by linarith) (by linarith)
  have e : π - π*α = c.t := by rw [hc]; ring
  have e' : π*α = π - c.t := by rw [hc]; ring
  obtain ⟨G, hG⟩ := exists_turned_open Rel.rellich_sector e' a g
  obtain ⟨P, hP⟩ := exists_turned_twisted Rel.rellich_sector e' φ
  exact ⟨⟨G, (turned_iff e G).1 hG⟩, ⟨P, (turned_iff e P).1 hP⟩⟩
end Frames

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, α = p/s ∈ (0,1/2], p and s coprime.**  Let b be real,
0 < ν ≤ 1/2 and p_z(b,z) = ν - 1/2.  The measure σ of (1.6) with the lengths, angles and densities of Definition 1.1 at (α,b,z)
has mass ν.  For all end fields and all twists, and for the eigenbases and Baxter polynomials of the prescription
02_spectrum.tex:197-211 (`PresetAt`), it is the limit in probability of the root measures of the open and the periodic chains, and
the roots are assigned to these strings, for all laws conditioned on N = m_L with m_L/L → ν, and for the full Gibbs law
(`Rows.StringLimit`).  There is no premise. -/
theorem thmA_plane (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : Frames false (π*α) a g) (P : Frames true (π*α) φ 0) (F : Frames false (π*α) (-a) (-g))
        (R : Frames true (π*α) (-φ) 0), PresetAt p s G → PresetAt p s P → PresetAt p s F → PresetAt p s R →
          StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R := by
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := model_of hps hα h0 h
  have h524 := returns524_actual hK hs hc hsK b z
  obtain ⟨σ, hm, hσ, -⟩ := thmA_plane_rational hs hK hc hsK hν hν' (hc ▸ hz) Rel.rellich_sector h524
  have hσ' : (σ : Measure (OnePoint ℂ)) = stringS (len α) α b z := by
    rw [hσ, ← stringS_model, hK.isLen.eq_len]
  have e : (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) := by
    rw [hσ', stringR_small h, stringR_model]
  have key : ∀ {per : Bool} {a g : ℝ} (G : Frames per (π*α) a g), PresetAt c.p c.s G → Weak ν b σ G :=
    Lines.weak_preset hK hs hc hsK hν hν' hz Rel.rellich_sector h524 hσ' (π*α) hc.symm
  have : ∀ i, IsFiniteMeasure (centR α b z i) := centR_fin_small h0 h b z
  exact ⟨σ, hm, e, fun a g φ G P F R hG hP hF hR =>
    limit_of_weak hν hν' hz hm e (lengR_pos_small h) (key G hG) (key P hP) (key F hF) (key R hR)⟩

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1, 1 - α = p/s, p and s coprime.**  The assertions are
those of `thmA_plane` with the lengths, angles and densities of Definition 1.1 at (α,b,z), for the images of the prescribed
eigenbases and Baxter polynomials at the angle 1 - α (`TurnedAt`).  There is no premise. -/
theorem thmA_plane_large (hps : p.Coprime s) (hα : 1 - α = p / s) (h : 1/2 < α) (h1 : α < 1) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : Frames false (π*α) a g) (P : Frames true (π*α) φ 0) (F : Frames false (π*α) (-a) (-g))
        (R : Frames true (π*α) (-φ) 0), TurnedAt p s G → TurnedAt p s P → TurnedAt p s F → TurnedAt p s R →
          StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R := by
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := model_of hps hα (by linarith) (by linarith)
  have e : π - π*α = c.t := by rw [hc]; ring
  obtain ⟨σ, hm, hσ, H⟩ := thmA_plane_rational_large h h1 hs hK hc hsK hν hν' hz Rel.rellich_sector
    (returns524_actual hK hs hc hsK (-b) z)
  exact ⟨σ, hm, hσ, fun a g φ G P F R hG hP hF hR => H a g φ G P F R ((turned_iff e G).2 hG) ((turned_iff e P).2 hP)
    ((turned_iff e F).2 hF) ((turned_iff e R).2 hR)⟩

/-! ### The form of the statement files -/

section Statement
open Main Lines

/-- **Theorem A(i), (ii) (01_statement.tex:122-143) for the finite chains (1.1) with the anisotropies ±cos πα,
α = p/s ∈ (0,1/2], p and s coprime**, for arbitrary J ≠ 0, h, end fields or twist e, real b, 0 < ν ≤ 1/2, and z with
P_z(b,z) = ν - 1/2.  l, T, H is the solution of the integral equations of Section 4.  The joint eigenbases B and the roots w are
those of the prescription 02_spectrum.tex:197-211 (`PresetRoots`; they exist, `exists_basis`).  There is no premise on the
chain. -/
theorem theorem_A (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, PresetRoots p s (B n) (w n))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α z (l b z) (T b z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α z (l b z) (T b z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S := by
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := model_of hps hα h0 h
  exact theorem_A_rational hK hs hc hsK hS hJ B Rel.rellich_sector hw hν0 hν1 hd (returns524_actual hK hs hc hsK b z)

/-- **Theorem A(i), (ii) for the finite chains (1.1) with Δ = cos πα, 1/2 < α < 1, 1 - α = p/s, p and s coprime**, in the
rapidities of the chain itself, for arbitrary J ≠ 0, h, end fields or twist e, real b, 0 < ν ≤ 1/2, and z with
P_z(-b,z) = ν - 1/2 for the angle 1 - α.  The roots iπ - w of the transformed chain are those of the prescription
02_spectrum.tex:197-211 at the angle 1 - α (they exist, `exists_basis_large`).  There is no premise on the chain. -/
theorem theorem_A_large (hps : p.Coprime s) (hα : 1 - α = p / s) (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, PresetRoots p s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
      (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := model_of hps hα (by linarith) (by linarith)
  exact theorem_A_rational_large h1 h2 hK hs hc hsK hS hJ B Rel.rellich_sector hw hν0 hν1 hd
    (returns524_actual hK hs hc hsK (-b) z)

/-- **There are eigenbases with the roots of the prescription** for every chain with Δ = ±cos πα, 0 < α < 1, and all lengths, and
these points are roots of the Baxter polynomials for the transfer matrices (`Roots`). -/
theorem exists_basis {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (h0 : 0 < α) (h1 : α < 1) (neg : Bool) (e : Boundary) (p : ℕ) {s : ℕ}
    (hs : 0 < s) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, PresetRoots p s (B n) (w n) ∧ Roots (B n) (w n) :=
  exists_preset hJ h' h0 h1 neg e p hs Rel.rellich_sector

/-- The same for the bases and roots in `theorem_A_large`. -/
theorem exists_basis_large {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) (h0 : 0 < α) (h1 : α < 1) (e : Boundary) (p : ℕ) {s : ℕ}
    (hs : 0 < s) :
    ∃ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, PresetRoots p s (neg := true) (recast (B n) (large_angle α)) (fun i k => mirror (w n i k)) ∧
        Roots (neg := false) (α := α) (B n) (w n) :=
  exists_preset_large hJ h' h0 h1 e p hs Rel.rellich_sector
end Statement

#print axioms model_of
#print axioms exists_frames
#print axioms exists_frames_large
#print axioms thmA_plane
#print axioms thmA_plane_large
#print axioms theorem_A
#print axioms theorem_A_large
#print axioms exists_basis
#print axioms exists_basis_large
end XXZ.AnnalsGibbs.TBA.Bridge.Rational
end
