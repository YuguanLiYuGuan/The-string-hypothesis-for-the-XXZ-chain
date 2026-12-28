import Bridge.Large
import Bridge.Boundary
import StringsIX.ThermoConclusion

/-!
Theorem A(i), (ii) for the finite chains with Δ = cos πα, 0 < α < 1.

`Final.lean` and `Large.lean` have the premises clustering, p = P, (P3), and at rational angles Rellich's theorem and (5.24).  The
first three are theorems now: `clusters`, `pressure_easyPlane` (`Uncond.lean`) and `mid428` (`Boundary.lean`).

* `thmA_plane_irrational`: 0 < α < 1 irrational, no premise on the chains.
* `thmA_plane_rational`, `thmA_plane_rational_large`: α rational.  The premises are `hr`, Rellich's theorem, which is used for
  the selection of the eigenvectors (02_spectrum.tex:200-204; proved in `Rellich.lean`), and `h524`, the relation (5.24) at
  (α,b,z) or at (1-α,-b,z).

For 0 < ν ≤ 1/2 there is a unique z ≤ 0 with p_z(b,z) = ν - 1/2 (`Gibbs.Bond.field_unique` of StringsIX, all b and Δ).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Axis Ang Plane Seg Lim Rows
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich)
open XXZ.StringsIX.Resonance.Opp XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.LineMeasures.Cylinder (embed)
open XXZ.StringsIX.LineMeasures (Rows.model)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {α b z ν : ℝ} {J : ℕ} {c : XXZ.StringsIX.Resonance.Model}

theorem lengR_pos_small (h : α ≤ 1/2) (i : Sp (rowsR α)) : 0 < lengR α i := by
  have e1 : rowsR α = len α := ite_eq_left h
  have e2 : lengR α i = i.1.len α := ite_eq_left h
  rw [e2]
  exact len_pos (Λ := len α) ⟨i.1, by rw [← e1]; exact i.2⟩

theorem centR_fin_small (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) (i : Sp (rowsR α)) : IsFiniteMeasure (centR α b z i) := by
  have hL := isLen_len h0 h
  have e1 : rowsR α = len α := ite_eq_left h
  have e2 : rhoR α b z = rhoE (len α) α b z := ite_eq_left h
  have e3 : tauR α b z = tauE (len α) α b z := ite_eq_left h
  have h2 := rowM_fin hL (eqComp hL b z) ⟨i.1, by rw [← e1]; exact i.2⟩
  unfold centR
  rw [e2, e3]
  exact h2

/-- Joint eigenvectors and Baxter polynomials as in the theorems exist for all ends, lengths and sectors (Lemma 2.1). -/
theorem frames_exist (per : Bool) (t a g : ℝ) : Nonempty (General.Frames per t a g) := by
  have h : ∀ L (k : Fin (L+1)), ∃ V f q, Inversion.Reorder.Fusion.Selection.Fixed per L k t a g V f q := fun L k => by
    obtain ⟨V, f, h⟩ := exists_joint per L k t a g
    obtain ⟨q, hq⟩ := h.fixed
    exact ⟨V, f, q, hq⟩
  choose V f q h using h
  exact ⟨⟨V, f, q, h⟩⟩

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 0 < α < 1 irrational.**  Let 0 < ν ≤ 1/2 and p_z(b,z) = ν - 1/2.
The joint eigenvectors and the Baxter polynomials are arbitrary (they exist, `frames_exist`).  The measure σ of (1.6) with the
lengths, angles and densities of Definition 1.1 at (α,b,z) has mass ν and is the limit in probability of the root measures of the
open and the periodic chains, and the roots are assigned to these strings, for all laws conditioned on N = m_L, m_L/L → ν, and for
the full Gibbs law (`Rows.StringLimit`). -/
theorem thmA_plane_irrational (h0 : 0 < α) (h1 : α < 1) (hi : Irrational α) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
          StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R := by
  rcases le_or_gt α (1/2) with h | h
  · have hu := clusters b z (Real.cos (π*α))
    have hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos (π*α)) y = Pr α b y := Eventually.of_forall (pressure_easyPlane h0 h b)
    have hmid : Mid428 α ⊤ b z := mid428 h0 h (inf_of_irrational h0 h hi)
    obtain ⟨σ, hm, hs, -⟩ := theoremA_irrational h0 h hi hν hν' hz hu hP hmid
    have hs' : (σ : Measure (OnePoint ℂ)) = stringS ⊤ α b z := hs.trans stringS_model.symm
    have key : ∀ {per : Bool} {a g : ℝ} (G : General.Frames per (π*α) a g), Weak ν b σ G :=
      fun G => weak_irrational h0 h hi hν hν' hz hu hP hmid hs' G
    have e : (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) := by
      rw [hs', ← (len_eq_top_iff h0 h).2 hi, stringR_small h, stringR_model]
    have : ∀ i, IsFiniteMeasure (centR α b z i) := centR_fin_small h0 h b z
    exact ⟨σ, hm, e, fun a g φ G P F R =>
      limit_of_weak hν hν' hz hm e (lengR_pos_small h) (key G) (key P) (key F) (key R)⟩
  · have h2 : (0:ℝ) < 1 - α := by linarith
    have h3 : 1 - α ≤ 1/2 := by linarith
    have hi' : Irrational (1 - α) := by simpa using hi.natCast_sub 1
    exact theoremA_irrational_large h h1 hi hν hν' hz (clusters (-b) z _)
      (Eventually.of_forall (pressure_easyPlane h2 h3 (-b))) (mid428 h2 h3 (inf_of_irrational h2 h3 hi'))

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 0 < α ≤ 1/2 rational.**  c is the model with c.t = πα = πp/s, p
and s coprime (`Rows.exists_model`).  The eigenvectors and Baxter polynomials are the prescribed ones of Section 2.2 (`Preset`;
they exist by `hr`).  Premises: `hr`, Rellich's theorem; `h524`, (5.24) at the point (b,z). -/
theorem thmA_plane_rational (hs : c.strip) (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) (hν : 0 < ν)
    (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (h524 : Returns524 c α J b z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := J) α) (stepS α) (lenS α) (centS J α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false c.t a g) (P : General.Frames true c.t φ 0) (F : General.Frames false c.t (-a) (-g))
        (R : General.Frames true c.t (-φ) 0), Preset c G → Preset c P → Preset c F → Preset c R →
          TheoremA J α b z ν σ G P F R :=
  have h0 := hJ.isLen.pos
  have h1 := hJ.isLen.le_half
  theoremA_rational hs hJ hα hsJ hν hν' hz hr (clusters b z _)
    (Eventually.of_forall fun y => by rw [hα]; exact pressure_easyPlane h0 h1 b y) (mid428 h0 h1 hJ.isLen) h524

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1 rational.**  c is the model with c.t = π(1-α), and the
eigenvectors and Baxter polynomials are the images of the prescribed ones at 1-α (`Turned`, 02_spectrum.tex:268-284).  Premises:
`hr`, Rellich's theorem; `h524`, (5.24) at the point (1-α,-b,z). -/
theorem thmA_plane_rational_large (h : 1/2 < α) (h1 : α < 1) (hs : c.strip) (hJ : Complete (1-α) J) (hα : c.t = π * (1-α))
    (hsJ : c.s = Src.dimD (1-α) J) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
    (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (h524 : Returns524 c (1-α) J (-b) z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startR α) (stepS α) (lengR α) (centR α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0),
          Turned c G → Turned c P → Turned c F → Turned c R →
            StringLimit (startR α) (stepS α) (lengR α) (centR α b z) b z ν σ G P F R :=
  have h2 := hJ.isLen.pos
  have h3 := hJ.isLen.le_half
  theoremA_rational_large h h1 hs hJ hα hsJ hν hν' hz hr (clusters (-b) z _)
    (Eventually.of_forall fun y => by rw [hα]; exact pressure_easyPlane h2 h3 (-b) y) (mid428 h2 h3 hJ.isLen) h524

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.field_unique
#print axioms frames_exist
#print axioms thmA_plane_irrational
#print axioms thmA_plane_rational
#print axioms thmA_plane_rational_large
end XXZ.AnnalsGibbs.TBA.Bridge
end
