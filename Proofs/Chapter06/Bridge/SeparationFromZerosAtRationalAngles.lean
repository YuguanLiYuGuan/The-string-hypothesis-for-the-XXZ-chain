import Bridge.StepsPhase
import AnnalsGibbs.ClaudeTBATruncN

/-!
(6.2) for the finite chains (13b_precision.tex:76-87): near a compact interval [x₁,x₂] without an excluded point, for
0 < δ < L^{-2} and at distance at least δ from the zeros of 1 + Ψ_U,

  |1 + Ψ_U| ≥ c₃ δ max(1,|Ψ_U|).

The law is the Gibbs law e^{-bE} on the joint eigenvectors i of the sector N = m_L, m_L/L → ν, 0 < ν < 1, p_z(b,z) = ν - 1/2.  In
the coordinate w = x + iy of the real interval of the paper, the zeros are those in {x₁-2τ < Re w < x₂+2τ, |Im w| < 2τ}, and w
lies in {x₁-τ ≤ Re w ≤ x₂+τ, |Im w| ≤ τ}.  With probability tending to one these zeros, for all types considered, form a list p
of at most C₂L points, with their multiplicities (`Trunc.ZeroList`), and the inequality holds for all types, δ and w at the same
time.

* `separate_ordinary`: finitely many rows with a successor, Δ = cos πα, 0 < α ≤ 1/2, rational or not.
* `separate_terminal`: all types of the table at a rational angle, the ordinary rows j < J and both types of the last pair.
* `separate_isotropic`, `separate_easyAxis`: the rows k ≤ N at Δ = 1 and Δ > 1.
There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Gibbs.Bond (pressure)
open Raw (likely)
open Trunc (ZeroList PhaseOn typesJ psiP psiJ psiRow lastSg)
open Har (Rect)

section General
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {x₁ x₂ : ℝ} {κ : Type*} (T : Finset κ)
  {Ψ : κ → (Σ L, Ω L) → ℂ → ℂ} {σ : κ → ℝ} {q : ℕ}

/-- `Trunc.rect_zeros` with (6.2) written out: the bounds Re p' ≥ b₀ > 0 and |p'| ≤ M of the phases near [x₁,x₂] give the list of
the zeros and (6.2). -/
theorem separate_of_phase (hσ : ∀ i, σ i * σ i = 1) (hq : 0 < q) (h : ∀ j ∈ T, ∃ τ b₀ M : ℝ, 0 < τ ∧ 0 < b₀ ∧
      ∀ᶠ i in likely ℙ, PhaseOn (Rect x₁ x₂ 0 τ) (σ j) ((q * i.1 : ℕ) : ℝ) b₀ M (Ψ j i)) :
    ∃ (τ : ℝ) (k : (Σ L, Ω L) → ℕ) (p : ∀ i, Fin (k i) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {i | ¬ (k ⟨L, i⟩ : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧ ZeroList ℙ T Ψ (Rect x₁ x₂ 0 (2*τ)) p ∧
      Tendsto (fun L => ℙ L {i | ¬ ∀ j ∈ T, ∀ δ : ℝ, 0 < δ → δ < ((L:ℝ)^2)⁻¹ → ∀ w ∈ CRect x₁ x₂ 0 τ,
        (∀ y ∈ Rect x₁ x₂ 0 (2*τ), 1 + Ψ j ⟨L, i⟩ y = 0 → δ ≤ dist w y) →
          c₃ * δ * max 1 ‖Ψ j ⟨L, i⟩ w‖ ≤ ‖1 + Ψ j ⟨L, i⟩ w‖}) atTop (𝓝 0) := by
  obtain ⟨τ, k, p, C₂, c₃, h1, -, h2, h3, h4, -, h5⟩ := Trunc.rect_zeros ℙ T hσ hq h one_pos
  exact ⟨τ, k, p, C₂, c₃, h1, h2, by simpa only [Fintype.card_fin] using h3, h4, h5⟩
end General

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν x₁ x₂ : ℝ} [∀ L, Nonempty (Sector L (m L))] (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν < 1)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (h12 : x₁ ≤ x₂)

set_option quotPrecheck false

/-! ### Δ = cos πα, 0 < α ≤ 1/2 -/

section EasyPlane
variable {α : ℝ} (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

local notation "𝐅[" i "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (Sigma.fst i)
local notation "ℙ" => gibbs per (π*α) a g V b

include hm hν hν' hn h12 hF hz hx

/-- **(6.2) for finitely many rows with a successor**, 0 < α ≤ 1/2 rational or not, with the function Ψ_j(w) of the row j at the
point w of the line of its string centres (`Trunc.psiP`). -/
theorem separate_ordinary (h0 : 0 < α) (h1 : α ≤ 1/2) (T : Finset ℕ) (hT : ∀ j ∈ T, 1 ≤ j ∧ ((j+1:ℕ):ℕ∞) ≤ len α) :
    ∃ (τ : ℝ) (k : (Σ L, Sector L (m L)) → ℕ) (p : ∀ i, Fin (k i) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {i | ¬ (k ⟨L, i⟩ : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      ZeroList ℙ T (fun j i => psiP 𝐡[i] 𝐅[i] α j) (Rect x₁ x₂ 0 (2*τ)) p ∧
      Tendsto (fun L => ℙ L {i | ¬ ∀ j ∈ T, ∀ δ : ℝ, 0 < δ → δ < ((L:ℝ)^2)⁻¹ → ∀ w ∈ CRect x₁ x₂ 0 τ,
        let Ψ := psiP ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
          (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) α j
        (∀ y ∈ Rect x₁ x₂ 0 (2*τ), 1 + Ψ y = 0 → δ ≤ dist w y) → c₃ * δ * max 1 ‖Ψ w‖ ≤ ‖1 + Ψ w‖}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  exact separate_of_phase ℙ T (Ψ := fun j i => psiP 𝐡[i] 𝐅[i] α j) (σ := fun j => (row α j).σ) (fun j => Plane.sg_sq α j)
    (ends per a g).r_pos fun j hj => Trunc.phaseOn_ordinary ℙ (isLen_len h0 h1) b z (ends per a g) (ends_unit per a g) r
      (conj_plane hF hr) (num hn _ _) (hol_plane hF hr) (fun _ h2 h3 => sec_plane hF h0 h1 hm hν hν' hn hz h2 h3) h12 hx
      (hT j hj).1 (hT j hj).2

/-- **(6.2) for all types at a rational angle** α = p/s ∈ (0,1/2], s = u_J + v_J: the ordinary rows j < J and both types of the
last pair (`Trunc.typesJ`, `Trunc.psiJ`), with ω_* = (-1)^{prN}. -/
theorem separate_terminal {J : ℕ} (hJ : Complete α J) {p₀ : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p₀) :
    ∃ (τ : ℝ) (k : (Σ L, Sector L (m L)) → ℕ) (p : ∀ i, Fin (k i) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {i | ¬ (k ⟨L, i⟩ : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      ZeroList ℙ (typesJ J) (fun n i => psiJ 𝐡[i] (((-1 : ℂ)^((ends per a g).r * m i.1))^p₀) 𝐅[i] α J n)
        (Rect x₁ x₂ 0 (2*τ)) p ∧
      Tendsto (fun L => ℙ L {i | ¬ ∀ n ∈ typesJ J, ∀ δ : ℝ, 0 < δ → δ < ((L:ℝ)^2)⁻¹ → ∀ w ∈ CRect x₁ x₂ 0 τ,
        let Ψ := psiJ ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
          (((-1 : ℂ)^((ends per a g).r * m L))^p₀) (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) α J n
        (∀ y ∈ Rect x₁ x₂ 0 (2*τ), 1 + Ψ y = 0 → δ ≤ dist w y) → c₃ * δ * max 1 ‖Ψ w‖ ≤ ‖1 + Ψ w‖}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots hF
  have hL := hJ.isLen
  have h2 := fun (j : ℕ) (h3 : 1 ≤ j) (h4 : (j:ℕ∞) ≤ (J:ℕ∞)) =>
    sec_plane hF hL.pos hL.le_half hm hν hν' hn hz h3 (h4.trans hL.eq_len.le)
  refine separate_of_phase ℙ (typesJ J)
    (Ψ := fun n i => psiJ 𝐡[i] (((-1 : ℂ)^((ends per a g).r * m i.1))^p₀) 𝐅[i] α J n)
    (σ := Sum.elim (fun j => (row α j).σ) (lastSg α J)) (by
      rintro (j | (_ | _))
      · exact Plane.sg_sq α j
      · exact Plane.sg_sq α J
      · exact (neg_mul_neg _ _).trans (Plane.sg_sq α J)) (ends per a g).r_pos ?_
  rintro (j | c) hj
  · have hj' := Finset.mem_Ico.1 (Finset.inl_mem_disjSum.1 hj)
    exact Trunc.phaseOn_ordinary ℙ hL b z (ends per a g) (ends_unit per a g) r (conj_plane hF hr) (num hn _ _)
      (hol_plane hF hr) h2 h12 hx hj'.1 (by exact_mod_cast hj'.2)
  · exact Trunc.phaseOn_terminal ℙ hL b z (ends per a g) (ends_unit per a g) r (conj_plane hF hr) (num hn _ _)
      (hol_plane hF hr) h2 h12 hx rfl (ς := fun i => ((-1 : ℂ)^((ends per a g).r * m i.1))^p₀) (fun i => Har.omega_sq _ p₀)
      (fun i => Har.omega_eq _ hp) c
end EasyPlane

/-! ### Δ = 1 -/

section Isotropic
variable (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
  (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
  (hz : HasDerivAt (pressure b 1) (ν-1/2) z) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)

local notation "𝐅[" i "]" => fusedT (ends per a g) id (fun _ => 1) 1 (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h id (fun _ => 1) Complex.I (Sigma.fst i)
local notation "ℙ" => gibbsD 1 per a g V b

include hm hν hν' hn h12 hF hl hT hz hx in
/-- **(6.2) for the rows k ≤ N at Δ = 1**, with the function Ψ_k(w) at the point w of the line of the string centres
(`Trunc.psiRow`). -/
theorem separate_isotropic (N : ℕ) :
    ∃ (τ : ℝ) (k : (Σ L, Sector L (m L)) → ℕ) (p : ∀ i, Fin (k i) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {i | ¬ (k ⟨L, i⟩ : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiRow 𝐡[i] 𝐅[i] 1 j) (Rect x₁ x₂ 0 (2*τ)) p ∧
      Tendsto (fun L => ℙ L {i | ¬ ∀ j ∈ Finset.Icc 1 N, ∀ δ : ℝ, 0 < δ → δ < ((L:ℝ)^2)⁻¹ → ∀ w ∈ CRect x₁ x₂ 0 τ,
        let Ψ := psiRow ((ends per a g).h id (fun _ => 1) Complex.I L) (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) 1 j
        (∀ y ∈ Rect x₁ x₂ 0 (2*τ), 1 + Ψ y = 0 → δ ≤ dist w y) → c₃ * δ * max 1 ‖Ψ w‖ ≤ ‖1 + Ψ w‖}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_isotropic hF
  exact separate_of_phase ℙ (Finset.Icc 1 N) (Ψ := fun j i => psiRow 𝐡[i] 𝐅[i] 1 j) (σ := fun _ => 1) (fun _ => one_mul 1)
    (ends per a g).r_pos fun j hj => Trunc.phaseOn_isotropic ℙ (hl z b) (hT z b) (ends per a g) (ends_unit per a g) r
      (conj_isotropic hF hr) (num hn _ _) (hol_isotropic hF hr) (fun _ hD => sec_isotropic hF hm hl hT hν hν' hn hz hD) h12 hx
      (Finset.mem_Icc.1 hj).1
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L))
  {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
  (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
  (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π)

local notation "𝐅[" i "]" =>
  fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) (Sigma.fst i) (f (Sigma.fst i) (Sigma.snd i))
local notation "𝐡[" i "]" => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Sigma.fst i)
local notation "ℙ" => gibbsD Δ per a g V b

include hm hν hν' hn h12 hΔ hF hl hT hz hx in
/-- **(6.2) for the rows k ≤ N, Δ > 1**, t = arcosh Δ, for a compact interval in (0,2π) without π. -/
theorem separate_easyAxis (N : ℕ) :
    ∃ (τ : ℝ) (k : (Σ L, Sector L (m L)) → ℕ) (p : ∀ i, Fin (k i) → ℂ) (C₂ c₃ : ℝ), 0 < τ ∧ 0 < c₃ ∧
      Tendsto (fun L => ℙ L {i | ¬ (k ⟨L, i⟩ : ℝ) ≤ C₂ * L}) atTop (𝓝 0) ∧
      ZeroList ℙ (Finset.Icc 1 N) (fun j i => psiRow 𝐡[i] 𝐅[i] (Real.arcosh Δ) j) (Rect x₁ x₂ 0 (2*τ)) p ∧
      Tendsto (fun L => ℙ L {i | ¬ ∀ j ∈ Finset.Icc 1 N, ∀ δ : ℝ, 0 < δ → δ < ((L:ℝ)^2)⁻¹ → ∀ w ∈ CRect x₁ x₂ 0 τ,
        let Ψ := psiRow ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
          (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (Real.arcosh Δ) j
        (∀ y ∈ Rect x₁ x₂ 0 (2*τ), 1 + Ψ y = 0 → δ ≤ dist w y) → c₃ * δ * max 1 ‖Ψ w‖ ≤ ‖1 + Ψ w‖}) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_roots_easyAxis hF
  exact separate_of_phase ℙ (Finset.Icc 1 N) (Ψ := fun j i => psiRow 𝐡[i] 𝐅[i] (Real.arcosh Δ) j) (σ := fun _ => 1)
    (fun _ => one_mul 1) (ends per a g).r_pos fun j hj => Trunc.phaseOn_easyAxis ℙ hΔ (hl z b) (hT z b) (ends per a g)
      (ends_unit per a g) r (conj_easyAxis hF hr) (num hn _ _) (hol_easyAxis hF hr)
      (fun _ hD => sec_easyAxis hF hΔ hm hl hT hν hν' hn hz hD) h12 hx (Finset.mem_Icc.1 hj).1
end EasyAxis

#print axioms separate_ordinary
#print axioms separate_terminal
#print axioms separate_isotropic
#print axioms separate_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
