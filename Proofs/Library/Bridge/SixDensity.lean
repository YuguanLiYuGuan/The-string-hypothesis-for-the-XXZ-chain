import AnnalsGibbs.ClaudeTBAGapC14
import AnnalsGibbs.ClaudeTBAGapD12
import Bridge.SixStrong
import Bridge.SixPieceC

/-!
The densities in Theorem 6.1, 13b_precision.tex:10-13, 87-88 and 312-319: per rL the available positions of a type have the
density T_j and the occupied positions the density ρ_j, on every compact interval without excluded points.  Per L both are
multiplied by r, where r = 2 for open chains (`NumLim.per_L`).

`NumLim` states that the number of the points of a random set, divided by N_L, converges in probability.

* `avail_of_phase`: functions Ψ_L with the phase limit (6.1), `Har.PhaseLim`.
* `avail_isotropic`, `avail_easyAxis`, `avail_ordinary`, `avail_terminal`: the functions Ψ_j of the rows in the coordinate of the
  string centres, under the premises of `Trunc.phaseOn_isotropic` and so on, which are the inputs of Theorem A.  They follow from
  `Pairs.density_*_of_est`, where the error is uniform in the subintervals.  `avail_circle`: the positions on ℝ/2πℤ.
* `occupied`: the strings of Theorem A(ii).  `Strong.centres`: the set of the centres of the strings of Theorem 6.1;
  `Strong.centres_line` and `Strong.centres_circle` for intervals.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Seg
open Inv (HolExt SecEst UnitTwist)

/-! ### Numbers of points -/

section General
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℕ} {β : ∀ L, Ω L → Type*}
  {A : ∀ L ω, Set (β L ω)} {m x₁ x₂ : ℝ}

/-- With probability tending to one the random set A_L is finite and the number of its points divided by N_L differs from m by at
most ε, for every ε > 0. -/
def NumLim (P : ∀ L, Measure (Ω L)) (N : ℕ → ℕ) {β : ∀ L, Ω L → Type*} (A : ∀ L ω, Set (β L ω)) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ ((A L ω).Finite ∧ |((A L ω).ncard : ℝ) / N L - m| ≤ ε)}) atTop (𝓝 0)

theorem NumLim.lim (h : NumLim P N A m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |((A L ω).ncard : ℝ) / N L - m|}) atTop (𝓝 0) :=
  tendsto_sub (h (ε/2) (half_pos hε)) (Eventually.of_forall fun L ω h1 h2 => by
    have h3 : ε ≤ |((A L ω).ncard : ℝ) / N L - m| := h1
    linarith [h2.2])

/-- The density per L is r times the density per rL (13b_precision.tex:12-13). -/
theorem NumLim.per_L {r : ℕ} (hr : 0 < r) (h : NumLim P (fun L => r * L) A m) : NumLim P (fun L => L) A (r * m) := fun ε hε => by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine tendsto_sub (h (ε/r) (by positivity)) (Eventually.of_forall fun L ω h1 h2 => h1 ⟨h2.1, ?_⟩)
  have e : ((A L ω).ncard : ℝ) / L - r * m = r * (((A L ω).ncard : ℝ) / ((r * L : ℕ) : ℝ) - m) := by
    rw [mul_sub, Nat.cast_mul, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hr'.ne']
  rw [e, abs_mul, abs_of_pos hr']
  exact (le_div_iff₀' hr').1 h2.2

/-- Sets with the same number of points with probability tending to one. -/
theorem NumLim.congr {β' : ∀ L, Ω L → Type*} {A' : ∀ L ω, Set (β' L ω)} (h : NumLim P N A m)
    (h' : ∀ᶠ a : Σ L, Ω L in likely P, (A a.1 a.2).Finite → (A' a.1 a.2).Finite ∧ (A' a.1 a.2).ncard = (A a.1 a.2).ncard) :
    NumLim P N A' m := fun ε hε => by
  have h1 : ∀ᶠ a : Σ L, Ω L in likely P, (A a.1 a.2).Finite ∧ |((A a.1 a.2).ncard : ℝ) / N a.1 - m| ≤ ε := h ε hε
  have h2 : ∀ᶠ a : Σ L, Ω L in likely P, (A' a.1 a.2).Finite ∧ |((A' a.1 a.2).ncard : ℝ) / N a.1 - m| ≤ ε := by
    filter_upwards [h1, h'] with a h3 h4
    exact ⟨(h4 h3.1).1, by rw [(h4 h3.1).2]; exact h3.2⟩
  exact h2

/-- The same statement with an intersection and an integral from x₁ to x₂. -/
theorem NumLim.interval {p : ∀ L, Ω L → ℝ → Prop} {T : ℝ → ℝ} (h12 : x₁ ≤ x₂)
    (h : NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | p L ω x}) (∫ x in Icc x₁ x₂, T x)) :
    NumLim P N (fun L ω => {x | p L ω x} ∩ Icc x₁ x₂) (∫ x in x₁..x₂, T x) := by
  rw [intervalIntegral.integral_of_le h12, ← integral_Icc_eq_integral_Ioc]
  exact h.congr (Eventually.of_forall fun a h2 => by rw [inter_comm]; exact ⟨h2, rfl⟩)

/-! ### The available positions -/

/-- From the density on all subintervals to the number of the available positions in the coordinate w = u + is of the string
centres. -/
theorem avail_of_dens {Ψ : ∀ L, Ω L → ℂ → ℂ} {f : ℝ → ℝ} {a₀ : ℂ} {s : ℝ} (h1 : a₀.re = 0) (h2 : a₀.im = -s)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ Pairs.HasDens (Pairs.PosPsi (Ψ L ω) x₁ x₂ s) (N L) ε f x₁ x₂})
      atTop (𝓝 0)) :
    NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | Pos (fun w => Ψ L ω (w + a₀)) x}) (∫ x in Icc x₁ x₂, f x) := by
  have e : a₀ = -(s * Complex.I) := by apply Complex.ext <;> simp [h1, h2]
  have e1 : ∀ L ω, {x ∈ Icc x₁ x₂ | Pos (fun w => Ψ L ω (w + a₀)) x} = Pairs.PosPsi (Ψ L ω) x₁ x₂ s := fun L ω => by
    ext x
    simp only [Pos, Pairs.PosPsi, e, ← sub_eq_add_neg]
  intro ε hε
  simp only [e1]
  rcases le_or_gt x₁ x₂ with h12 | h12
  · refine tendsto_sub (h ε hε) (Eventually.of_forall fun L ω h3 h4 => h3 ?_)
    have h5 := h4 x₁ (left_mem_Icc.2 h12) x₂ (right_mem_Icc.2 h12) h12
    rwa [Pairs.posPsi_inter (left_mem_Icc.2 h12) (right_mem_Icc.2 h12), intervalIntegral.integral_of_le h12,
      ← integral_Icc_eq_integral_Ioc] at h5
  · simp [Pairs.PosPsi, Icc_eq_empty (not_le.2 h12), hε.le]

/-- **The density of the available positions** (13b_precision.tex:10-13, 60-62 and 87-88).  Let σ = ±1 and N_L → ∞.  Let
p_L' = σΨ_L'/(2πiN_LΨ_L) converge in probability, uniformly on the compact subsets of a rectangle about [x₁,x₂] - is, to a
holomorphic function which is equal to T > 0 on the interval, and let Ψ_L be holomorphic without zeros near the interval with
probability tending to one.  Then the number of the available positions of Ψ_L in [x₁,x₂] divided by N_L tends in probability to
the integral of T. -/
theorem avail_of_phase {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : Tendsto N atTop atTop) {Ψ : ∀ L, Ω L → ℂ → ℂ} {T : ℝ → ℝ} {s τ : ℝ}
    (hτ : 0 < τ) (h : Har.PhaseLim P σ (fun L => (N L : ℝ)) Ψ T x₁ x₂ s τ) (hT : ∀ x ∈ Icc x₁ x₂, 0 < T x)
    (hZ : ∀ᶠ a : Σ L, Ω L in likely P, Pairs.Regular (Ψ a.1 a.2) x₁ x₂ s) {a₀ : ℂ} (h1 : a₀.re = 0) (h2 : a₀.im = -s) :
    NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | Pos (fun w => Ψ L ω (w + a₀)) x}) (∫ x in Icc x₁ x₂, T x) := by
  obtain ⟨q, q1, q2, q3⟩ := h
  have hin : ∀ x ∈ Icc x₁ x₂, (x:ℂ) - s * Complex.I ∈ Har.Rect x₁ x₂ s τ := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [show ((x:ℂ) - s * Complex.I).re = x by simp]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [show ((x:ℂ) - s * Complex.I).im + s = 0 by simp, abs_zero]; exact hτ
  have hq : ∀ x ∈ Icc x₁ x₂, q ((x:ℂ) - s * Complex.I) = T x := fun x hx => q2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : Continuous fun x : ℝ => (x:ℂ) - s * Complex.I := by fun_prop
  have hTc : ContinuousOn T (Icc x₁ x₂) :=
    (Complex.continuous_re.comp_continuousOn (q1.continuousOn.comp hc.continuousOn hin)).congr fun x hx => by
      change T x = (q ((x:ℂ) - s * Complex.I)).re
      rw [hq x hx, Complex.ofReal_re]
  refine avail_of_dens h1 h2
    (Pairs.density_likely P (N := fun L => (N L : ℝ)) hTc hT (tendsto_natCast_atTop_atTop.comp hN) hσ hZ fun η hη => ?_).2
  have h3 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ ∃ w ∈ (fun x : ℝ => (x:ℂ) - s * Complex.I) '' Icc x₁ x₂,
      η/2 ≤ ‖Har.dph σ (N a.1) (Ψ a.1 a.2) w - q w‖ := by
    refine (q3 _ (isCompact_Icc.image hc) (image_subset_iff.2 hin) (η/2) (half_pos hη)).congr fun L => ?_
    simp only [mem_ofPred_eq, not_not]
  have h4 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ ∃ x ∈ Icc x₁ x₂,
      η ≤ |Har.DD (N a.1) (Ψ a.1 a.2) ((x:ℂ) - s * Complex.I) - -2 * σ * T x| := by
    filter_upwards [h3, hZ] with a h5 h6
    rintro ⟨x, hx, h7⟩
    obtain ⟨U, u1, u2, u3, u4⟩ := h6
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [Har.DD_dph hσ2 _ (u2.differentiableAt (u1.mem_nhds (u4 x hx))) (u3 _ (u4 x hx))] at h7
    set D := Har.dph σ (N a.1) (Ψ a.1 a.2) ((x:ℂ) - s * Complex.I) with hD
    have h8 : ‖D - q ((x:ℂ) - s * Complex.I)‖ < η/2 := by
      by_contra h9; exact h5 ⟨_, mem_image_of_mem _ hx, not_lt.1 h9⟩
    rw [hq x hx] at h8
    have h9 := Complex.abs_re_le_norm (D - T x)
    rw [Complex.sub_re, Complex.ofReal_re] at h9
    rw [show -2 * σ * D.re - -2 * σ * T x = (-2 * σ) * (D.re - T x) by ring, abs_mul, abs_mul, hσ1, abs_neg, abs_two] at h7
    linarith
  have h5 : Tendsto (fun L => P L {ω | ¬ ¬ ∃ x ∈ Icc x₁ x₂,
    η ≤ |Har.DD (N L) (Ψ L ω) ((x:ℂ) - s * Complex.I) - -2 * σ * T x|}) atTop (𝓝 0) := h4
  simpa only [not_not] using h5

end General

section Rows
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {x₁ x₂ : ℝ}

/-- **Theorem 6.1, the density of the available positions at Δ = 1** (13b_precision.tex:10-13): per rL it is T_j on every compact
interval [x₁,x₂] without the point 0, for every length j ≥ 1. -/
theorem avail_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i)) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ 1 0 1 {0} (fun L => e.h id (fun _ => 1) Complex.I L) F (fun L => e.r * L) D
      (lineModel.fAx (holes l T) (D-1)) (d D)) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    NumLim ℙ (fun L => e.r * L) (fun L ω => {x ∈ Icc x₁ x₂ | Pos (psiRow (e.h id (fun _ => 1) Complex.I L) (F L ω) 1 j) x})
      (∫ x in Icc x₁ x₂, T j x) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact avail_of_dens (a₀ := rowSh 1 (i+1)) (by simp [rowSh]) (by simp [rowSh]; ring)
    (Pairs.density_isotropic_of_est ℙ hl hT e he r hr hν hF h32 i hx).2

/-- **Theorem 6.1, the density of the available positions for Δ > 1** (13b_precision.tex:10-13): per rL it is T_j on every
compact interval [x₁,x₂] in (0,2π) without the point π, for every length j ≥ 1. -/
theorem avail_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) (e : Ends) (he : UnitTwist e)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)
      {x | Real.sin x = 0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h32 : ∀ D : ℕ, 2 ≤ D → SecEst ℙ (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) F (fun L => e.r * L) D
      (fun x => (circleModel Δ hΔ).fAx (holes l T) (D-1) (x : Circ)) (d D))
    (hx : ∀ x ∈ Icc x₁ x₂, 0 < x ∧ x < 2*π ∧ x ≠ π) {j : ℕ} (hj : 1 ≤ j) :
    NumLim ℙ (fun L => e.r * L) (fun L ω => {x ∈ Icc x₁ x₂ |
      Pos (psiRow (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (Real.arcosh Δ) j) x})
      (∫ x in Icc x₁ x₂, T j (x : Circ)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact avail_of_dens (f := fun x => T (i+1) (x : Circ)) (a₀ := rowSh (Real.arcosh Δ) (i+1)) (by simp [rowSh])
    (by simp only [rowSh, Complex.im_ofReal_mul, Complex.I_im, mul_one]; push_cast; ring)
    (Pairs.density_easyAxis_of_est ℙ hΔ hl hT e he r hr hν hF h32 i hx).2

end Rows

section Plane
open Plane Ang
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (ℙ L)] {n : ∀ L, Ω L → ℕ} {x₁ x₂ : ℝ} {α : ℝ} {J : ℕ} {Λ : ℕ∞} (hL : IsLen α Λ) (b z : ℝ) (e : Ends)
  (he : UnitTwist e) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
  (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {d : ℕ → ℂ → ℂ} (h32 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → SecEst ℙ (π*α) (Ang.phD α j) (π * (row α j).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (Inv.dimR α j)
    (fDf α (fun i => (hole α b z i).fn) j) (d j)) (hx : ∀ x ∈ Icc x₁ x₂, x ≠ 0)
include hL he hr hν hF h32 hx

/-- **Theorem 6.1, the density of the available positions for 0 ≤ Δ < 1, rows j < Λ** (13b_precision.tex:10-13): per rL it is T_j
on every compact interval [x₁,x₂] without the point 0.  At an irrational angle Λ = ∞ and these are all types. -/
theorem avail_ordinary {j : ℕ} (h1 : 1 ≤ j) (h2 : ((j+1:ℕ):ℕ∞) ≤ Λ) :
    NumLim ℙ (fun L => e.r * L)
      (fun L ω => {x ∈ Icc x₁ x₂ | Pos (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) α j) x})
      (∫ x in Icc x₁ x₂, TE α b z j x) :=
  avail_of_dens (rowTau_re α j) (by simp only [rowTau, tU, Har.hgtO, Complex.im_ofReal_mul, Complex.I_im, mul_one])
    (Pairs.density_ordinary_of_est ℙ hL b z e he r hr hν hF h32 h1 h2 hx).2

/-- **Theorem 6.1, the density of the available positions of both terminal types at a rational angle** (13b_precision.tex:10-13
and 37-43): per rL it is T_J for the type U (b' = false) and for the type V (b' = true), on every compact interval [x₁,x₂]
without the point 0.  Here ς = ω_* is the sign of (3.11), Q(w + 2sη) = ςQ(w). -/
theorem avail_terminal (hΛ : Λ = J) {ς : (Σ L, Ω L) → ℂ} (hς : ∀ a, ς a * ς a = 1)
    (hQ : ∀ a w, Qplane (r a.1 a.2) (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) =
      ς a * Qplane (r a.1 a.2) w) (b' : Bool) :
    NumLim ℙ (fun L => e.r * L) (fun L ω => {x ∈ Icc x₁ x₂ | Pos (psiL (ς ⟨L, ω⟩) (F L ω) α J b') x})
      (∫ x in Icc x₁ x₂, TE α b z J x) := by
  have hJ : Complete α J := IsLen.complete (hΛ ▸ hL)
  have hς0 : ∀ a, ς a ≠ 0 := fun a h0 => by have := hς a; rw [h0, zero_mul] at this; exact zero_ne_one this
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p := by
    obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α J
    rw [sub_eq_zero.1 hJ.d_last] at p1
    exact ⟨m1 + m2, by push_cast; linarith⟩
  have h := (Pairs.density_terminal_of_est ℙ hL b z e he r hr hν hF h32 hΛ hp (ς := fun L ω => ς ⟨L, ω⟩) (fun L ω => hς _) hx).2
  have a1 : (lastTau α J).re = 0 := by simp [lastTau]
  have a2 : (lastTau α J).im = -Har.hgtT α J := by
    simp only [lastTau, tU, Har.hgtT, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  cases b' with
  | false => exact avail_of_dens a1 a2 fun ε hε => tendsto_sub (h ε hε) (Eventually.of_forall fun L ω h3 h4 => h3 h4.1)
  | true =>
    have e1 : ∀ L ω, {x ∈ Icc x₁ x₂ | Pos (psiL (ς ⟨L, ω⟩) (F L ω) α J true) x} = {x ∈ Icc x₁ x₂ | Pos (fun w =>
        Har.PsiV (ς ⟨L, ω⟩) (Har.mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v)) (F L ω)
          (row α J).u (row α J).v (w + lastTau α J)) x} := fun L ω => by
      ext x
      refine and_congr_right fun hx' => ?_
      unfold Pos
      rw [psiL_hol e hp (u_pos α J hJ.one_le) (hJ.toAdm.inv J le_rfl).v_pos L (r L ω) (hr L ω) (hF L ω) (hς0 _) (hQ ⟨L, ω⟩)
        (show ((x:ℝ):ℂ).re ≠ 0 from hx x hx')]
    simp only [e1]
    exact avail_of_dens a1 a2 fun ε hε => tendsto_sub (h ε hε) (Eventually.of_forall fun L ω h3 h4 => h3 h4.2)

end Plane

/-! ### Intervals on the circle -/

section Circle
variable {x₁ x₂ : ℝ} (h0 : 0 < x₁) (h1 : x₂ < 2*π)
include h0 h1

theorem circ_integral (g : Circ → ℝ) : ∫ c in (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂, g c = ∫ x in Icc x₁ x₂, g (x : Circ) := by
  have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
  have h2 : MeasurableSet ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) := (isCompact_Icc.image hc).isClosed.measurableSet
  have h3 : Ioc 0 (0 + 2*π) ∩ (fun x : ℝ => (x : Circ)) ⁻¹' ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) = Icc x₁ x₂ := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, e⟩
      have h4 : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2*π) (a := 0)
        ⟨h0.trans_le hy.1, by linarith [hy.2]⟩ hx).1 e
      exact h4 ▸ hy
    · exact fun hx => ⟨⟨h0.trans_le hx.1, by linarith [hx.2]⟩, x, hx, rfl⟩
  rw [← integral_indicator h2, ← AddCircle.integral_preimage (2*π) 0]
  conv_rhs => rw [← h3, ← setIntegral_indicator (hc.measurable h2)]
  rfl

theorem circ_injOn : InjOn (fun x : ℝ => (x : Circ)) (Icc x₁ x₂) := fun x hx y hy h => circ_inj h (by
  rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

omit h0 h1 in
theorem circ_frontier_Icc : volume (frontier ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂)) = 0 := by
  have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
  have ho : IsOpen ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h2 : frontier ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) ⊆ (fun x : ℝ => (x : Circ)) '' {x₁, x₂} := by
    rw [(isCompact_Icc.image hc).isClosed.frontier_eq]
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    refine ⟨x, ?_, rfl⟩
    by_contra h3
    exact hn (interior_maximal (image_mono Ioo_subset_Icc_self) ho
      ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => h3 (.inl h.symm), lt_of_le_of_ne hx.2 fun h => h3 (.inr h)⟩, rfl⟩)
  exact measure_mono_null h2 (((toFinite {x₁, x₂}).image _).measure_zero _)

/-- The density of the available positions on ℝ/2πℤ (13b_precision.tex:10-13): from the coordinate x in [x₁,x₂] ⊂ (0,2π) of
`avail_easyAxis` to the points of the circle. -/
theorem avail_circle {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℕ} {Ψ : ∀ L, Ω L → ℂ → ℂ}
    {T : Circ → ℝ} (h : NumLim P N (fun L ω => {x ∈ Icc x₁ x₂ | Pos (Ψ L ω) x}) (∫ x in Icc x₁ x₂, T (x : Circ))) :
    NumLim P N (fun L ω => {c ∈ (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ | PosC (Ψ L ω) c})
      (∫ c in (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂, T c) := by
  rw [circ_integral h0 h1]
  refine h.congr (Eventually.of_forall fun a h2 => ?_)
  have e : {c ∈ (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ | PosC (Ψ a.1 a.2) c} =
      (fun x : ℝ => (x : Circ)) '' {x ∈ Icc x₁ x₂ | Pos (Ψ a.1 a.2) x} := by
    ext c
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, e, h3⟩
      have h4 : y = x := circ_inj e (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
      exact ⟨x, ⟨hx, h4 ▸ h3⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h3⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, x, ⟨h0.trans_le hx.1, hx.2.trans_lt h1⟩, rfl, h3⟩
  rw [e]
  exact ⟨h2.image _, ((circ_injOn h0 h1).mono (sep_subset _ _)).ncard_image⟩

end Circle

/-! ### The occupied positions -/

section Occupied
variable {X Z ι : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {S : ∀ L ω, Strings len X (n L ω)} {r : ℕ} {i : ι} {K : Set X}
  {Pos : ∀ L, Ω L → ι → X → Prop} {h' : ℕ → ℝ}

/-- **The density of the strings of Theorem A(ii)** (13b_precision.tex:10-13 and 312-319): the number of the strings of type i
with centre in K, divided by rL, converges in probability to the integral of ρ_i over K, for every measurable set K of physical
centres with a null boundary. -/
theorem occupied (h : CoveredBy P r lam len hgt ρ G w S) (hr : 0 < r) (hD : Dn lam len ρ) (hi : 1 ≤ len i)
    (hK : MeasurableSet K) (hKG : K ⊆ G) (hK0 : lam (frontier K) = 0) :
    NumLim P (fun L => r * L) (fun L ω => {s | (S L ω).t s = i ∧ (S L ω).c s ∈ K}) (∫ x in K, ρ i x ∂lam) := fun ε hε => by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine tendsto_sub (h.numOn hD hi hK hKG hK0 (ε := r * ε) (by positivity)) (Eventually.of_forall fun L ω h1 => ?_)
  by_contra h2
  refine h1 ⟨toFinite _, ?_⟩
  have h3 : |((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam| < r * ε := not_le.1 h2
  have e : {s | (S L ω).t s = i ∧ (S L ω).c s ∈ K}.ncard = (S L ω).numOn i K := by
    classical
    rw [Strings.numOn, ← ncard_coe_finset]
    congr 1; ext s; simp
  have e1 : ((S L ω).numOn i K : ℝ) / L - r * ∫ x in K, ρ i x ∂lam =
      r * (((S L ω).numOn i K : ℝ) / ((r * L : ℕ) : ℝ) - ∫ x in K, ρ i x ∂lam) := by
    rw [mul_sub, Nat.cast_mul, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hr'.ne']
  rw [e1, abs_mul, abs_of_pos hr'] at h3
  rw [e]
  exact (lt_of_mul_lt_mul_left h3 hr'.le).le

/-- **Theorem 6.1, the density of the occupied positions** (13b_precision.tex:10-13): the number of the points of K which are the
centre of a string of type i, divided by rL, converges in probability to the integral of ρ_i over K.  With probability tending
to one these points are available positions (`Strong.pos`). -/
theorem Strong.centres (h : Strong P r lam len hgt ρ G w Pos h' S) (hr : 0 < r) (hD : Dn lam len ρ) (hi : 1 ≤ len i)
    (hK : MeasurableSet K) (hKG : K ⊆ G) (hK0 : lam (frontier K) = 0) :
    NumLim P (fun L => r * L) (fun L ω => {x ∈ K | ∃ s, (S L ω).t s = i ∧ (S L ω).c s = x}) (∫ x in K, ρ i x ∂lam) := by
  refine (occupied h.cover hr hD hi hK hKG hK0).congr ?_
  have h1 : ∀ᶠ a : Σ L, Ω L in likely P, Sep (S a.1 a.2) := h.sep
  filter_upwards [h1] with a h2 h3
  have e : {x ∈ K | ∃ s, (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s = x} =
      (S a.1 a.2).c '' {s | (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s ∈ K} := by
    ext x
    constructor
    · rintro ⟨hx, s, hs, rfl⟩; exact ⟨s, ⟨hs, hx⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hx⟩, rfl⟩; exact ⟨hx, s, hs, rfl⟩
  have hj : InjOn (S a.1 a.2).c {s | (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s ∈ K} := fun s hs s' hs' e' =>
    h2 s s' (hs.1.trans hs'.1.symm) e'
  rw [e]
  exact ⟨h3.image _, hj.ncard_image⟩

end Occupied

section Intervals
variable {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)} {r : ℕ} {i : ι} {h' : ℕ → ℝ}
  {x₁ x₂ : ℝ}

/-- **Theorem 6.1, the density of the occupied positions for Δ ≤ 1** (13b_precision.tex:10-13), on an interval [x₁,x₂]. -/
theorem Strong.centres_line {ρ : ι → ℝ → ℝ} {G : Set ℝ} {w : ∀ L ω, Fin (n L ω) → Option (ℝ × Z)}
    {S : ∀ L ω, Strings len ℝ (n L ω)} {Pos : ∀ L, Ω L → ι → ℝ → Prop} (h : Strong P r volume len hgt ρ G w Pos h' S)
    (hr : 0 < r) (hD : Dn volume len ρ) (hi : 1 ≤ len i) (hG : Icc x₁ x₂ ⊆ G) :
    NumLim P (fun L => r * L) (fun L ω => {x ∈ Icc x₁ x₂ | ∃ s, (S L ω).t s = i ∧ (S L ω).c s = x})
      (∫ x in Icc x₁ x₂, ρ i x) :=
  h.centres hr hD hi measurableSet_Icc hG ((convex_Icc x₁ x₂).addHaar_frontier volume)

/-- **Theorem 6.1, the density of the occupied positions for Δ > 1** (13b_precision.tex:10-13), on an interval [x₁,x₂] in
(0,2π), in the coordinate x. -/
theorem Strong.centres_circle {ρ : ι → Circ → ℝ} {G : Set Circ} {w : ∀ L ω, Fin (n L ω) → Option (Circ × Z)}
    {S : ∀ L ω, Strings len Circ (n L ω)} {Pos : ∀ L, Ω L → ι → Circ → Prop} (h : Strong P r volume len hgt ρ G w Pos h' S)
    (hr : 0 < r) (hD : Dn volume len ρ) (hi : 1 ≤ len i) (h0 : 0 < x₁) (h1 : x₂ < 2*π)
    (hG : (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ G) :
    NumLim P (fun L => r * L) (fun L ω => {x ∈ Icc x₁ x₂ | ∃ s, (S L ω).t s = i ∧ (S L ω).c s = (x : Circ)})
      (∫ x in Icc x₁ x₂, ρ i (x : Circ)) := by
  rw [← circ_integral h0 h1]
  have hc : Continuous fun x : ℝ => (x : Circ) := AddCircle.continuous_mk' _
  refine (h.centres hr hD hi (isCompact_Icc.image hc).isClosed.measurableSet hG circ_frontier_Icc).congr
    (Eventually.of_forall fun a h2 => ?_)
  have hj := (circ_injOn h0 h1).mono (sep_subset (Icc x₁ x₂) fun x => ∃ s, (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s = (x : Circ))
  have e : {c ∈ (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ | ∃ s, (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s = c} =
      (fun x : ℝ => (x : Circ)) '' {x ∈ Icc x₁ x₂ | ∃ s, (S a.1 a.2).t s = i ∧ (S a.1 a.2).c s = (x : Circ)} := by
    ext c
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h3⟩; exact ⟨x, ⟨hx, h3⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h3⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h3⟩
  rw [e] at h2 ⊢
  exact ⟨Finite.of_finite_image h2 hj, hj.ncard_image.symm⟩

end Intervals

#print axioms avail_of_phase
#print axioms avail_isotropic
#print axioms avail_easyAxis
#print axioms avail_ordinary
#print axioms avail_terminal
#print axioms avail_circle
#print axioms occupied
#print axioms Strong.centres
#print axioms Strong.centres_line
#print axioms Strong.centres_circle

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
