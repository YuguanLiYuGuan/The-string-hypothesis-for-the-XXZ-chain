import Original56.EdgePlane

/-!
A rational angle (13b_precision.tex:117-119), Δ = cos πα with 0 < α ≤ 1/2, J the last row of the table, D_J = u_J + v_J edges in
one period of the vertical line x + i(π+s) + 2πiαℤ.

`margin_period`: for every weak limit μ of the root measures and |s₀| < πc_J (0 is the closest edge) there is γ > 0 with
𝓛_l ≤ 𝓛_0 - γ, 0 < l < D_J, at almost all points near (x₀,s₀).  Proposition 3.2 gives |C_*/h_0| ≤ Ce^{-γrL} for the closed
line without the edge 0; the exponent of C_* is V_1 + V_0 + 𝓛_k with the strongest interior edge k.  The theorem also gives the
symmetry of μ and (5.3) in all rows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original

section Period
open Lim Seg Plane Ang Inv Har
open Axis (Cyl VC)

/-- At the last row the vertices 0 and D_J coincide modulo 2πi, V_{D_J} = V_0. -/
theorem vtx_period {α : ℝ} {J : ℕ} (hJ : Complete α J) (μ : Measure Cyl) (x s : ℝ) :
    vtx α μ x s ((row α J).u + (row α J).v) = vtx α μ x s 0 := by
  obtain ⟨⟨n₁, e1⟩, n₂, e2⟩ := Tie.steps_uv (hJ.toAdm.inv J le_rfl)
  have hd : (row α J).A - (row α J).c = 0 := hJ.d_last
  refine VP_per μ (n₁ + n₂) ?_ x
  push_cast
  linear_combination 2 * π * e1 + 2 * π * e2 - 2 * (row α J).σ * π * hd

/-- For |s| < πc_J the segment (0,D_J) is strict. -/
theorem strict_period {α : ℝ} {J : ℕ} (hJ : Complete α J) {x s : ℝ} (hx : x ≠ 0) (hs : |s| < π * (row α J).c) :
    0 + 1 < (row α J).u + (row α J).v ∧ StrictSeg (hT α x s) 0 ((row α J).u + (row α J).v) := by
  have h2 : 0 + 1 < (row α J).u + (row α J).v := by
    have := u_pos α J hJ.one_le
    have := v_pos α J
    omega
  refine ⟨h2, (strict_hT hJ.isLen hx s h2).2 ⟨J, hJ.one_le, le_rfl, (Nat.zero_add _).symm, s, hs, 0, ?_⟩⟩
  rw [hJ.d_last]
  push_cast
  ring

/-- 13b_precision.tex:117-119 at a point with the data `PointData`: the bound of C_*/h_0 by Proposition 3.2 gives
𝓛_l ≤ 𝓛_0 - γ for 0 < l < D_J. -/
theorem period_point {α x s γ C : ℝ} {μ : Measure Cyl} {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {J : ℕ} (hJ : Complete α J)
    (hP : PointData α μ x s N h Q) (hx : x ≠ 0) (hs : |s| < π * (row α J).c)
    (hC : ∀ᶠ L in atTop, ‖Fu (h L) (Q L) 1 ((row α J).u + (row α J).v) / h L 0‖ ≤ C * Real.exp (-(γ * N L))) {l : ℕ} (l1 : 0 < l)
    (l2 : l < (row α J).u + (row α J).v) : edg α μ x s l ≤ edg α μ x s 0 - γ := by
  obtain ⟨h5, h6⟩ := strict_period hJ hx hs
  have hV := vtx_period hJ μ x s
  generalize (row α J).u + (row α J).v = S at *
  obtain ⟨k, hk, m1, -, -, m4⟩ := insertion_point hP h5 h6
  have hS := hP.seq S
  rw [edg_eq] at m1
  have m5 := period_at (V := vtx α μ x s) (k := k) hS.hN (fun L => hS.hh L 0) (hS.edge 0 le_rfl (Nat.zero_le _)) m1 hV hC
  rw [← edg_eq, ← edg_eq] at m5
  rcases eq_or_ne l k with rfl | h7
  · exact m5
  · exact (m4 l l1 l2 h7).le.trans m5
end Period

/-! ### The chains, Δ < 1 -/
section Chain
open Bridge Bridge.Steps
open Lim Seg Plane Ang Inv Har
open Axis (Cyl VC)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)
open scoped LogQuad

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hm hν hν' hn hz

set_option quotPrecheck false in
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
set_option quotPrecheck false in
local notation "𝐍[" L "]" => (((ends per a g).r * L : ℕ) : ℝ)
set_option quotPrecheck false in
/-- The numbers Q_l at w = x + i(π+s). -/
local notation "𝐐[" L "," i "," x "," s "]" =>
  fun l : ℕ => Qplane (r L i) (wL (x, π + s) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)

/-- **13b_precision.tex:117-119 for the finite chains** at a rational angle: the closest edge, |s| < πc_J, dominates its
period. -/
theorem margin_period {J : ℕ} (hJ : Complete α J) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      (μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) ∧
      ∀ x₀ s₀ : ℝ, x₀ ≠ 0 → |s₀| < π * (row α J).c → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
        ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, 0 < l → l < (row α J).u + (row α J).v →
          edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 0 - γ := fun φ hφ => by
  obtain ⟨ψ₁, hψ₁, n1⟩ := cstar_seq hF hr h0 h1 hm hν (by linarith) hn hz hJ hφ
  have hφ₁ : StrictMono fun k => φ (ψ₁ k) := hφ.comp hψ₁
  obtain ⟨ψ₂, hψ₂, h2⟩ := point_plane hF hr h0 h1 hm hν hν' hn hz hφ₁
  refine ⟨fun k => ψ₁ (ψ₂ k), hψ₁.comp hψ₂, ?_⟩
  filter_upwards [n1 ψ₂ hψ₂, h2] with ω w1 w2 χ μ _ hχ hμ
  obtain ⟨c1, c2, -⟩ := w2 χ μ hχ hμ
  refine ⟨c1, fun x₀ s₀ hx hs => ?_⟩
  obtain ⟨ε, γ, C, e1, e2, e3⟩ := w1 x₀ s₀ hx hs
  have a1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  refine ⟨min ε (π * (row α J).c - |s₀|), γ, lt_min e1 (sub_pos.2 hs), e2, ?_⟩
  filter_upwards [c2, e3, a1] with p hP hC hp hd l l1 l2
  obtain ⟨d1, d2⟩ := lt_min_iff.1 hd
  have hs' : |p.2| < π * (row α J).c := by
    have h3 : dist p.2 s₀ ≤ dist p (x₀, s₀) := le_max_right _ _
    rw [Real.dist_eq] at h3
    have h4 := abs_add_le (p.2 - s₀) s₀
    rw [sub_add_cancel] at h4
    linarith
  exact period_point hJ hP hp hs' (hχ.tendsto_atTop.eventually (hC d1)) l1 l2
end Chain

#print axioms margin_period

end XXZ.AnnalsGibbs.TBA.Original
