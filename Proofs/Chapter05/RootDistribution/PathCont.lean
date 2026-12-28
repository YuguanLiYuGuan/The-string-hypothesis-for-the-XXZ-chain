import Original56.PathOrigin
import Bridge.AngleCont
import Bridge.StepsSplit

/-!
I_D is continuous in (b,z), and (3.15) at b = z = 0 (09_segments.tex:118-121, 136-137).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


section Origin
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
include h0 h1 hj hj2

theorem ID_continuous {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) : Continuous fun θ : ℝ × ℝ =>
    Inv.ID (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
      (dMean (dimR α j - 2) (π*α) (parityD α j) θ.1 θ.2) (x + y * Complex.I) := by
  have h2 : ContinuousOn (Function.uncurry fun (θ : ℝ × ℝ) (h : ℝ) =>
      (dMean (dimR α j - 2) (π*α) (parityD α j) θ.1 θ.2 (x + h * Complex.I)).im) (univ ×ˢ uIcc 0 y) := by
    rintro ⟨θ, h⟩ ⟨-, hh⟩
    have h3 : |h| < π * (row α j).c := by
      have h4 := abs_sub_left_of_mem_uIcc hh
      rw [sub_zero, sub_zero] at h4
      exact h4.trans_lt hy
    have h4 := dMean_joint (M := dimR α j - 2) (ph := parityD α j) (t := π*α) (b := θ.1) (z := θ.2)
      (ζ := (x:ℂ) + h * Complex.I) (by simpa using hx)
      (by rw [show ((x:ℂ) + h * Complex.I).im = h by simp]; exact row_admissible h0 h1 hj hj2 h3)
      (Clu.bergamaschiChen _ (linkTemperature_pos _ _ _))
    have h5 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => ((π*α, p.1.1, p.1.2, (x:ℂ) + p.2 * Complex.I) : ℝ × ℝ × ℝ × ℂ)) (θ, h) := by
      fun_prop
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (x := (θ, h)) h4 h5)).continuousWithinAt
  have h6 := StringsIX.Segment.Plane.Family.continuous_integral h2
  unfold Inv.ID Inv.vertI
  have h7 : ((x:ℂ) + y * Complex.I).im = y := by simp
  have h8 : ((x:ℂ) + y * Complex.I).re = x := by simp
  simp only [h7, h8]
  exact continuous_const.add h6

theorem ID_eq_JD (b z : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) :
    Inv.ID (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
      (dMean (dimR α j - 2) (π*α) (parityD α j) b z) (x + y * Complex.I) = JD α (hE (len α) α b z) j x y := by
  have hb : 0 < π * (row α j).c := (abs_nonneg y).trans_lt hy
  obtain ⟨k, hk⟩ := Ang.phD_int α j
  have G := Inv.geo_plane (π*α) k (r := fun i : Fin 0 => i.elim0) ⟨1, fun i => i.elim0⟩
  rw [← hk] at G
  obtain ⟨-, -, -, -, g5⟩ := Inv.edges_row (D := dimR α j) Complex.differentiable_sinh G
    (fun ζ hζ => Inv.sinh_row (isLen_len h0 h1) hj hj2 hζ)
  have hz : Inv.ID (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j)
      (dimR α j)) (dMean (dimR α j - 2) (π*α) (parityD α j) b z) (x + ((0:ℝ):ℂ) * Complex.I) = 0 := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    unfold Inv.ID Inv.vertI
    rw [Complex.ofReal_im, intervalIntegral.integral_same, g5 (x:ℂ), Complex.conj_ofReal, sub_self, zero_div, add_zero]
  obtain ⟨-, p2, -⟩ := Steps.planeX_chain h0 h1 b z hj hj2
  obtain ⟨q1, -, q3, -⟩ := Ang.second_identity_easyPlane h0 h1 b z hj hj2
  have k1 : ∀ v ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c), HasDerivAt (fun y : ℝ =>
      Inv.ID (Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
        (dMean (dimR α j - 2) (π*α) (parityD α j) b z) (x + y * Complex.I) - JD α (hE (len α) α b z) j x y) 0 v := fun v hv =>
    ((p2 x v hx (abs_lt.2 hv)).sub (q3 x v (abs_lt.2 hv))).congr_deriv (sub_self _)
  have k2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (k1 v hv).differentiableAt.differentiableWithinAt) (fun v hv => (k1 v hv).deriv)
    (abs_lt.1 hy : y ∈ Ioo (-(π * (row α j).c)) (π * (row α j).c)) (⟨by linarith, hb⟩ : (0:ℝ) ∈ Ioo _ _)
  beta_reduce at k2
  rw [hz, q1.zero, sub_self] at k2
  exact sub_eq_zero.1 k2

theorem JD_origin {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) : JD α (hE (len α) α 0 0) j x y =
    Seg.cD (dimR α j) * (Ang.edgeH α (dimR α j) (Ang.wP α j (x, y)) - Ang.edgeH α 0 (Ang.wP α j (x, y))) := by
  rw [← ID_eq_JD h0 h1 hj hj2 0 0 hx hy, ID_origin h0 h1 hj hj2 hx hy, (edge_logs α j x y).1, (edge_logs α j x y).2]

theorem JD_continuous {x y : ℝ} (hx : x ≠ 0) (hy : |y| < π * (row α j).c) :
    Continuous fun θ : ℝ × ℝ => JD α (hE (len α) α θ.1 θ.2) j x y :=
  (ID_continuous h0 h1 hj hj2 hx hy).congr fun θ => ID_eq_JD h0 h1 hj hj2 θ.1 θ.2 hx hy

end Origin

theorem slope_zero (b Δ : ℝ) : HasDerivAt (pressure b Δ) (1/2 - 1/2) 0 := by
  have h1 := General.Route.half b Δ
  unfold Gibbs.Bond.thermalDensity at h1
  have h2 := (Gibbs.Bond.pressure_diff b Δ 0).hasDerivAt
  rw [show deriv (pressure b Δ) 0 = 1/2 - 1/2 by linarith] at h2
  exact h2

section Given
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b ν : ℝ} [∀ L, Nonempty (XXZ.Sector L (m L))]
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L)

include hF h0 h1 hm in
/-- 09_segments.tex:117-121: (3.15) at b = 0, m_L/L → 1/2. -/
theorem start_limits (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (1/2))) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) {δ : ℝ} (hδ : 0 < δ) :
    Likely (gibbs per (π*α) a g V 0) fun L i => ∀ ζ ∈ K,
      let D := dimR α j; let w := shiftD (π*α) (Ang.phD α j) D ζ; let N := nA per a g L
      let F := fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)
      let H₀ := Real.log ‖Inv.edge0 Complex.sinh (π*α) (Ang.phD α j) D ζ‖
      let H₁ := Real.log ‖Inv.edgeD Complex.sinh (π*α) (Ang.phD α j) D ζ‖
      (F 0 D w ≠ 0 ∧ |lg N (F 0 D w) - ((1 - Seg.cD D) * H₀ + Seg.cD D * H₁)| < δ) ∧
      (F 1 (D+1) w ≠ 0 ∧ |lg N (F 1 (D+1) w) - ((1 - Seg.cD D) * H₁ + Seg.cD D * H₀)| < δ) := by
  have hI := (Ang.second_identity_easyPlane h0 h1 0 0 hj hj2).1
  have h2 : Likely (gibbs per (π*α) a g V 0) _ := Steps.pot_plane hF h0 h1 hm (by norm_num : (0:ℝ) < 1/2) (by norm_num) hn
    (slope_zero 0 (Real.cos (π*α))) hj hj2 hI hK hKU hδ
  refine h2.mono (Eventually.of_forall fun L i h ζ hζ => ?_)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h ζ hζ
  have e := (ID_eq_JD h0 h1 hj hj2 0 0 (hKU hζ).2 (hKU hζ).1).symm.trans (ID_origin h0 h1 hj hj2 (hKU hζ).2 (hKU hζ).1)
  rw [Complex.re_add_im] at e
  rw [e] at a2 a4
  have b1 : ∀ c u v : ℝ, (1 - c) * u + c * v = u + c * (v - u) := fun c u v => by ring
  have b2 : ∀ c u v : ℝ, (1 - c) * v + c * u = v - c * (v - u) := fun c u v => by ring
  refine ⟨⟨a1, ?_⟩, a3, ?_⟩
  · rw [b1]; exact a2
  · rw [b2]; exact a4

end Given

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
