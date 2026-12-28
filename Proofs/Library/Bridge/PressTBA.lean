import Bridge.ColumnP
import AnnalsGibbs.ClaudeTBAPressE

/-!
p = P for the physical pressure, from the real analyticity of b ↦ p(b,z) alone.

The Taylor coefficients of P at b = 0 are those of the cumulants of the column (`ClaudeTBAPressE`, from (4.8), (4.12) and (4.27),
(4.30)).  With the actual column of `Bridge.Column`, `Bridge.ColumnP` and the first line of (3.19) (`cumulant_leading`) the only
premise that is left is the real analyticity of b ↦ p(b,z) on ℝ, at the anisotropy considered; in the easy plane it is needed at
the rational angles only.  The second part states the limits L⁻¹ log Z_L → P, for both kinds of ends, all fields and twists.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Distinct.ColumnTrace

/-! ### p = P -/

/-- **p = P at Δ = 1 for all real b and z, from the real analyticity of b ↦ p(b,z) alone.** -/
theorem press_isotropic {z : ℝ} (hp : AnalyticOnNhd ℝ (fun b => Chain.press 1 b z) Set.univ) {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) (b : ℝ) :
    Chain.press 1 b z = pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b) := by
  choose! ρ hρ using fun n (hn : 1 ≤ n) => chainData_isotropic z hn
  refine Chain.press_of_chain_isotropic (T := fun n => colT Physical.linear Complex.I_ne_zero z n) hρ hp (fun n _ => ?_) hl b
  have h := cumulant_leading Physical.linear (W := Q.rational) Complex.I_ne_zero (Δ := 1) (by rw [Complex.ofReal_one]; rfl) z n
  simp only [mul_one] at h
  rw [← h]
  congr 1
  funext β
  exact congrArg Complex.log (LamV_leading Physical.linear (W := Q.rational) Complex.I_ne_zero z n β)

/-- **p = P for Δ > 1 and all real b and z, from the real analyticity of b ↦ p(b,z) alone.** -/
theorem press_easyAxis {Δ z : ℝ} (hΔ : 1 < Δ) (hp : AnalyticOnNhd ℝ (fun b => Chain.press Δ b z) Set.univ) {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) (b : ℝ) :
    Chain.press Δ b z = pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l b) := by
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  choose! ρ hρ using fun n (hn : 1 ≤ n) => chainData_easyAxis ht z hn
  refine Chain.press_of_chain_easyAxis hΔ (T := fun n => colT (Physical.sin _) (trig_ne ht) z n) (fun n hn => (hρ n hn).1)
    (fun n hn lam _ D _ y => (hρ n hn).2 lam D y) hp (fun n _ => ?_) hl b
  have h := cumulant_leading (Physical.sin (Real.arcosh Δ)) (trig_ne ht) (Δ := Δ) (by
    change Complex.cos (Complex.I * Real.arcosh Δ) = Δ
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh hΔ.le]) z n
  rw [← h]
  congr 1
  funext β
  refine Eq.trans ?_ (congrArg Complex.log (LamV_leading (Physical.sin (Real.arcosh Δ)) (trig_ne ht) z n β))
  have e1 : (Real.arcosh Δ : ℂ) * Complex.I = (Q.trigonometric (Real.arcosh Δ)).η := mul_comm _ _
  have e2 : (fun i => 2 * Complex.I * (Real.sinh (Real.arcosh Δ) : ℂ) * β i) =
      fun i => 2 * (Q.trigonometric (Real.arcosh Δ)).s (Q.trigonometric (Real.arcosh Δ)).η * β i := by
    funext i; rw [sη_circle]; ring
  rw [e1, e2]
  rfl

/-- **p = P at a rational angle α = p/s in (0,1/2] for all real b and z, from the real analyticity of b ↦ p(b,z) alone.** -/
theorem press_rational {z α : ℝ} {N : ℕ} (hC : Plane.Complete α N)
    (hq : AnalyticOnNhd ℝ (fun b => Chain.press (Real.cos (π * α)) b z) Set.univ) (b : ℝ) :
    Chain.press (Real.cos (π * α)) b z = Plane.Pr α b z := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, Plane.Src.dimD α N * α = p := by
    obtain ⟨-, p', h1, -, -⟩ := hC.rational
    have h3 : 2 ≤ Plane.Src.dimD α N := Plane.Src.dimD_mono (α := α) le_rfl hC.one_le
    have hs : (0:ℝ) < Plane.Src.dimD α N := by exact_mod_cast (by omega : 0 < Plane.Src.dimD α N)
    have h5 : Plane.Src.dimD α N * α = p' := by
      have h6 : α = p' / (Plane.Src.dimD α N : ℕ) := h1
      nth_rw 2 [h6]; field_simp
    have h6 : 0 ≤ p' := by
      have : (0:ℝ) ≤ p' := by rw [← h5]; exact mul_nonneg hs.le hC.pos.le
      exact_mod_cast this
    refine ⟨p'.toNat, h5.trans ?_⟩
    have h7 : ((p'.toNat : ℕ) : ℤ) = p' := Int.toNat_of_nonneg h6
    exact_mod_cast (congrArg (fun n : ℤ => (n : ℝ)) h7).symm
  obtain ⟨a, rfl, hs, ht⟩ := angle_of hC hp
  choose U hU using fun n => fusionP a hs.symm ht z n
  refine Chain.press_of_cumulant_rational hC hp (U := U) (fun n _ => hU n) hq (fun n _ => ?_) b
  have h := cumulant_leading (Physical.sinh a.t) a.nonzero (Δ := Real.cos (π * α)) (by
    change Complex.cosh (Complex.I * a.t) = _
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, ht]) z n
  rw [← h]
  congr 1
  funext β
  exact congrArg Complex.log (LamP_leading (Physical.sinh a.t) a.nonzero z n ht β)

/-- **p = P at every angle 0 < α ≤ 1/2, rational or not, for all real b and z, from the real analyticity of b ↦ p(b,z) at the
rational angles alone.** -/
theorem press_easyPlane {z : ℝ} (hq : ∀ p s : ℕ, p.Coprime s → 0 < p → 2 * p ≤ s →
      AnalyticOnNhd ℝ (fun b => Chain.press (Real.cos (π * (p / s))) b z) Set.univ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b : ℝ) : Chain.press (Real.cos (π * α)) b z = Plane.Pr α b z := by
  refine Chain.press_of_cumulant_easyPlane hq (fun p s N hc hp0 hp2 hC n hn => ?_) h0 h1 b
  have hs : 0 < s := by omega
  have hd : Plane.Src.dimD ((p:ℝ)/s) N = s := Plane.dim_last hs hc hC.isLen
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hp : Plane.Src.dimD ((p:ℝ)/s) N * ((p:ℝ)/s) = p := by rw [hd]; field_simp
  obtain ⟨a, rfl, hs1, ht⟩ := angle_of hC hp
  obtain ⟨U, hU⟩ := fusionP a hs1.symm ht z n
  refine ⟨U, _, _, hU, ?_⟩
  have h := cumulant_leading (Physical.sinh a.t) a.nonzero (Δ := Real.cos (π * (a.p / s))) (by
    change Complex.cosh (Complex.I * a.t) = _
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos, ht]) z n
  rw [← h]
  congr 1
  funext β
  exact congrArg Complex.log (LamP_leading (Physical.sinh a.t) a.nonzero z n ht β)

/-! ### L⁻¹ log Z_L → P -/

section Limits
variable {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool)
include hJ

/-- **L⁻¹ log Z_L → P at Δ = 1**, for free ends with fields and for the ring with a twist. -/
theorem lim_isotropic_of_analytic (hp : ∀ z, AnalyticOnNhd ℝ (fun b => Chain.press 1 b z) Set.univ) {l : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))) :=
  (Chain.press_iff hJ h hL hR φ per 1 _).2 (fun b z => press_isotropic (hp z) (hl z) b) b z

/-- **L⁻¹ log Z_L → P for Δ > 1**, for free ends with fields and for the ring with a twist. -/
theorem lim_easyAxis_of_analytic {Δ : ℝ} (hΔ : 1 < Δ) (hp : ∀ z, AnalyticOnNhd ℝ (fun b => Chain.press Δ b z) Set.univ)
    {l : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))) :=
  (Chain.press_iff hJ h hL hR φ per Δ _).2 (fun b z => press_easyAxis hΔ (hp z) (hl z) b) b z

/-- **L⁻¹ log Z_L → P for Δ = cos πα, 0 < α ≤ 1/2, rational or not**, for free ends with fields and for the ring with a twist. -/
theorem lim_easyPlane_of_analytic (hq : ∀ (z : ℝ) (p s : ℕ), p.Coprime s → 0 < p → 2 * p ≤ s →
      AnalyticOnNhd ℝ (fun b => Chain.press (Real.cos (π * (p / s))) b z) Set.univ)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) :=
  (Chain.press_iff hJ h hL hR φ per _ _).2 (fun b z => press_easyPlane (hq z) h0 h1 b) b z

end Limits

#print axioms press_isotropic
#print axioms press_easyAxis
#print axioms press_rational
#print axioms press_easyPlane
#print axioms lim_isotropic_of_analytic
#print axioms lim_easyAxis_of_analytic
#print axioms lim_easyPlane_of_analytic
end XXZ.AnnalsGibbs.TBA.Bridge
end
