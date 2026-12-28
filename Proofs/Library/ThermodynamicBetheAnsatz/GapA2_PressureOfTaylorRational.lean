import AnnalsGibbs.ClaudeTBAGapA
import AnnalsGibbs.ClaudeTBAOdd
import AnnalsGibbs.ClaudeTBAPress

/-!
From the Taylor coefficients at b = 0 to all real b at the rational angles Δ = cos πα, α = p/s ≤ 1/2, and the passage to the free
energy per site of the finite chain (01_introduction.tex:155-162).  At a rational angle the table is finite and the function P of
(4.27) is real analytic in (b,z).  If the limit of L⁻¹ log Z_L is real analytic in b with the Taylor coefficients of P at b = 0,
then it is P for all real b, and the limit in the angle gives all 0 < α ≤ 1/2.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ContDiff

namespace XXZ.AnnalsGibbs.TBA
namespace Plane
variable {α : ℝ} {J : ℕ}

theorem refH_contDiff (α : ℝ) (j : ℕ) : ContDiff ℝ ω fun z => (row α j).refH z := by
  have hv := v_pos α j
  unfold Step.refH
  exact contDiff_const.mul (((chi_contDiff _).div (chi_contDiff _) fun z => (chi_pos z hv).ne').log
    fun z => (div_pos (chi_pos z (by omega)) (chi_pos z hv)).ne')

/-- The deviation h_1 - h_1⁰ in L¹ ∩ C_b. -/
theorem Y_first (hC : Complete α J) (b z x : ℝ) :
    hE α b z 1 x = (row α 1).refH z + (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩).fn x := by
  have hJ := hC.one_le
  obtain ⟨e1, -⟩ := sol_eq hC b z le_rfl hJ
  rw [Sys.rowL_of _ le_rfl hJ] at e1
  have h1 := (tableSys hC.toAdm).F_row ((tableSys hC.toAdm).sol_spec (z, ampl α b • Sys.e₁ J (srcE hC.pos))) ⟨0, hJ⟩ x
  have h2 : (hC.toAdm.Y (b, z) ⟨0, hJ⟩).fn x = phi (wt₁ α 1 z) (wt₂ α 1 z) ((dev α b z 1).fn x) := by
    rw [e1]
    have h4 : ∀ i, i = 1 → phi (wt₁ α i z) (wt₂ α i z) = phi (wt₁ α 1 z) (wt₂ α 1 z) := fun i hi => by rw [hi]
    exact h1.trans (congrFun (h4 _ (by simp [hJ])) _)
  rw [h2]; rfl

/-- **The function P of (4.27) at a rational angle is real analytic in (b,z).** -/
theorem Pr_analytic₂ (hC : Complete α J) : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => Pr α p.1 p.2) univ := by
  have hs := den_sP hC.pos
  obtain ⟨M, hM⟩ := hs.bdd
  obtain ⟨L, hL⟩ := exists_functional (g := fun x : ℝ => ((sP α x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hs.cont).aestronglyMeasurable (C := M) fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hs.nonneg x)]; exact hM x
  have e : (fun p : ℝ × ℝ => Pr α p.1 p.2) = fun p =>
      (row α 1).refH p.2 / 2 + (L (hC.toAdm.Y p ⟨0, hC.one_le⟩)).re - p.1 * eStar α := by
    funext p
    obtain ⟨b, z⟩ := p
    have i1 : Integrable fun x => sP α x * (row α 1).refH z := hs.int.mul_const _
    have i2 : Integrable fun x => (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩).fn x * sP α x :=
      (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩).integrable.mul_bdd (c := M) hs.cont.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hs.nonneg x)]; exact hM x)
    have h1 : L (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩) =
        ((∫ x, (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩).fn x * sP α x : ℝ) : ℂ) := by
      rw [hL, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun x => by push_cast; rfl)
    change Pr α b z = _
    rw [Pr_eq, conv_zero, h1, Complex.ofReal_re]
    congr 1
    have h2 : ∀ x, sP α x * hE α b z 1 x = sP α x * (row α 1).refH z + (hC.toAdm.Y (b, z) ⟨0, hC.one_le⟩).fn x * sP α x :=
      fun x => by rw [Y_first hC]; ring
    simp only [h2]
    rw [integral_add i1 i2, integral_mul_const, integral_sP hC.pos]
    ring
  rw [e]
  have h3 : ContDiff ℝ ω fun p : ℝ × ℝ => hC.toAdm.Y p ⟨0, hC.one_le⟩ :=
    (Sys.proj_contDiff _).comp (((tableSys hC.toAdm).dh_contDiff _).comp (ampl_contDiff α))
  exact ((((refH_contDiff α 1).comp contDiff_snd).div_const 2).add
    (Complex.reCLM.contDiff.comp (L.contDiff.comp h3)) |>.sub (contDiff_fst.mul contDiff_const)).analyticOnNhd

theorem Pr_analytic (hC : Complete α J) (z : ℝ) : AnalyticOnNhd ℝ (fun b => Pr α b z) univ := fun b _ =>
  (Pr_analytic₂ hC (b, z) (mem_univ _)).comp (f := fun b : ℝ => (b, z)) (analyticAt_id.prod analyticAt_const)

/-- A rational angle has a complete table. -/
theorem exists_complete' (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) : ∃ J, Complete α J := by
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := by simpa [Irrational] using hq
  have hq0 : 0 < q := by exact_mod_cast h0
  refine exists_complete q.num.toNat q.den q.den_pos ?_ h0 h1
  have h2 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0.le)
  have h3 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) h2
  rw [h3]
  exact (Rat.cast_def q)

/-- **Equality for all real b from the Taylor coefficients at b = 0 at a rational angle** 0 < α ≤ 1/2.  The function P of (4.27)
is real analytic in b, and every real analytic function p on ℝ with the derivatives of P at b = 0 equals P at every real b. -/
theorem pressure_of_taylor_rational (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) (z : ℝ) :
    AnalyticOnNhd ℝ (fun b => Pr α b z) univ ∧ ∀ p : ℝ → ℝ, AnalyticOnNhd ℝ p univ →
      (∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => Pr α b z) 0) → ∀ b, p b = Pr α b z := by
  obtain ⟨J, hC⟩ := exists_complete' h0 h1 hq
  have h2 := Pr_analytic hC z
  exact ⟨h2, fun p hp h => congrFun (TBA.eq_of_taylor hp h2 h)⟩

end Plane

namespace Chain
variable {J : ℝ} (h hL hR φ : ℝ) (per : Bool)

/-- **P = p for all real b from the Taylor coefficients at b = 0, Δ = 1.**  Let the free energy per site L⁻¹ log Z_L converge to
p(b) at the field z, let p be real analytic in b, and let its derivatives at b = 0 be those of the function P of (4.8).  Then
L⁻¹ log Z_L converges to P(b) for every real b. -/
theorem freeE_of_taylor_isotropic {z : ℝ} {l : ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l b)) {p : ℝ → ℝ}
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (ht : ∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b)) 0) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l b))) := by
  rw [← (pressure_of_taylor_isotropic hl).2 p hp ht b]; exact hlim b

/-- **P = p for all real b from the Taylor coefficients at b = 0, Δ > 1.** -/
theorem freeE_of_taylor_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {z : ℝ} {l : ℝ → ℕ → Circ → ℝ}
    (hl : ∀ b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l b)) {p : ℝ → ℝ}
    (hlim : ∀ b, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (p b))) (hp : AnalyticOnNhd ℝ p univ)
    (ht : ∀ n, iteratedDeriv n p 0 = iteratedDeriv n (fun b => pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b)) 0) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l b))) := by
  rw [← (pressure_of_taylor_easyAxis hΔ hl).2 p hp ht b]; exact hlim b

/-- **P = p for 0 < α ≤ 1/2 from the Taylor coefficients at b = 0 at the rational angles.**  At every rational angle let
L⁻¹ log Z_L converge to p(α,b), real analytic in b with the derivatives at b = 0 of the function P of (4.27).  Then L⁻¹ log Z_L
converges to P at every angle 0 < α ≤ 1/2, rational or not, and every real b. -/
theorem freeE_of_taylor_easyPlane (hJ : J ≠ 0) {z : ℝ} {p : ℝ → ℝ → ℝ}
    (hlim : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (p α b)))
    (hp : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → AnalyticOnNhd ℝ (p α) univ)
    (ht : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ n,
      iteratedDeriv n (p α) 0 = iteratedDeriv n (fun b => Plane.Pr α b z) 0)
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b : ℝ) :
    Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) :=
  pressure_all hJ h hL hR φ per (fun α a0 a1 hq => by
    rw [← (Plane.pressure_of_taylor_rational a0 a1 hq z).2 (p α) (hp α a0 a1 hq) (ht α a0 a1 hq) b]
    exact hlim α a0 a1 hq b) h0 h1

end Chain

#print axioms Plane.Pr_analytic₂
#print axioms Plane.pressure_of_taylor_rational
#print axioms Chain.freeE_of_taylor_isotropic
#print axioms Chain.freeE_of_taylor_easyAxis
#print axioms Chain.freeE_of_taylor_easyPlane
end XXZ.AnnalsGibbs.TBA
end
