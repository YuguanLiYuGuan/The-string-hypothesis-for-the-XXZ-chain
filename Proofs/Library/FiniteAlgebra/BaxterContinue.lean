import XXZ.PhaseThreeBaxterGeneric
import XXZ.PhaseThreeAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Clearing the denominators makes the minors entire, including at
zeros of sinh η. Continue along polynomial spectral curves to remove
both positivity requirements at once. -/
noncomputable section
open Complex Filter Matrix Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Fusion
open Step33 Step37 FcWronskian
variable {n : ℕ} {η : ℂ}

def rawRow (n : ℕ) (η u : ℂ) (j : Fin (n+1)) : FcMat n :=
  rowOp η u (sinh (2*u+η) •
    (transfer (sinh (u+η)) (sinh u) (sinh η) : FcMat n))
    (numeratorA (n := n) 0 η u) (numeratorD (n := n) 0 η u) j.val

theorem raw_eq (n : ℕ) (hη : sinh η ≠ 0) (u : ℂ) :
    rawRow n η u = siteRow 0 η u := by
  funext j
  rw [rawRow,siteRow,normDen,← transfer_eq_inhomogeneous,
    mul_smul,← transfer_scale,mul_div_cancel₀ _ hη,mul_div_cancel₀ _ hη,mul_one]

theorem rawRow_analytic (n : ℕ) (j : Fin (n+1)) {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun t => rawRow n t (u t) j) z := by
  have hr := raw_analytic n hu
  have h0 (y : ℂ) : sitePower (0 : FcSite n) y = sinh y ^ (2*(2*n)) := by
    simp [sitePower,s,←pow_mul]
  simp only [rawRow,rowOp,numeratorA,numeratorD,h0,s,div_eq_mul_inv]
  fun_prop

theorem alt_analytic {m : ℕ} {W : ℂ → Fin m → Fin m → FcMat n} {z : ℂ}
    (hW : ∀ i j, AnalyticAt ℂ (fun t => W t i j) z) :
    AnalyticAt ℂ (fun t => alt (W t)) z := by
  have hprod (σ : Equiv.Perm (Fin m)) (l : List (Fin m)) :
      AnalyticAt ℂ (fun t => (l.map (fun j => W t (σ j) j)).prod) z := by
    induction l with
    | nil => exact analyticAt_const
    | cons i l ih => exact (hW (σ i) i).mul ih
  apply Finset.univ.analyticAt_fun_sum
  intro σ _
  have h := hprod σ (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs,one_smul] using h
  · simpa only [hs,Units.neg_smul,one_smul,Pi.neg_def] using h.neg

theorem special_minor (n : ℕ) (hη : η.re = 0) (hn : sinh η ≠ 0)
    (w : Fin (n+1) → ℂ) : alt (fun i => siteRow 0 η (w i)) = 0 := by
  choose u hu huη hr using fun i => exists_spectral_curve η (w i) hη hn
  let H (t : ℂ) := alt (fun i => rawRow n t (u i t))
  have ha : AnalyticOnNhd ℂ H Set.univ := fun z _ =>
    alt_analytic (W := fun t i => rawRow n t (u i t))
      (fun i j => rawRow_analytic n j (hu i _ (Set.mem_univ z)))
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
      fun he => hx (ofReal_eq_one.mp he))
  have hE : ∀ᶠ x : ℝ in 𝓝 1, H x = 0 := by
    filter_upwards [eventually_all.mpr hr,lt_mem_nhds zero_lt_one] with x hx hx'
    choose r hr using hx
    have hs : sinh (x:ℂ) ≠ 0 := by
      rw [← ofReal_sinh,ofReal_ne_zero]
      exact (Real.sinh_pos_iff.mpr hx').ne'
    simp only [H,hr,raw_eq n hs]
    exact homogeneous_minor n hx' r
  have he : H = fun _ => 0 := ha.eq_of_frequently_eq analyticOnNhd_const
    (ht.frequently (hE.filter_mono nhdsWithin_le_nhds).frequently)
  simpa only [H,huη,raw_eq n hn] using congrFun he η

end XXZ.Step60.Fusion

