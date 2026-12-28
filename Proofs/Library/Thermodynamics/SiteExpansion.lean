import XXZ.PhaseFourSiteHomogeneous

/-! Compare the first derivatives of the polynomial transfer entries
in X and of the physical transfer in η. Clear the spectral denominator
before differentiating, including at sinh (u+η) = 0. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 Step60.Fusion Step60.Free Orbit Chart Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem coeff_eval (n : ℕ) (x r : ℂ) :
    (transferPoly n).map (tr_ev x r) =
      ∑ j ∈ range (2*(2*n)+1), r^j • RealPoint.value (transferCoeff n j) x := by
  apply Matrix.ext
  intro s t
  rw [Matrix.map_apply,tr_ev_apply,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (transfer_degree s t)),Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

def factor (n j : ℕ) (z u : ℂ) :=
  (sinh z ^ (2*(2*n)))⁻¹ * sinh u ^ j * sinh (u+z) ^ (2*(2*n)-j)

theorem expansion_regular (n : ℕ) {z u : ℂ} (hs : sinh z ≠ 0) (hp : sinh (u+z) ≠ 0) :
    Step60.Fusion.T n z u = ∑ j ∈ range (2*(2*n)+1),
      factor n j z u • RealPoint.value (transferCoeff n j) (2*cosh z) := by
  apply smul_right_injective _ (pow_ne_zero (2*(2*n)) (div_ne_zero hs hp))
  dsimp only
  rw [Step60.Fusion.T,Physical.Path.homogeneous _ _ _ hs hp,
    Physical.Path.actual_eval,coeff_eval,Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [smul_smul]
  congr 1
  rw [factor,div_pow,div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
  rw [Nat.add_sub_cancel]
  field_simp
  rw [pow_add]
  ring

theorem expansion (n : ℕ) {z : ℂ} (hs : sinh z ≠ 0) (u : ℂ) :
    Step60.Fusion.T n z u = ∑ j ∈ range (2*(2*n)+1),
      factor n j z u • RealPoint.value (transferCoeff n j) (2*cosh z) := by
  apply Matrix.ext
  intro i k
  have h₁ : AnalyticOnNhd ℂ (fun v => Step60.Fusion.T n z v i k) Set.univ :=
    fun _ _ => Physical.entry n (η:=fun _ => z) analyticAt_const hs
      (δ:=fun _ => (0 : FcSite n)) analyticAt_const analyticAt_id i k
  have h₂ : AnalyticOnNhd ℂ (fun v => (∑ j ∈ range (2*(2*n)+1),
      factor n j z v • RealPoint.value (transferCoeff n j) (2*cosh z)) i k) Set.univ := by
    intro v _
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro j _
    unfold factor
    fun_prop
  have he : ∀ᶠ v in 𝓝 (0:ℂ), sinh (v+z) ≠ 0 :=
    (show ContinuousAt (fun v => sinh (v+z)) (0:ℂ) by fun_prop).eventually_ne (by simpa using hs)
  apply congrFun (h₁.eq_of_frequently_eq h₂ (z₀:=(0:ℂ)) _) u
  exact ((he.filter_mono nhdsWithin_le_nhds).mono
    (fun _ hh => by rw [expansion_regular _ hs hh])).frequently

end XXZ.Step61.Site



