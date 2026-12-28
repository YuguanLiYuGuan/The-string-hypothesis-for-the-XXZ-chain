import AnnalsGibbs.ClaudeTBATayP
import AnnalsGibbs.ClaudeTBATayA
import AnnalsGibbs.ClaudeTBACoup

/-!
The mixed derivatives at zero displacement for a rational angle (08_easyplane.tex:307-325).

By the elimination log Λ near zero displacements is f(Σ_ν S_ν(λ_ν)) with one function f, analytic near 0, where the source S_ν
depends only on the displacement of the pair ν.  A derivative of first order in each displacement depends on S_ν only through its
derivative at 0.  Hence the derivatives in the inverse temperatures β_1, …, β_n, all of whose sources have the same derivative,
are the derivatives of the function b ↦ f(b S') of one variable, and f(b S') = P(b) + b Δ.  In the same way the derivative in the
displacement of one more pair gives iπ f_{D_k}(x₀; b).  No regularity in λ of the solution is assumed.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Taylor

/-! ### Mixed derivatives of a function of the source -/

section Source
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative Dⁿf(c)(s_1, …, s_n), taken in the first direction first. -/
def along : (n : ℕ) → (E → F) → (Fin n → E) → E → F
  | 0, f, _ => f
  | n+1, f, s => along n (fun y => fderiv 𝕜 f y (s 0)) fun i => s i.succ

/-- Let f be analytic near c and let e_i be functions of one variable with e_i(0) = 0 and e_i'(0) = s_i.  Then the mixed
derivative of f(c + Σ e_i(β_i)) of first order in each β_i at β = 0 is Dⁿf(c)(s_1, …, s_n): it depends on e_i only through s_i. -/
theorem mixed_source : ∀ {n : ℕ} {f : E → F} {c : E}, ContDiffAt 𝕜 ω f c → ∀ {e : Fin n → 𝕜 → E} {s : Fin n → E},
    (∀ i, e i 0 = 0) → (∀ i, HasDerivAt (e i) (s i) 0) →
      mixed n (fun β : Fin n → 𝕜 => f (c + ∑ i, e i (β i))) = along (𝕜 := 𝕜) n f s c
  | 0, f, c, _, e, s, _, _ => by change f (c + ∑ i : Fin 0, _) = f c; simp
  | n+1, f, c, hf, e, s, h0, h => by
    have h1 : Tendsto (fun β : Fin n → 𝕜 => c + ∑ i : Fin n, e i.succ (β i)) (𝓝 0) (𝓝 c) := by
      have h2 : Tendsto (fun β : Fin n → 𝕜 => c + ∑ i : Fin n, e i.succ (β i)) (𝓝 0) (𝓝 (c + ∑ _i : Fin n, 0)) := by
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
        have h3 := (h i.succ).continuousAt.tendsto
        rw [h0] at h3
        exact h3.comp ((continuous_apply i).tendsto' (0 : Fin n → 𝕜) 0 rfl)
      simpa using h2
    have hd : d1 (fun β : Fin (n+1) → 𝕜 => f (c + ∑ i, e i (β i))) =ᶠ[𝓝 0]
        fun β : Fin n → 𝕜 => (fun y => fderiv 𝕜 f y (s 0)) (c + ∑ i : Fin n, e i.succ (β i)) := by
      filter_upwards [h1.eventually (hf.eventually (by simp))] with β hβ
      have h4 : HasDerivAt (fun t : 𝕜 => c + (e 0 t + ∑ i : Fin n, e i.succ (β i))) (s 0) 0 :=
        ((h 0).add_const _).const_add c
      have h5 : HasFDerivAt f (fderiv 𝕜 f (c + ∑ i : Fin n, e i.succ (β i))) (c + (e 0 0 + ∑ i : Fin n, e i.succ (β i))) := by
        rw [h0, zero_add]; exact (hβ.differentiableAt (by simp)).hasFDerivAt
      have h6 := (h5.comp_hasDerivAt (0:𝕜) h4).deriv
      unfold d1
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact h6
    change mixed n (d1 _) = _
    rw [mixed_congr hd]
    exact mixed_source ((hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const) (fun i => h0 i.succ) fun i => h i.succ

/-- If all functions e_i have the same derivative v at 0, the mixed derivative of f(c + Σ e_i(β_i)) is the n-th derivative of
f(c + b v) at b = 0. -/
theorem mixed_equal {n : ℕ} {f : E → F} {c v : E} (hf : ContDiffAt 𝕜 ω f c) {e : Fin n → 𝕜 → E} (h0 : ∀ i, e i 0 = 0)
    (h : ∀ i, HasDerivAt (e i) v 0) :
    mixed n (fun β : Fin n → 𝕜 => f (c + ∑ i, e i (β i))) = iteratedDeriv n (fun b : 𝕜 => f (c + b • v)) 0 := by
  have h1 := mixed_source hf (e := fun (_ : Fin n) (t : 𝕜) => t • v) (s := fun _ => v) (fun _ => zero_smul _ _)
    fun _ => by simpa using (hasDerivAt_id (0:𝕜)).smul_const v
  rw [mixed_source hf h0 h, ← h1, ← mixed_sum]
  simp only [Finset.sum_smul]

/-- With one more variable, whose function has the derivative u at 0, the mixed derivative is the n-th derivative of
Df(c + b v) u. -/
theorem mixed_extra {n : ℕ} {f : E → F} {c u v : E} (hf : ContDiffAt 𝕜 ω f c) {e : Fin (n+1) → 𝕜 → E} (h0 : ∀ i, e i 0 = 0)
    (hu : HasDerivAt (e 0) u 0) (h : ∀ i : Fin n, HasDerivAt (e i.succ) v 0) :
    mixed (n+1) (fun β : Fin (n+1) → 𝕜 => f (c + ∑ i, e i (β i))) =
      iteratedDeriv n (fun b : 𝕜 => fderiv 𝕜 f (c + b • v) u) 0 := by
  have h1 : ∀ i, HasDerivAt (e i) ((Fin.cons u fun _ => v : Fin (n+1) → E) i) 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simpa using h i
  rw [mixed_source hf h0 h1]
  have h2 : ContDiffAt 𝕜 ω (fun y => fderiv 𝕜 f y u) c := (hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  rw [← mixed_equal h2 (e := fun (_ : Fin n) (t : 𝕜) => t • v) (fun _ => zero_smul _ _)
    fun _ => by simpa using (hasDerivAt_id (0:𝕜)).smul_const v]
  exact (mixed_source h2 (e := fun (_ : Fin n) (t : 𝕜) => t • v) (s := fun _ => v) (fun _ => zero_smul _ _)
    fun _ => by simpa using (hasDerivAt_id (0:𝕜)).smul_const v).symm

end Source

/-! ### Displacements proportional to inverse temperatures -/

section Temperatures
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivatives along the real axis of a function that is analytic near 0. -/
theorem iteratedDeriv_real : ∀ (n : ℕ) {h : ℂ → E}, ContDiffAt ℂ ω h 0 →
    iteratedDeriv n (fun b : ℝ => h b) 0 = iteratedDeriv n h 0
  | 0, h, _ => by simp
  | n+1, h, hh => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have h1 : ContDiffAt ℂ ω (deriv h) 0 := by
      have h2 : ContDiffAt ℂ ω (fun z => fderiv ℂ h z 1) 0 := (hh.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => (fderiv_apply_one_eq_deriv).symm)
    rw [← iteratedDeriv_real n h1]
    refine EventuallyEq.iteratedDeriv_eq n ?_
    have h3 : Tendsto (fun b : ℝ => (b:ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    filter_upwards [h3.eventually (hh.eventually (by simp))] with b hb
    refine ((hb.differentiableAt (by simp)).hasDerivAt.scomp_of_eq b (Complex.ofRealCLM.hasDerivAt (x := b)) rfl).deriv.trans ?_
    simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivatives in inverse temperatures β_ν, for displacements λ_ν = g β_ν: the n-th mixed derivative of f(Σ e_ν(λ_ν)) in
real or complex β_ν is the n-th derivative of f(b g v) in b at b = 0, where v is the common derivative of the functions e_ν
at 0. -/
theorem mixed_pairs {n : ℕ} {f : E → F} (hf : ContDiffAt ℂ ω f 0) {L : (Fin n → ℂ) → F} {e : Fin n → ℂ → E} {v : E}
    (h0 : ∀ i, e i 0 = 0) (h : ∀ i, HasDerivAt (e i) v 0) (hL : ∀ᶠ lam in 𝓝 0, L lam = f (∑ i, e i (lam i))) (g : ℂ) :
    mixed n (fun β : Fin n → ℝ => L fun i => g * β i) = iteratedDeriv n (fun b : ℝ => f ((b:ℂ) • g • v)) 0 ∧
      mixed n (fun β : Fin n → ℂ => L fun i => g * β i) = iteratedDeriv n (fun b : ℝ => f ((b:ℂ) • g • v)) 0 := by
  have hd : ∀ i, HasDerivAt (fun t : ℂ => e i (g * t)) (g • v) 0 := fun i => by
    have h1 : HasDerivAt (fun t : ℂ => g * t) g 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul g
    exact HasDerivAt.scomp_of_eq (0:ℂ) (h i) h1 (mul_zero g).symm
  constructor
  · have hr : ∀ i, HasDerivAt (fun t : ℝ => e i (g * t)) (g • v) 0 := fun i => by
      have h1 := (hd i).scomp_of_eq (0:ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))) (by simp)
      exact h1.congr_deriv (by simp)
    have hc : Tendsto (fun β : Fin n → ℝ => fun i => g * (β i : ℂ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
    have h1 : (fun β : Fin n → ℝ => L fun i => g * β i) =ᶠ[𝓝 0] fun β => f (0 + ∑ i, e i (g * (β i : ℝ))) := by
      filter_upwards [hc.eventually hL] with β hβ
      rw [hβ, zero_add]
    rw [mixed_congr h1, mixed_equal (hf.restrict_scalars ℝ) (fun i => by simp [h0]) hr]
    simp only [zero_add]
    rfl
  · have hc : Tendsto (fun β : Fin n → ℂ => fun i => g * β i) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)
    have h1 : (fun β : Fin n → ℂ => L fun i => g * β i) =ᶠ[𝓝 0] fun β => f (0 + ∑ i, e i (g * β i)) := by
      filter_upwards [hc.eventually hL] with β hβ
      rw [hβ, zero_add]
    rw [mixed_congr h1, mixed_equal hf (fun i => by simp [h0]) hd]
    have h2 : ContDiffAt ℂ ω (fun b : ℂ => f (b • g • v)) 0 := by
      refine ContDiffAt.comp (0:ℂ) (f := fun b : ℂ => b • g • v) (g := f) (by simpa using hf) ?_
      exact contDiffAt_id.smul contDiffAt_const
    rw [iteratedDeriv_real n h2]
    simp only [zero_add]

/-- The same with one more variable λ, whose function e_0 has the derivative u at 0: the derivative in λ and in the inverse
temperatures is the n-th derivative of Df(b g v)u in b at b = 0. -/
theorem mixed_pairs_extra {n : ℕ} {f : E → F} (hf : ContDiffAt ℂ ω f 0) {L : (Fin (n+1) → ℂ) → F}
    {e : Fin (n+1) → ℂ → E} {u v : E}
    (h0 : ∀ i, e i 0 = 0) (hu : HasDerivAt (e 0) u 0) (h : ∀ i : Fin n, HasDerivAt (e i.succ) v 0)
    (hL : ∀ᶠ lam in 𝓝 0, L lam = f (∑ i, e i (lam i))) (g : ℂ) :
    mixed n (fun β : Fin n → ℝ => deriv (fun lam : ℂ => L (Fin.cons lam fun i => g * β i)) 0) =
        iteratedDeriv n (fun b : ℝ => fderiv ℂ f ((b:ℂ) • g • v) u) 0 ∧
      mixed n (fun β : Fin n → ℂ => deriv (fun lam : ℂ => L (Fin.cons lam fun i => g * β i)) 0) =
        iteratedDeriv n (fun b : ℝ => fderiv ℂ f ((b:ℂ) • g • v) u) 0 := by
  have hf1 : ContDiffAt ℂ ω (fun y => fderiv ℂ f y u) 0 := (hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
  -- the derivative in λ
  have key : ∀ᶠ τ in 𝓝 (0 : Fin n → ℂ), deriv (fun lam : ℂ => L (Fin.cons lam τ)) 0 =
      fderiv ℂ f (∑ i : Fin n, e i.succ (τ i)) u := by
    have h1 : Tendsto (fun τ : Fin n → ℂ => ∑ i : Fin n, e i.succ (τ i)) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun τ : Fin n → ℂ => ∑ i : Fin n, e i.succ (τ i)) (𝓝 0) (𝓝 (∑ _i : Fin n, 0)) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have h3 := (h i).continuousAt.tendsto
        rw [h0] at h3
        exact h3.comp ((continuous_apply i).tendsto' (0 : Fin n → ℂ) 0 rfl)
      simpa using h2
    filter_upwards [near hL, h1.eventually (hf.eventually (by simp))] with τ h3 h4
    have h5 : (fun lam : ℂ => L (Fin.cons lam τ)) =ᶠ[𝓝 0] fun lam => f (e 0 lam + ∑ i : Fin n, e i.succ (τ i)) := by
      filter_upwards [h3] with lam h6
      rw [h6, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [h5.deriv_eq]
    have h7 : HasFDerivAt f (fderiv ℂ f (∑ i : Fin n, e i.succ (τ i))) (e 0 0 + ∑ i : Fin n, e i.succ (τ i)) := by
      rw [h0, zero_add]; exact (h4.differentiableAt (by simp)).hasFDerivAt
    exact (h7.comp_hasDerivAt (0:ℂ) (hu.add_const _)).deriv
  exact mixed_pairs hf1 (L := fun τ => deriv (fun lam : ℂ => L (Fin.cons lam τ)) 0) (fun i => h0 i.succ) h key g

end Temperatures

end XXZ.AnnalsGibbs.TBA.Taylor

namespace XXZ.AnnalsGibbs.TBA.Plane.Tay
open Src Taylor
variable {α : ℝ} {J : ℕ}

/-! ### The sources of the pairs -/

/-- The derivative of the source in b: 4π sin(πα) e₁ s_α for 𝒦δh + B - 𝒦R, and the linear coefficient e_* - Δ of (s_α * R_1)(0)
(08_easyplane.tex:307-311). -/
def dirT (h : 0 < α) (J : ℕ) : TabC J × ℂ := (srcC h J, ((eStar α - Real.cos (π*α) : ℝ) : ℂ))

/-- The derivative in the displacement of one pair of dimension D_k centred at x₀ + iφ_{D_k}, by (4.30): iπ a^{(k)}(x₀ - ·) for
B - 𝒦R and iπ (s_α * r'_1)(x₀) for (s_α * R_1)(0). -/
def IsDir (α : ℝ) (J k : ℕ) (x₀ : ℝ) (s : TabC J × ℂ) : Prop :=
  (∀ i x, s.1 i x = Complex.I * π * (aker α k (i+1) (x₀ - x) : ℝ)) ∧
    s.2 = Complex.I * π * (conv (sP α) (rker α k 1) x₀ : ℝ)

/-- r'_1 = -2C_{d_k} S_α. -/
theorem rker_first (α : ℝ) {k : ℕ} (hk : 1 ≤ k) : rker α k 1 = fun x => -KK2 α (row α k).d x := by
  funext x
  have h1 : (row α 1).A = 1 - α := rfl
  have h2 : (row α 1).σ = 1 := rfl
  unfold rker
  rw [ite_eq_left hk, h1, h2, one_mul, sub_sub_cancel]

theorem conv_rker (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    conv (sP α) (rker α k 1) x = -conv (sP α) (KK2 α (row α k).d) x := by
  rw [rker_first α hk]
  unfold conv
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_neg _ _)

theorem thermal_factor (a c : ℝ) : (2 * Complex.I * (a : ℂ)) * (Complex.I * π * (c : ℂ)) = ((-(2 * π * a) * c : ℝ) : ℂ) := by
  push_cast; linear_combination (2 * (a:ℂ) * π * c) * Complex.I_mul_I

/-- For the temperature pairs, k = 1, x₀ = 0 and λ = 2i sin(πα) β, the derivative in β is that in b. -/
theorem IsDir.thermal (hC : Complete α J) {s : TabC J × ℂ} (hs : IsDir α J 1 0 s) :
    (2 * Complex.I * (Real.sin (π*α) : ℝ)) • s = dirT hC.pos J := by
  have hL := hC.isLen
  refine Prod.ext ?_ ?_
  · funext i
    ext x
    have h1 : 1 ≤ (i:ℕ)+1 := by omega
    have h2 : (((i:ℕ)+1 : ℕ) : ℕ∞) ≤ J := by exact_mod_cast i.2
    have h3 := (thermal_elim hL h1 h2 (0 - x)).1
    rw [← source_kernel hL le_rfl (by exact_mod_cast hC.one_le) h1 h2] at h3
    change (2 * Complex.I * (Real.sin (π*α) : ℝ)) * s.1 i x = srcC hC.pos J i x
    rw [hs.1]
    have h4 : (2 * Complex.I * (Real.sin (π*α) : ℝ)) * (Complex.I * π * (aker α 1 (i+1) (0 - x) : ℝ)) =
        ((-(2 * π * Real.sin (π*α)) * aker α 1 (i+1) (0 - x) : ℝ) : ℂ) := thermal_factor _ _
    rw [h4, h3]
    unfold srcC
    by_cases hi : (i:ℕ) = 0
    · rw [ite_eq_left (by omega), ite_eq_left hi, zero_sub, sP_neg]
      change _ = ((4 * π * Real.sin (π*α) : ℝ) : ℂ) * ((srcE hC.pos).fn x : ℝ)
      rw [srcE_fn]; push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right hi, Complex.ofReal_zero]; rfl
  · have h3 := (thermal_elim hL le_rfl (by exact_mod_cast hC.one_le) 0).2
    change (2 * Complex.I * (Real.sin (π*α) : ℝ)) * s.2 = ((eStar α - Real.cos (π*α) : ℝ) : ℂ)
    have h5 : conv (sP α) (fun y => -(2 * π * Real.sin (π*α)) * rker α 1 1 y) 0 =
        -(2 * π * Real.sin (π*α)) * conv (sP α) (rker α 1 1) 0 := by
      unfold conv
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by beta_reduce; ring)
    rw [hs.2, ← h3, h5]
    exact thermal_factor _ _

/-! ### log Λ as a function of the sources -/

/-- **log Λ as an analytic function of the sources of a finite table.**  There is one function f(y, r), analytic near 0, with
f(y, r) = log(2 cosh(z/2)) + (s_α * Φ(x)_1)(0) - r for the solution x = 𝒦Φ(x) + y near 0.  Along the source of the temperature
pairs it is P(b) + b Δ, and its derivative there in the direction of a pair of dimension D_k centred at x₀ is
iπ f_{D_k}(x₀; b). -/
theorem exists_table (hC : Complete α J) (z : ℝ) : ∃ f : TabC J × ℂ → ℂ, ContDiffAt ℂ ω f 0 ∧
    (∀ᶠ x in 𝓝 (0 : TabC J), ∀ r, f (x - KC α J (PhiC α z J x), r) =
      (Real.log (2 * Real.cosh (z/2)) : ℝ) + ellC α J (PhiC α z J x) - r) ∧
    (∀ᶠ b : ℝ in 𝓝 0, f ((b:ℂ) • dirT hC.pos J) = ((Pr α b z + b * Real.cos (π*α) : ℝ) : ℂ)) ∧
    ∀ k, 1 ≤ k → k ≤ J → ∀ x₀ s, IsDir α J k x₀ s → ∀ᶠ b : ℝ in 𝓝 0,
      fderiv ℂ f ((b:ℂ) • dirT hC.pos J) s = Complex.I * π * (fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) := by
  obtain ⟨f, hf, h1, h2⟩ := (closed hC z).exists_value (ellC α J) ((Real.log (2 * Real.cosh (z/2)) : ℝ) : ℂ)
  have hw := wC_tendsto hC z
  have key : ∀ᶠ b : ℝ in 𝓝 0, (b:ℂ) • dirT hC.pos J =
      (wC α z J b - KC α J (PhiC α z J (wC α z J b)), (b:ℂ) * ((eStar α - Real.cos (π*α) : ℝ) : ℂ)) := by
    filter_upwards [wC_eq hC z] with b hb
    rw [show wC α z J b - KC α J (PhiC α z J (wC α z J b)) = (b:ℂ) • srcC hC.pos J from sub_eq_of_eq_add' hb]
    rfl
  refine ⟨f, hf, h1, ?_, fun k hk1 hk2 x₀ s hs => ?_⟩
  · filter_upwards [key, hw.eventually h1, value_P hC z] with b h3 h4 h5
    rw [h3, h4, h5]; push_cast; ring
  · filter_upwards [key, hw.eventually h2, value_f hC z hk2 x₀ hs.1] with b h3 h4 ⟨U, h5, h6⟩
    rw [h3]
    refine (h4 _ U s.1 s.2 h5).trans ?_
    rw [h6, hs.2, conv_rker α hk1]
    push_cast; ring

section Family
variable {ι : Type*} [Fintype ι]

/-- The exact relations of the elimination for a finite family of pairs near zero displacement, as relations between bounded
continuous functions: δl = 𝒦δh + B - 𝒦R with δh = Φ(δl), and log Λ = log(2 cosh(z/2)) + (s_α * (δh_1 - R_1))(0).  The source
S_ν = (B - 𝒦R, (s_α * R_1)(0)) of the pair ν depends only on its displacement λ_ν and has the derivative (4.30) at λ_ν = 0. -/
structure Family (α : ℝ) (J : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (L : (ι → ℂ) → ℂ) (X : (ι → ℂ) → TabC J)
    (S : ι → ℂ → TabC J × ℂ) : Prop where
  small : Tendsto X (𝓝 0) (𝓝 0)
  elim : ∀ᶠ lam in 𝓝 0, X lam = KC α J (PhiC α z J (X lam)) + ∑ ν, (S ν (lam ν)).1
  value : ∀ᶠ lam in 𝓝 0, L lam = (Real.log (2 * Real.cosh (z/2)) : ℝ) + ellC α J (PhiC α z J (X lam)) - ∑ ν, (S ν (lam ν)).2
  zero : ∀ ν, S ν 0 = 0
  deriv : ∀ ν, ∃ s, HasDerivAt (S ν) s 0 ∧ IsDir α J (k ν) (x₀ ν) s

theorem Family.map {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {L : (ι → ℂ) → ℂ} {X : (ι → ℂ) → TabC J} {S : ι → ℂ → TabC J × ℂ}
    (F : Family α J z k x₀ L X S) {f : TabC J × ℂ → ℂ} (hf : ∀ᶠ x in 𝓝 (0 : TabC J), ∀ r, f (x - KC α J (PhiC α z J x), r) =
      (Real.log (2 * Real.cosh (z/2)) : ℝ) + ellC α J (PhiC α z J x) - r) :
    ∀ᶠ lam in 𝓝 0, L lam = f (∑ ν, S ν (lam ν)) := by
  filter_upwards [F.small.eventually hf, F.elim, F.value] with lam h1 h2 h3
  have h4 : ∑ ν, S ν (lam ν) = (X lam - KC α J (PhiC α z J (X lam)), ∑ ν, (S ν (lam ν)).2) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact (sub_eq_of_eq_add' h2).symm
    · rw [Prod.snd_sum]
  rw [h4, h1, h3]

/-- The derivatives (iπ)⁻¹∂_λ of the sources are determined by (4.30). -/
theorem IsDir.unique {k : ℕ} {x₀ : ℝ} {s t : TabC J × ℂ} (hs : IsDir α J k x₀ s) (ht : IsDir α J k x₀ t) : s = t := by
  refine Prod.ext ?_ (hs.2.trans ht.2.symm)
  funext i
  ext x
  exact (hs.1 i x).trans (ht.1 i x).symm

end Family

/-- **The Taylor coefficients of the pressure at a rational angle** (08_easyplane.tex:312-317): for n temperature pairs with
λ_i = 2i sin(πα) β_i the mixed derivative of log Λ of first order in β_1, …, β_n at zero is the n-th derivative of P(b) + bΔ at
b = 0, for real or complex β_i. -/
theorem Family.pressure (hC : Complete α J) {z : ℝ} {n : ℕ} {L : (Fin n → ℂ) → ℂ} {X : (Fin n → ℂ) → TabC J}
    {S : Fin n → ℂ → TabC J × ℂ} (F : Family α J z (fun _ => 1) (fun _ => 0) L X S) :
    mixed n (fun β : Fin n → ℝ => L fun i => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β i) =
        iteratedDeriv n (fun b : ℝ => ((Pr α b z + b * Real.cos (π*α) : ℝ) : ℂ)) 0 ∧
      mixed n (fun β : Fin n → ℂ => L fun i => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β i) =
        iteratedDeriv n (fun b : ℝ => ((Pr α b z + b * Real.cos (π*α) : ℝ) : ℂ)) 0 := by
  obtain ⟨f, hf, h1, h2, -⟩ := exists_table hC z
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h3 := F.map h1
    have h4 := mixed_pairs hf (L := L) (e := S) (v := 0) (fun i => i.elim0) (fun i => i.elim0) h3
      (2 * Complex.I * (Real.sin (π*α) : ℝ))
    have h5 := h2.self_of_nhds
    simp only [iteratedDeriv_zero, Complex.ofReal_zero, zero_smul] at h4 h5 ⊢
    rw [← h5]; exact h4
  · obtain ⟨s, h3, h4⟩ := F.deriv ⟨0, hn⟩
    have h5 : ∀ i, HasDerivAt (S i) s 0 := fun i => by
      obtain ⟨t, h6, h7⟩ := F.deriv i
      rwa [h7.unique h4] at h6
    have h6 := mixed_pairs hf F.zero h5 (F.map h1) (2 * Complex.I * (Real.sin (π*α) : ℝ))
    rw [h4.thermal hC, EventuallyEq.iteratedDeriv_eq n h2] at h6
    exact h6

/-- **The Taylor coefficients of the response at a rational angle** (08_easyplane.tex:317-320): with one more pair of dimension
D_k centred at x₀ + iφ_{D_k} and displacement λ the derivative of log Λ in λ and in β_1, …, β_n at zero is the n-th derivative of
iπ f_{D_k}(x₀; b) at b = 0. -/
theorem Family.response (hC : Complete α J) {z : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) {x₀ : ℝ} {L : (Fin (n+1) → ℂ) → ℂ}
    {X : (Fin (n+1) → ℂ) → TabC J} {S : Fin (n+1) → ℂ → TabC J × ℂ}
    (F : Family α J z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) L X S) :
    mixed n (fun β : Fin n → ℝ => _root_.deriv (fun lam : ℂ =>
          L (Fin.cons lam fun i => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β i)) 0) =
        iteratedDeriv n (fun b : ℝ => Complex.I * π * (fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ)) 0 ∧
      mixed n (fun β : Fin n → ℂ => _root_.deriv (fun lam : ℂ =>
          L (Fin.cons lam fun i => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β i)) 0) =
        iteratedDeriv n (fun b : ℝ => Complex.I * π * (fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ)) 0 := by
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_table hC z
  obtain ⟨u, hu, hu1⟩ := F.deriv 0
  have hr := h3 k hk1 hk2 x₀ u hu1
  -- the derivative of the source of a temperature pair, also for n = 0
  obtain ⟨s, h4, h5⟩ : ∃ s : TabC J × ℂ, (2 * Complex.I * (Real.sin (π*α) : ℝ)) • s = dirT hC.pos J ∧
      ∀ i : Fin n, HasDerivAt (S i.succ) s 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsin : 0 < Real.sin (π*α) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hC.pos)
        (by nlinarith [Real.pi_pos, hC.le_half])
      have hg : (2 * Complex.I * (Real.sin (π*α) : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hsin.ne')
      exact ⟨(2 * Complex.I * (Real.sin (π*α) : ℝ))⁻¹ • dirT hC.pos J, smul_inv_smul₀ hg _, fun i => i.elim0⟩
    · obtain ⟨s, h6, h7⟩ := F.deriv (Fin.succ ⟨0, hn⟩)
      have h7' : IsDir α J 1 0 s := h7
      refine ⟨s, h7'.thermal hC, fun i => ?_⟩
      obtain ⟨t, h8, h9⟩ := F.deriv i.succ
      have h9' : IsDir α J 1 0 t := h9
      rwa [h9'.unique h7'] at h8
  have h6 := mixed_pairs_extra hf F.zero hu h5 (F.map h1) (2 * Complex.I * (Real.sin (π*α) : ℝ))
  rw [h4, EventuallyEq.iteratedDeriv_eq n hr] at h6
  exact h6

#print axioms Taylor.mixed_source
#print axioms Taylor.mixed_pairs_extra
#print axioms IsDir.thermal
#print axioms exists_table
#print axioms Family.pressure
#print axioms Family.response
end XXZ.AnnalsGibbs.TBA.Plane.Tay
end
