import AnnalsGibbs.ClaudeTBAHalf
import AnnalsGibbs.ClaudeTBALimRes
import AnnalsGibbs.ClaudeTBAStrJ
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Data.Nat.Fib.Basic

/-!
Supplements to Section 7.2 and to the conventions of Section 1.2.

At zero angle the kernel (7.4) vanishes, while its one-sided limits are ±δ_0 (14o_scattering.tex, l. 43-44).  The transforms of
the kernels between the two terminal types are B̂_{+,-} = -σS_cG_u + σ and B̂_{-,-} = -σS_cG_v + σ with S_c(G_u + G_v) = 2 (l.
125-128).  At successive interchanges of the table the larger length grows at least like the Fibonacci numbers (l. 201-202).  At
Δ = 0 the pressure is an explicit integral which is even in b, so that the two choices of the sign of the coupling agree
(01_statement.tex, l. 30-38).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

/-! ### The one-sided limits at zero angle -/

/-- K_c(x)dx/c as a probability measure, 0 < c < 1. -/
def probK (c : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (KK c x / c)

theorem probK_prob {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : IsProbabilityMeasure (probK c) := by
  constructor
  have i1 : Integrable fun x => KK c x / c := (KK_integrable h0 h1).div_const c
  have i2 : ∀ x, 0 ≤ KK c x / c := fun x => div_nonneg (KK_pos h0 h1 x).le h0.le
  unfold probK
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal i1
      (Eventually.of_forall i2),
    integral_div, integral_KK h0 h1, div_self h0.ne', ENNReal.ofReal_one]

theorem probK_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (f : ℝ → E) :
    ∫ x, f x ∂(probK c) = ∫ x, (KK c x / c) • f x := by
  have hm : Measurable fun x => ENNReal.ofReal (KK c x / c) := ((continuous_KK h0 h1).div_const c).measurable.ennreal_ofReal
  unfold probK
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (div_nonneg (KK_pos h0 h1 x).le h0.le)]

/-- K_c(x)dx tends weakly to δ_0 as c ↑ 1. -/
theorem KK_dirac (f : ℝ →ᵇ ℝ) : Tendsto (fun c => ∫ x, KK c x * f x) (𝓝[<] 1) (𝓝 (f 0)) := by
  refine tendsto_of_seq_tendsto fun c hc => ?_
  have hc1 : Tendsto c atTop (𝓝 1) := hc.mono_right nhdsWithin_le_nhds
  have hc2 : ∀ᶠ n in atTop, 0 < c n ∧ c n < 1 := by
    filter_upwards [hc1.eventually (lt_mem_nhds zero_lt_one), hc.eventually self_mem_nhdsWithin] with n a1 a2
    exact ⟨a1, a2⟩
  classical
  let c' : ℕ → ℝ := fun n => if 0 < c n ∧ c n < 1 then c n else 1/2
  have h1 : ∀ n, 0 < c' n ∧ c' n < 1 := fun n => by
    change 0 < (if 0 < c n ∧ c n < 1 then c n else 1/2) ∧ (if 0 < c n ∧ c n < 1 then c n else 1/2) < 1
    split_ifs with h
    · exact h
    · norm_num
  have h2 : c' =ᶠ[atTop] c := hc2.mono fun n hn => ite_eq_left hn
  have h3 : Tendsto c' atTop (𝓝 1) := hc1.congr' h2.symm
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨probK (c' n), probK_prob (h1 n).1 (h1 n).2⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have h4 : Tendsto μ atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun k => ?_
    have e1 : ∀ n, charFun (μ n : Measure ℝ) k = ((Sh (c' n) k : ℝ) : ℂ) / (c' n : ℂ) := fun n => by
      change charFun (probK (c' n)) k = _
      rw [charFun_apply_real, probK_integral (h1 n).1 (h1 n).2, ← ft_KK (by rw [abs_of_pos (h1 n).1]; exact (h1 n).2)]
      unfold ft
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [Complex.real_smul]
      push_cast
      ring
    have e2 : charFun (μ₀ : Measure ℝ) k = 1 := by
      change charFun (Measure.dirac (0:ℝ)) k = 1
      simp
    rw [e2]
    have h5 := (((Sh_cont k).tendsto 1).comp h3).div ((Complex.continuous_ofReal.tendsto 1).comp h3) (by simp)
    rw [Sh_one] at h5
    simp only [Complex.ofReal_one, div_one] at h5
    exact h5.congr fun n => (e1 n).symm
  have h6 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h4) f
  have h7 : ∫ x, f x ∂(μ₀ : Measure ℝ) = f 0 := integral_dirac _ _
  rw [h7] at h6
  have h8 := h3.mul h6
  rw [one_mul] at h8
  refine h8.congr' ?_
  filter_upwards [h2] with n hn
  change c' n * ∫ x, f x ∂(probK (c' n)) = _
  rw [probK_integral (h1 n).1 (h1 n).2, ← integral_const_mul, hn]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have : c n ≠ 0 := by rw [← hn]; exact (h1 n).1.ne'
  rw [smul_eq_mul]
  field_simp

/-- **The one-sided limits of (7.4) at zero angle.** As θ ↓ 0 the measures a(n,φ;x)dx with φ + nπα ≡ θ tend weakly to δ_0, as θ
↑ 2π to -δ_0, whereas the kernel at the angle zero is zero (14o_scattering.tex, l. 43-44). -/
theorem one_sided (f : ℝ →ᵇ ℝ) :
    Tendsto (fun θ => ∫ x, Real.sin θ / (2 * π * (Real.cosh x - Real.cos θ)) * f x) (𝓝[>] 0) (𝓝 (f 0)) ∧
    Tendsto (fun θ => ∫ x, Real.sin θ / (2 * π * (Real.cosh x - Real.cos θ)) * f x) (𝓝[<] (2*π)) (𝓝 (-f 0)) := by
  have hπ := Real.pi_pos
  have e : ∀ θ x, Real.sin θ / (2 * π * (Real.cosh x - Real.cos θ)) = KK (1 - θ/π) x := fun θ x => by
    unfold KK
    rw [show π * (1 - θ/π) = π - θ by field_simp, Real.sin_pi_sub, Real.cos_pi_sub, ← sub_eq_add_neg]
  constructor
  · have h1 : Tendsto (fun θ : ℝ => 1 - θ/π) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun θ : ℝ => 1 - θ/π) (𝓝 0) (𝓝 (1 - 0/π)) := (by fun_prop : Continuous fun θ : ℝ => 1 - θ/π).tendsto 0
        rw [zero_div, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        have : 0 < θ / π := div_pos hθ hπ
        change 1 - θ/π < 1
        linarith
    refine ((KK_dirac f).comp h1).congr fun θ => ?_
    simp only [Function.comp_apply, e]
  · have h1 : Tendsto (fun θ : ℝ => θ/π - 1) (𝓝[<] (2*π)) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun θ : ℝ => θ/π - 1) (𝓝 (2*π)) (𝓝 (2*π/π - 1)) := (by fun_prop : Continuous
          fun θ : ℝ => θ/π - 1).tendsto _
        rw [show 2*π/π - 1 = 1 by field_simp; norm_num] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        change θ/π - 1 < 1
        have : θ / π < 2 := by rw [div_lt_iff₀ hπ]; exact hθ
        linarith
    refine ((KK_dirac f).comp h1).neg.congr fun θ => ?_
    simp only [Function.comp_apply]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [e, show 1 - θ/π = -(θ/π - 1) by ring]
    unfold KK
    rw [mul_neg, Real.sin_neg, Real.cos_neg]
    ring

/-! ### The kernels between the terminal types -/

/-- **The transforms of the kernels between the two terminal types** (14o_scattering.tex, l. 125-128): B̂_{+,-} = -σS_cG_u + σ and
B̂_{-,-} = -σS_cG_v + σ, with S_c(G_u + G_v) = 2. -/
theorem terminal_transforms {α : ℝ} {N : ℕ∞} (hL : IsLen α N) {J : ℕ} (hJ : (J:ℕ∞) = N) (k : ℝ) :
    ft (B α (U J) (V J)) k = ((-(row α J).σ * Sh (row α J).c k * Gs (XY α J).1 (row α J).u k + (row α J).σ : ℝ) : ℂ) ∧
    ft (B α (V J) (V J)) k = ((-(row α J).σ * Sh (row α J).c k * Gs (XY α J).2 (row α J).v k + (row α J).σ : ℝ) : ℂ) ∧
    Sh (row α J).c k * (Gs (XY α J).1 (row α J).u k + Gs (XY α J).2 (row α J).v k) = 2 := by
  obtain ⟨h1, h0⟩ := hL.last J hJ.symm
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h0
  have hU : Data α (U J) := hL.dataU h1 hJ.le
  have hV : Data α (V J) := data hL (V J) ⟨h1, hJ.le⟩
  have e3 : Sh (row α J).c k * (Gs (XY α J).1 (row α J).u k + Gs (XY α J).2 (row α J).v k) = 2 := by
    have := (hL.adm h1 hJ.le).pair_Sh k h1 le_rfl
    rw [hA, h0, Ch_zero, mul_one, ← mul_add] at this
    exact this
  have e0 : ft (B α (U J) (U J)) k = (((row α J).σ * Sh (row α J).c k * Gs (XY α J).1 (row α J).u k - (row α J).σ : ℝ) : ℂ) := by
    have := ft_BR hL h1 hJ.le h1 hJ.le k
    refine this.trans ?_
    unfold Mh Gh ah
    rw [ite_eq_left le_rfl, ite_eq_left rfl, hA]
    congr 1; ring
  have neg : ∀ f g : ℝ → ℝ, (∀ x, f x = - g x) → ft f k = - ft g k := fun f g h => by
    unfold ft
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [h]; push_cast; ring
  have e1 := neg _ _ fun x => B_minus h0 hU hU.len_pos x
  refine ⟨?_, ?_, e3⟩
  · rw [e1, e0]; push_cast; ring
  · rw [neg _ _ fun x => B_minus' h0 hV hU.len_pos x, e1, e0, neg_neg, Complex.ofReal_inj]
    linear_combination (row α J).σ * e3

/-- ‖a_j‖₁ = A_j for Δ < 1 (14o_scattering.tex, l. 203). -/
theorem a_norm {α : ℝ} {N : ℕ∞} (hL : IsLen α N) {i : Species} (hi : i.mem N) : ∫ x, |i.a α x| = i.wid α := by
  have h := data hL i (idx_mem hi)
  simp only [a_eq, abs_mul, sg_abs, one_mul]
  simp only [fun x => abs_of_pos (KK_pos h.wid_pos h.wid_lt x)]
  exact integral_KK h.wid_pos h.wid_lt

/-! ### The growth of the lengths at the interchanges -/

/-- At an interchange the new larger length is at least the sum of the larger lengths after and before the previous interchange.
-/
theorem v_interchange {α : ℝ} (h : α ≤ 1/2) {i i' : ℕ} (hi : (row α i).sw) (hi' : (row α i').sw) (hlt : i < i') :
    (row α i).v + (row α (i+1)).v ≤ (row α (i'+1)).v := by
  have h1 : ∀ n, (row α i).v ≤ (row α (i+1+n)).u := fun n => by
    cases n with
    | zero =>
      rw [add_zero, row_succ h, Step.next_sw _ hi.2]
    | succ n =>
      rw [show i + 1 + (n+1) = (i + 1 + n) + 1 by ring]
      exact (v_mono' h (by omega)).trans (v_mono h (i+1+n)).2.1
  have h2 : (row α (i'+1)).v = (row α i').u + (row α i').v := by rw [row_succ h, Step.next_sw _ hi'.2]
  have h3 := h1 (i' - (i+1))
  rw [show i + 1 + (i' - (i+1)) = i' by omega] at h3
  have h4 := v_mono' h (show i + 1 ≤ i' by omega)
  omega

/-- **The Fibonacci bound** (14o_scattering.tex, l. 201-202): if t_0 < t_1 < … are interchanges, the larger length after the
interchange t_n is at least the Fibonacci number F_{n+1}. -/
theorem v_fib {α : ℝ} (h : α ≤ 1/2) {t : ℕ → ℕ} (ht : StrictMono t) (hs : ∀ n, (row α (t n)).sw) :
    ∀ n, Nat.fib (n+1) ≤ (row α (t n + 1)).v
  | 0 => v_pos α _
  | 1 => v_pos α _
  | n+2 => by
    have h1 := v_interchange h (hs (n+1)) (hs (n+2)) (ht (by omega))
    have h2 := v_fib h ht hs n
    have h3 := v_fib h ht hs (n+1)
    have h4 : (row α (t n + 1)).v ≤ (row α (t (n+1))).v := v_mono' h (ht (by omega))
    rw [show n + 2 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]
    omega

/-! ### Δ = 0 -/

/-- **The pressure at Δ = 0**: P(b,z) = -z/2 + ∫ (2π cosh x)⁻¹ [log(1 + e^{z - 2b/cosh x}) + log(1 + e^{z + 2b/cosh x})] dx for
z ≤ 0. -/
theorem pressure_half (b : ℝ) {z : ℝ} (hz : z ≤ 0) : Pr (1/2) b z = -(z/2) + ∫ x, 1 / (2 * π * Real.cosh x) *
    (Real.log (1 + Real.exp (z - 2 * b / Real.cosh x)) + Real.log (1 + Real.exp (z + 2 * b / Real.cosh x))) := by
  obtain ⟨-, -, -, haV, -, -, hell⟩ := example_half b hz
  have hπ := Real.pi_pos
  have aU : ∀ x, (U 1).a (1/2) x = 1 / (2 * π * Real.cosh x) := fun x => by
    have e1 : (U 1).wid (1/2) = 1/2 := by
      change (1 - 1/2 : ℝ) = 1/2
      norm_num
    have e2 : (U 1).sg (1/2) = 1 := rfl
    rw [a_eq, e1, e2]
    unfold KK
    rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have h1 := coupledP isLen_half b hz
  have h2 := h1.unique (Ang.hasSum_spJ le_rfl fun j : Species => j.sg (1/2) * ∫ x, j.a (1/2) x * RS ((1:ℕ):ℕ∞) (1/2) b z j x)
  rw [Finset.sum_range_one] at h2
  have sU : (U (0+1)).sg (1/2) = 1 := rfl
  have sV : (V 1).sg (1/2) = -1 := rfl
  have rU : ∀ x, RS ((1:ℕ):ℕ∞) (1/2) b z (U (0+1)) x = Real.log (1 + Real.exp (z - 2 * b / Real.cosh x)) := fun x => by
    unfold RS
    have : ellS ((1:ℕ):ℕ∞) (1/2) b z (U (0+1)) x = 2 * b / Real.cosh x - z := (hell x).1
    rw [this, neg_sub]
  have rV : ∀ x, RS ((1:ℕ):ℕ∞) (1/2) b z (V 1) x = Real.log (1 + Real.exp (z + 2 * b / Real.cosh x)) := fun x => by
    unfold RS
    have : ellS ((1:ℕ):ℕ∞) (1/2) b z (V 1) x = -(2 * b / Real.cosh x) - z := (hell x).2
    rw [this, show -(-(2 * b / Real.cosh x) - z) = z + 2 * b / Real.cosh x by ring]
  have aU' : ∀ x, (U (0+1)).a (1/2) x = 1 / (2 * π * Real.cosh x) := aU
  rw [sU, sV, one_mul] at h2
  simp only [rU, rV, haV, aU, aU'] at h2
  -- integrability of the two terms
  have hc : Integrable fun x => 1 / (2 * π * Real.cosh x) := by
    have h3 := KK_integrable (c := 1/2) (by norm_num) (by norm_num)
    refine h3.congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    unfold KK
    rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two, add_zero]
  have hb : ∀ s : ℝ, Integrable fun x => 1 / (2 * π * Real.cosh x) * Real.log (1 + Real.exp (z +
      s * (2 * b / Real.cosh x))) := fun s => by
    have m1 : Continuous fun x => Real.log (1 + Real.exp (z + s * (2 * b / Real.cosh x))) := by
      have c1 : Continuous fun x => 2 * b / Real.cosh x := continuous_const.div Real.continuous_cosh fun x =>
          (Real.cosh_pos x).ne'
      exact (by fun_prop : Continuous fun x => 1 + Real.exp (z + s * (2 * b / Real.cosh x))).log fun x => by positivity
    refine hc.mul_bdd (c := Real.log (1 + Real.exp (|z| + |s| * (2 * |b|)))) m1.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
    have c2 : |2 * b / Real.cosh x| ≤ 2 * |b| := by
      rw [abs_div, abs_of_pos (Real.cosh_pos x), abs_mul, abs_two]
      exact div_le_self (by positivity) (Real.one_le_cosh x)
    have c3 : z + s * (2 * b / Real.cosh x) ≤ |z| + |s| * (2 * |b|) := by
      refine add_le_add (le_abs_self _) ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left c2 (abs_nonneg _)
    have c4 : 0 ≤ Real.log (1 + Real.exp (z + s * (2 * b / Real.cosh x))) := Real.log_nonneg (by linarith [Real.exp_pos (z +
        s * (2 * b / Real.cosh x))])
    rw [Real.norm_eq_abs, abs_of_nonneg c4]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 c3])
  have hp := hb 1
  have hm := hb (-1)
  simp only [one_mul] at hp
  simp only [neg_one_mul, ← sub_eq_add_neg] at hm
  have h4 : ∫ x, 1 / (2 * π * Real.cosh x) * (Real.log (1 + Real.exp (z - 2 * b / Real.cosh x)) +
      Real.log (1 + Real.exp (z + 2 * b / Real.cosh x))) =
      (∫ x, 1 / (2 * π * Real.cosh x) * Real.log (1 + Real.exp (z - 2 * b / Real.cosh x))) +
        ∫ x, 1 / (2 * π * Real.cosh x) * Real.log (1 + Real.exp (z + 2 * b / Real.cosh x)) := by
    rw [← integral_add hm hp]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  have h5 : ∫ x, -(1 / (2 * π * Real.cosh x)) * Real.log (1 + Real.exp (z + 2 * b / Real.cosh x)) =
      -∫ x, 1 / (2 * π * Real.cosh x) * Real.log (1 + Real.exp (z + 2 * b / Real.cosh x)) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => neg_mul _ _)
  rw [h5] at h2
  rw [h4]
  linarith

/-- At Δ = 0 the pressure is even in b.  Both choices of the sign of the coupling in Section 1.2 therefore give the same P. -/
theorem pressure_half_even (b : ℝ) {z : ℝ} (hz : z ≤ 0) : Pr (1/2) (-b) z = Pr (1/2) b z := by
  rw [pressure_half _ hz, pressure_half _ hz]
  refine congrArg (fun y => -(z/2) + y) (integral_congr_ae (Eventually.of_forall fun x => ?_))
  beta_reduce
  rw [show z - 2 * -b / Real.cosh x = z + 2 * b / Real.cosh x by ring, show z + 2 * -b / Real.cosh x =
      z - 2 * b / Real.cosh x by ring]
  ring

#print axioms KK_dirac
#print axioms one_sided
#print axioms terminal_transforms
#print axioms a_norm
#print axioms v_fib
#print axioms pressure_half
#print axioms pressure_half_even
end XXZ.AnnalsGibbs.TBA.Plane
end
