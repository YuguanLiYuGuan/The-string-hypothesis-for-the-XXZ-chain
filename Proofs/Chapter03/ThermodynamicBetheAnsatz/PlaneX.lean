import AnnalsGibbs.ClaudeTBALemma45
import AnnalsGibbs.ClaudeTBAGreen
import AnnalsGibbs.ClaudeTBAKap
import AnnalsGibbs.ClaudeTBAEdges
import AnnalsGibbs.ClaudeTBABare
import AnnalsGibbs.ClaudeTBAPress
import AnnalsGibbs.ClaudeTBAAsgA

/-!
Statements of the easy-plane part in the form printed in the text.

1. Lemma 4.5 in the spaces L² ∩ L^∞ and L², with one pair of constants for each compact set of α (08_easyplane.tex).
2. The first identity of (4.20), q_j = ∂h_j/∂l_j, the transpose of 𝒦, the terminal densities (4.23) and the constants (4.24).
3. (3.8) for hyperbolic, sine and linear weights, and the edge term of (3.16) for hyperbolic weights (04_inversion.tex).
4. The transformed parameters for Δ < 0 (01_statement.tex): conjugation by ∏_{2|j} σ_j^z takes the chain at (Δ, b, z) to the
   chain at (-Δ, -b, z).  For Δ = cos πα this is the chain at (1-α, -b, z).
5. Definition 1.1 for 1/2 < α < 1: the string measure (1.6) at (α, b, z) has the densities of the solution of (4.22) at
   (1-α, -b, z).  It is the translate by iπ of the string measure at (1-α, -b, z).  Theorem A follows for 1/2 < α < 1 from
   the hypotheses of the case α ≤ 1/2 at the transformed parameters.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

/-! ### Lemma 4.5 -/

namespace XXZ.AnnalsGibbs.TBA.Plane
open BoundedContinuousFunction
open scoped ENNReal Classical ContDiff

variable {α : ℝ} {J : ℕ}

/-- ‖f‖₁ + ‖f‖_∞, a norm of L¹ ∩ L^∞. -/
def normLI (f : ℝ → ℝ) : ℝ≥0∞ := eLpNorm f 1 volume + eLpNorm f ⊤ volume

theorem normLI_le (f : BInt) {M : ℝ} (h : ‖f‖ ≤ M) : normLI f.fn ≤ ENNReal.ofReal (2 * M) := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans h
  calc normLI f.fn ≤ ENNReal.ofReal ‖f‖ + ENNReal.ofReal ‖f‖ :=
        add_le_add (f.eLpNorm_le (p := 1) le_rfl) (f.eLpNorm_le (p := ⊤) le_top)
    _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add h0 h0]; congr 1; ring

/-- The equations (4.22) almost everywhere on a table with J rows, in the class of Lemma 4.5, l - l⁰ ∈ (L² ∩ L^∞)^J and
T ∈ (L²)^J. -/
structure SolL2 (α : ℝ) (J : ℕ) (b z : ℝ) (l T H : ℕ → ℝ → ℝ) : Prop where
  l_two : ∀ j, 1 ≤ j → j ≤ J → MemLp (fun x => l j x - lP0 α z j) 2
  l_top : ∀ j, 1 ≤ j → j ≤ J → MemLp (fun x => l j x - lP0 α z j) ⊤
  T_two : ∀ j, 1 ≤ j → j ≤ J → MemLp (T j) 2
  nl : ∀ j, 1 ≤ j → j ≤ J → ∀ᵐ x, l j x =
    (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) + KP α J (fun i y => hP α z i (l i y)) j x
  lin : ∀ j, 1 ≤ j → j ≤ J → ∀ᵐ x, T j x = (if j = 1 then sP α x else 0) + KPt α J H j x
  hole : ∀ j, 1 ≤ j → j ≤ J → ∀ᵐ x, H j x = qP α z j (l j x) * T j x

/-- **Lemma 4.5 (lem:plane)**: for every compact K ⊂ (0, 1/2] there are constants C, C' such that on the finite table of every
α ∈ K and for all real b, z the equations (4.22) have a solution l = l⁰ + w, T, H with l - l⁰ ∈ (L² ∩ L^∞)^J and T ∈ (L²)^J,
unique almost everywhere in this class and real analytic in (b, z) with values in every L^p, 1 ≤ p ≤ ∞, with T_j > 0,
∂_b l = 4π sin(πα) Σ T and ‖T_j‖ + ‖H_j‖ ≤ C, (4.25), and with ‖l_j - l_j⁰‖ ≤ C'|b|, all norms in L¹ ∩ L^∞. -/
theorem lemma_4_5_compact {K : Set ℝ} (hK : IsCompact K) (hK' : K ⊆ Ioc 0 (1/2)) :
    ∃ C C' : ℝ, ∀ α ∈ K, ∀ J, Complete α J → ∃ w T H : ℕ → ℝ × ℝ → BInt,
      -- existence and uniqueness
      (∀ b z, SolL2 α J b z (fun j x => lP0 α z j + (w j (b, z)).fn x) (fun j => (T j (b, z)).fn) (fun j => (H j (b, z)).fn) ∧
        ∀ l' T' H' : ℕ → ℝ → ℝ, SolL2 α J b z l' T' H' → ∀ j, 1 ≤ j → j ≤ J →
          l' j =ᵐ[volume] (fun x => lP0 α z j + (w j (b, z)).fn x) ∧
          T' j =ᵐ[volume] (T j (b, z)).fn ∧ H' j =ᵐ[volume] (H j (b, z)).fn) ∧
      -- real analyticity
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), AnalyticOnNhd ℝ (fun q => BInt.toLp p (w j q)) univ ∧
        AnalyticOnNhd ℝ (fun q => BInt.toLp p (T j q)) univ ∧ AnalyticOnNhd ℝ (fun q => BInt.toLp p (H j q)) univ) ∧
      (∀ j, 1 ≤ j → AnalyticOnNhd ℝ (fun z => lP0 α z j) univ) ∧
      -- positivity, the derivative in b and the bounds
      ∀ b z j, 1 ≤ j → j ≤ J → (∀ x, 0 < (T j (b, z)).fn x) ∧
        (∀ x, HasDerivAt (fun b => lP0 α z j + (w j (b, z)).fn x)
          (4 * π * Real.sin (π * α) * ((row α j).σ * (T j (b, z)).fn x)) b) ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], HasDerivAt (fun b => BInt.toLp p (w j (b, z)))
          ((4 * π * Real.sin (π * α) * (row α j).σ) • BInt.toLp p (T j (b, z))) b) ∧
        normLI (T j (b, z)).fn + normLI (H j (b, z)).fn ≤ ENNReal.ofReal C ∧
        normLI (w j (b, z)).fn ≤ ENNReal.ofReal (C' * |b|) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun α h => absurd h (notMem_empty α)⟩
  obtain ⟨α₀, hα₀, hmin⟩ := hK.exists_isLeast hne
  have h0 : 0 < α₀ := (hK' hα₀).1
  refine ⟨4 * bdC α₀, 8 * π * bdC α₀, fun α hα J h => ?_⟩
  have hb : bdC α ≤ bdC α₀ := bdC_anti h0 (hmin hα)
  have hB : 0 < bdC α := bdC_pos α
  obtain ⟨w, T, H, e1, e2, e3, e4, e5⟩ := lemma_4_5 h
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  refine ⟨w, T, H, fun b z => ⟨⟨fun j _ _ => ?_, fun j _ _ => ?_, fun j _ _ => BInt.memLp _ (by norm_num),
    fun j h1 h2 => Eventually.of_forall ((e1 b z).nl j h1 (cast h2)),
    fun j h1 h2 => Eventually.of_forall ((e1 b z).lin j h1 (cast h2)),
    fun j h1 h2 => Eventually.of_forall ((e1 b z).hole j h1 (cast h2))⟩, fun l' T' H' hs => ?_⟩,
    fun p _ j => ⟨(BInt.toLp p).comp_analyticOnNhd (e3 j).1, (BInt.toLp p).comp_analyticOnNhd (e3 j).2.1,
      (BInt.toLp p).comp_analyticOnNhd (e3 j).2.2⟩, e4, fun b z j h1 h2 => ?_⟩
  · simp only [add_sub_cancel_left]; exact BInt.memLp _ (by norm_num)
  · simp only [add_sub_cancel_left]; exact BInt.memLp _ le_top
  · exact e2 b z l' T' H' (fun j h1 h2 => ⟨hs.l_two j h1 h2, hs.l_top j h1 h2, hs.T_two j h1 h2⟩)
      fun j h1 h2 => ⟨hs.nl j h1 h2, hs.lin j h1 h2, hs.hole j h1 h2⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := e5 b z j h1 h2
    refine ⟨fun x => (a1 x).1, fun x => ?_, fun p _ => ?_, ?_, ?_⟩
    · have h3 := (((BoundedContinuousFunction.evalCLM ℝ x).comp BInt.incl).hasFDerivAt.comp_hasDerivAt b a2).const_add
        (lP0 α z j)
      refine h3.congr_deriv ?_
      change (4 * π * Real.sin (π * α) * (row α j).σ) * (T j (b, z)).fn x = _
      ring
    · have h3 := (BInt.toLp p).hasFDerivAt.comp_hasDerivAt b a2
      rw [map_smul] at h3
      exact h3
    · refine (add_le_add (normLI_le _ (a3.trans hb)) (normLI_le _ (a4.trans hb))).trans (le_of_eq ?_)
      have h4 : 0 ≤ 2 * bdC α₀ := by linarith
      rw [← ENNReal.ofReal_add h4 h4]; congr 1; ring
    · have h4 : ‖w j (b, z)‖ ≤ 4 * π * bdC α₀ * |b| := by
        refine a5.trans ?_
        change 4 * π * Real.sin (π * α) * bdC α * |b| ≤ _
        have h5 := Real.sin_le_one (π * α)
        have h6 := Real.pi_pos
        have h7 : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by have := h.pos; positivity)
          (by have := h.le_half; nlinarith)
        have h8 : 4 * π * Real.sin (π * α) * bdC α ≤ 4 * π * 1 * bdC α₀ := by gcongr
        calc _ ≤ 4 * π * 1 * bdC α₀ * |b| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
          _ = _ := by ring
      refine (normLI_le _ h4).trans (le_of_eq ?_)
      congr 1; ring

/-! ### (4.20) and (4.22)-(4.24) -/

/-- (4.20), first identity: (1 - e^{-2πk}) K̂_c(k) = e^{-π(1-c)k} - e^{-π(1+c)k} for |c| < 1 and all real k. -/
theorem ft_KK_mul {c : ℝ} (hc : |c| < 1) (k : ℝ) : (1 - Complex.exp (-(2*π*k))) * ft (KK c) k =
    Complex.exp (-(π*(1-c)*k)) - Complex.exp (-(π*(1+c)*k)) := by
  rw [ft_KK hc]
  by_cases hk : k = 0
  · subst hk; simp
  · unfold Sh
    rw [ite_eq_right hk]
    have h1 : Real.sinh (π*k) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hk
    have key : (1 - Real.exp (-(2*π*k))) * (Real.sinh (π*c*k) / Real.sinh (π*k)) =
        Real.exp (-(π*(1-c)*k)) - Real.exp (-(π*(1+c)*k)) := by
      have e1 : 1 - Real.exp (-(2*π*k)) = 2 * Real.exp (-(π*k)) * Real.sinh (π*k) := by
        rw [Real.sinh_eq]
        have a1 : Real.exp (-(π*k)) * Real.exp (π*k) = 1 := by rw [← Real.exp_add]; simp
        have a2 : Real.exp (-(π*k)) * Real.exp (-(π*k)) = Real.exp (-(2*π*k)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination a2 - a1
      have e2 : Real.exp (-(π*(1-c)*k)) - Real.exp (-(π*(1+c)*k)) = 2 * Real.exp (-(π*k)) * Real.sinh (π*c*k) := by
        rw [Real.sinh_eq]
        have a1 : Real.exp (-(π*k)) * Real.exp (π*c*k) = Real.exp (-(π*(1-c)*k)) := by
          rw [← Real.exp_add]; congr 1; ring
        have a2 : Real.exp (-(π*k)) * Real.exp (-(π*c*k)) = Real.exp (-(π*(1+c)*k)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination a2 - a1
      rw [e1, e2]; field_simp
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) key

/-- q_j = ∂h_j/∂l_j, the definition of q_j after (4.22), in the ordinary rows and in the terminal row. -/
theorem hasDerivAt_hP (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) : HasDerivAt (hP α z j) (qP α z j t) t := by
  rw [funext (hP_eq α z hj), qP_eq α z hj t]
  have h3 := (hasDerivAt_phi (wt_wt α j z) (t - lP0 α z j)).comp t ((hasDerivAt_id t).sub_const (lP0 α z j))
  simpa using h3.const_add ((row α j).refH z)

/-- 𝒦ᵀ = Σ𝒦Σ after (4.22) is the transpose of 𝒦 on a finite table: Σ_j ∫(𝒦ᵀH)_j φ_j = Σ_j ∫H_j (𝒦φ)_j for integrable H_j and
bounded continuous φ_j. -/
theorem KPt_transpose (h : Complete α J) {H : ℕ → ℝ → ℝ} (hH : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ (J:ℕ∞) → Integrable (H i))
    (φ : ℕ → ℝ →ᵇ ℝ) : ∑ j ∈ Finset.range J, ∫ x, KPt α J H (j+1) x * φ (j+1) x =
      ∑ j ∈ Finset.range J, ∫ x, H (j+1) x * KP α J (fun i => φ i) (j+1) x := by
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  have := green h.isLen hH φ t le_rfl
  rw [ite_eq_right (lt_irrefl _), neg_zero, Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this

/-- H = qT in (4.22) reads H_j = T_j - ρ_j with ρ_j = T_j/(1 + e^{l_j}) in an ordinary row. -/
theorem hole_ordinary (z t T : ℝ) {j : ℕ} (hd : (row α j).d ≠ 0) :
    qP α z j t * T = T - T / (1 + Real.exp t) := by
  unfold qP; rw [ite_eq_right hd]
  have := Real.exp_pos t
  field_simp
  ring

/-- H = qT in (4.22) reads H = T - ρ₊ + ρ₋ with ρ_± = T θ̄_± in the terminal row, the last formula of (4.23). -/
theorem hole_terminal (z t T : ℝ) {j : ℕ} (hd : (row α j).d = 0) :
    qP α z j t * T = T - T * thp α z j t + T * thm α z j t := by
  unfold qP; rw [ite_eq_left hd]; ring

/-- The sentence after (4.23): in the terminal row the holes of the species + and the particles of the species - have equal
fillings, 1 - θ̄₊ = θ̄₋, only at z = 0. -/
theorem hole_equal_iff (α z t : ℝ) {j : ℕ} (hj : 1 ≤ j) : 1 - thp α z j t = thm α z j t ↔ z = 0 := by
  have key : 1 - thp α z j t = (1 + Real.exp (-(t - (row α j).gam z)))⁻¹ := by
    unfold thp
    have h1 := Real.exp_pos (t - (row α j).gam z)
    rw [Real.exp_neg]
    field_simp
    ring
  have hs : (0:ℝ) < (row α j).u + (row α j).v := by
    have h1 : 0 < (row α j).u := u_pos α j hj
    positivity
  rw [key]
  unfold thm
  rw [inv_inj, add_right_inj, Real.exp_eq_exp]
  unfold Step.gam
  constructor
  · intro h
    push_cast at h
    have h1 : ((row α j).u + (row α j).v : ℝ) * z = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left hs.ne'
  · rintro rfl; ring

/-- (4.24) in an ordinary row: 1 + e^{l_j⁰} = (χ_D/χ_v)², D = u + v. -/
theorem one_add_exp_lP0 (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hd : (row α j).d ≠ 0) :
    1 + Real.exp (lP0 α z j) = (chi z ((row α j).u + (row α j).v) / chi z (row α j).v) ^ 2 := by
  unfold lP0; rw [ite_eq_right hd]; exact Step.one_add_exp_refL z (u_pos α j hj) (v_pos α j)

/-- (4.24) in the terminal row: e^{l⁰} = χ_u/χ_v. -/
theorem exp_lP0_terminal (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hd : (row α j).d = 0) :
    Real.exp (lP0 α z j) = chi z (row α j).u / chi z (row α j).v := by
  unfold lP0; rw [ite_eq_left hd]; exact Step.exp_refE z (u_pos α j hj) (v_pos α j)

end XXZ.AnnalsGibbs.TBA.Plane

/-! ### (3.8) -/

namespace XXZ.AnnalsGibbs.TBA.Raw
open Plane

/-- [l] = 𝗌(lη) with 𝗌(v) = φ(2v) and η = it (02_spectrum.tex). -/
def brk (ϕ : ℂ → ℂ) (t l : ℝ) : ℂ := ϕ (2 * (l * (t * Complex.I)))

/-- β_k² = -cos φ_D [k][D-k] of (3.8). -/
def betaSq (ϕ : ℂ → ℂ) (t φD : ℝ) (D k : ℕ) : ℂ := -(Real.cos φD : ℂ) * brk ϕ t k * brk ϕ t ((D:ℝ) - k)

theorem brk_H (t l : ℝ) : brk phiH t l = (Real.sin (l * t) : ℂ) * Complex.I := by
  unfold brk phiH
  rw [show (2 * ((l:ℂ) * (t * Complex.I))) / 2 = ((l * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.sinh_mul_I,
    Complex.ofReal_sin]

theorem brk_T (t l : ℝ) : brk phiT t l = (Real.sinh (l * t) : ℂ) * Complex.I := by
  unfold brk phiT
  rw [show (2 * ((l:ℂ) * (t * Complex.I))) / 2 = ((l * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.sin_mul_I,
    Complex.ofReal_sinh]

theorem brk_R (t l : ℝ) : brk phiR t l = ((l * t : ℝ) : ℂ) * Complex.I := by
  unfold brk phiR; push_cast; ring

theorem betaSq_of {ϕ : ℂ → ℂ} {t φD : ℝ} {D k : ℕ} {x y : ℝ} (h1 : brk ϕ t k = (x:ℂ) * Complex.I)
    (h2 : brk ϕ t ((D:ℝ) - k) = (y:ℂ) * Complex.I) : betaSq ϕ t φD D k = ((Real.cos φD * x * y : ℝ) : ℂ) := by
  unfold betaSq
  rw [h1, h2]
  push_cast
  linear_combination (-(Complex.cos φD) * x * y) * Complex.I_sq

/-- **(3.8) for 0 ≤ Δ < 1**, t = πα: for the length D = u_j + v_j of any row of the table and 0 < k < D the width πc_j is at most
dist(kt, πℤ), and β_k² = -cos φ_D [k][D-k] = cos φ_D sin(kt) sin((D-k)t) > 0. -/
theorem cond_easyPlane {α : ℝ} {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) {k : ℕ} (hk : 0 < k)
    (hk2 : k < (row α j).u + (row α j).v) :
    π * (row α j).c ≤ Metric.infDist (k * (π * α)) (range fun n : ℤ => π * n) ∧
    betaSq phiH (π * α) (phD α j) ((row α j).u + (row α j).v) k = ((Real.cos (phD α j) * Real.sin (k * (π * α)) *
      Real.sin ((((row α j).u + (row α j).v : ℕ) - (k:ℝ)) * (π * α)) : ℝ) : ℂ) ∧
    0 < Real.cos (phD α j) * Real.sin (k * (π * α)) *
      Real.sin ((((row α j).u + (row α j).v : ℕ) - (k:ℝ)) * (π * α)) := by
  refine ⟨(Metric.le_infDist (range_nonempty _)).2 ?_, betaSq_of (brk_H _ _) (brk_H _ _), ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [Real.dist_eq]
    exact (width h h1 h2).1 k hk hk2 n
  · obtain ⟨e1, e2⟩ := cond_pos h h1 h2 hk hk2
    rw [← e1] at e2
    linarith

/-- **(3.8) for Δ > 1**, t = arcosh Δ, φ_D = 0: for 0 < k < D the width t is at most kt, and
β_k² = -[k][D-k] = sinh(kt) sinh((D-k)t) > 0. -/
theorem cond_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {D k : ℕ} (hk : 0 < k) (hk2 : k < D) :
    Real.arcosh Δ ≤ k * Real.arcosh Δ ∧
    betaSq phiT (Real.arcosh Δ) 0 D k =
      ((Real.sinh (k * Real.arcosh Δ) * Real.sinh (((D:ℝ) - k) * Real.arcosh Δ) : ℝ) : ℂ) ∧
    0 < Real.sinh (k * Real.arcosh Δ) * Real.sinh (((D:ℝ) - k) * Real.arcosh Δ) := by
  have ht := Real.arcosh_pos hΔ
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0:ℝ) < (D:ℝ) - k := sub_pos.2 (by exact_mod_cast hk2)
  refine ⟨le_mul_of_one_le_left ht.le h1, ?_,
    mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.sinh_pos_iff.2 (by positivity))⟩
  rw [betaSq_of (brk_T _ _) (brk_T _ _), Real.cos_zero, one_mul]

/-- **(3.8) for Δ = 1**, t = 1, φ_D = 0: for 0 < k < D the width 1 is at most k, and β_k² = -[k][D-k] = k(D-k) > 0. -/
theorem cond_isotropic {D k : ℕ} (hk : 0 < k) (hk2 : k < D) :
    (1:ℝ) ≤ k * 1 ∧ betaSq phiR 1 0 D k = (((k:ℝ) * ((D:ℝ) - k) : ℝ) : ℂ) ∧ 0 < (k:ℝ) * ((D:ℝ) - k) := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0:ℝ) < (D:ℝ) - k := sub_pos.2 (by exact_mod_cast hk2)
  refine ⟨by rwa [mul_one], ?_, by positivity⟩
  rw [betaSq_of (brk_R _ _) (brk_R _ _), Real.cos_zero, one_mul, mul_one, mul_one]

end XXZ.AnnalsGibbs.TBA.Raw

/-! ### The transformed parameters for Δ < 0 -/

namespace XXZ.AnnalsGibbs.TBA.Chain

variable {n : ℕ}

/-- The sign of σ_j^z at the even sites of the text and 1 at the odd ones; the site j of the text has the index j - 1. -/
def evenS (j : Fin n) (a : Bool) : ℂ := if (j:ℕ) % 2 = 1 ∧ a then -1 else 1

/-- The matrix ∏_{2|j} σ_j^z. -/
def evenZ (n : ℕ) : Matrix (Conf n) (Conf n) ℂ := Matrix.diagonal fun σ => ∏ j, evenS j (σ j)

/-- -1 at the even sites of the text and 1 at the odd ones. -/
def evenP (j : Fin n) : ℂ := if (j:ℕ) % 2 = 1 then -1 else 1

theorem evenS_sq (j : Fin n) (a : Bool) : evenS j a * evenS j a = 1 := by
  unfold evenS; split_ifs <;> norm_num

theorem evenZ_sq (n : ℕ) : evenZ n * evenZ n = 1 := by
  unfold evenZ
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext σ
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => evenS_sq j _

theorem evenZ_site (j : Fin n) (m : Matrix Bool Bool ℂ) :
    evenZ n * site j m * evenZ n = site j fun a b => evenS j a * m a b * evenS j b := by
  ext σ τ
  unfold evenZ
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold site
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · rw [ite_eq_left h, ite_eq_left h]
    have e : (∏ i, evenS i (σ i)) * (∏ i, evenS i (τ i)) = evenS j (σ j) * evenS j (τ j) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_eq_single j (fun i _ hi => by rw [h i hi]; exact evenS_sq i _)
        fun h => absurd (Finset.mem_univ j) h]
    linear_combination (m (σ j) (τ j)) * e
  · rw [ite_eq_right h, ite_eq_right h]; ring

theorem evenZ_mul (A B : Matrix (Conf n) (Conf n) ℂ) :
    evenZ n * (A * B) * evenZ n = (evenZ n * A * evenZ n) * (evenZ n * B * evenZ n) := by
  calc _ = evenZ n * A * 1 * B * evenZ n := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← evenZ_sq]; simp only [Matrix.mul_assoc]

theorem evenZ_sz (j : Fin n) : evenZ n * sz j * evenZ n = sz j := by
  unfold sz
  rw [evenZ_site]
  congr 1
  funext a b
  rw [pz]
  by_cases h : a = b
  · subst h
    linear_combination ((if a = a then (if a then -(1/2) else 1/2) else 0 : ℂ)) * evenS_sq j a
  · rw [ite_eq_right h]; ring

theorem evenZ_sp (j : Fin n) : evenZ n * sp j * evenZ n = evenP j • sp j := by
  unfold sp
  rw [evenZ_site]
  ext σ τ
  rw [Matrix.smul_apply]
  unfold site
  split_ifs
  · unfold evenS evenP
    cases σ j <;> cases τ j <;> split_ifs <;> simp_all [pauliX, pauliY]
  · simp

theorem evenZ_sm (j : Fin n) : evenZ n * sm j * evenZ n = evenP j • sm j := by
  unfold sm
  rw [evenZ_site]
  ext σ τ
  rw [Matrix.smul_apply]
  unfold site
  split_ifs
  · unfold evenS evenP
    cases σ j <;> cases τ j <;> split_ifs <;> simp_all [pauliX, pauliY]
  · simp

theorem evenZ_num (n : ℕ) : evenZ n * num n * evenZ n = num n := by
  unfold num
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => evenZ_sz j)

theorem evenP_cases (j : Fin n) : evenP j = 1 ∨ evenP j = -1 := by
  unfold evenP; split_ifs <;> simp

/-- Conjugation of H_{j,k}(φ): it becomes -H_{j,k}(φ + ψ) at -Δ if e^{iψ} is minus the product of the signs of the two sites. -/
theorem evenZ_bond (Δ φ ψ : ℝ) (j k : Fin n) (h : Complex.exp (Complex.I * ψ) = -(evenP j * evenP k)) :
    evenZ n * bond Δ φ j k * evenZ n = -bond (-Δ) (φ + ψ) j k := by
  have hs : evenP j * evenP k * (evenP j * evenP k) = 1 := by
    rcases evenP_cases j with h1 | h1 <;> rcases evenP_cases k with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have h' : Complex.exp (-(Complex.I * ψ)) = -(evenP j * evenP k) := by
    rw [Complex.exp_neg, h]
    exact inv_eq_of_mul_eq_one_left (by linear_combination hs)
  have a1 : evenZ n * (sp j * sm k) * evenZ n = (evenP j * evenP k) • (sp j * sm k) := by
    rw [evenZ_mul, evenZ_sp, evenZ_sm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have a2 : evenZ n * (sm j * sp k) * evenZ n = (evenP j * evenP k) • (sm j * sp k) := by
    rw [evenZ_mul, evenZ_sp, evenZ_sm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have a3 : evenZ n * (sz j * sz k) * evenZ n = sz j * sz k := by rw [evenZ_mul, evenZ_sz, evenZ_sz]
  have a4 : evenZ n * (1 : Matrix (Conf n) (Conf n) ℂ) * evenZ n = 1 := by rw [Matrix.mul_one, evenZ_sq]
  have e1 : Complex.exp (-(Complex.I * ((φ + ψ : ℝ) : ℂ))) = Complex.exp (-(Complex.I * φ)) * -(evenP j * evenP k) := by
    rw [← h', ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * ((φ + ψ : ℝ) : ℂ)) = Complex.exp (Complex.I * φ) * -(evenP j * evenP k) := by
    rw [← h, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold bond
  rw [e1, e2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, a1, a2, a3, a4]
  push_cast
  module

theorem evenP_succ (j : Fin n) : evenP j.castSucc * evenP j.succ = -1 := by
  unfold evenP
  rw [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

/-- e^{iπL} is minus the product of the signs of the sites L = n+2 and 1. -/
theorem evenP_last (n : ℕ) : Complex.exp (Complex.I * ((π * (n+2 : ℕ) : ℝ) : ℂ)) =
    -(evenP (Fin.last (n+1)) * evenP (0 : Fin (n+2))) := by
  have e : Complex.exp (Complex.I * ((π * (n+2 : ℕ) : ℝ) : ℂ)) = (-1) ^ (n+2) := by
    rw [show Complex.I * ((π * (n+2 : ℕ) : ℝ) : ℂ) = ((n+2 : ℕ) : ℂ) * (π * Complex.I) by push_cast; ring, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
  rw [e]
  unfold evenP
  rw [Fin.val_last, Fin.val_zero]
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left (by obtain ⟨m, hm⟩ := h; omega), ite_eq_right (by norm_num), Even.neg_one_pow (h.add (by decide))]
    norm_num
  · rw [ite_eq_right (by obtain ⟨m, hm⟩ := h; omega), ite_eq_right (by norm_num), Odd.neg_one_pow (h.add_even (by decide))]
    norm_num

/-- **The transformed parameters (01_statement.tex)**: conjugation by ∏_{2|j} σ_j^z changes 𝐇 to -𝐇 with (Δ, φ, J) replaced by
(-Δ, φ + πL, -J) and h, h_± unchanged, so that g_± = h_±/J is replaced by -g_±; here L = n+2. -/
theorem evenZ_bH {J : ℝ} (hJ : J ≠ 0) (h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    evenZ (n+2) * bH J h hL hR Δ φ per n * evenZ (n+2) = -bH (-J) h hL hR (-Δ) (φ + π * (n+2 : ℕ)) per n := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have b1 : ∀ j : Fin (n+1), evenZ (n+2) * bond Δ 0 j.castSucc j.succ * evenZ (n+2) =
      -bond (-Δ) 0 j.castSucc j.succ := fun j => by
    have := evenZ_bond Δ 0 0 j.castSucc j.succ (by rw [evenP_succ]; simp)
    rwa [add_zero] at this
  have b2 := evenZ_bond Δ φ (π * (n+2 : ℕ)) (Fin.last (n+1)) 0 (evenP_last n)
  have b3 : evenZ (n+2) * (∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ) * evenZ (n+2) =
      -∑ j : Fin (n+1), bond (-Δ) 0 j.castSucc j.succ := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => b1 j
  unfold bH physH
  cases per
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, b3, evenZ_sz, evenZ_num]
    push_cast
    rw [show (-2 / (-(J:ℂ))) = -(-2 / J) by field_simp]
    module
  · simp only [↓reduceIte, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, b3, b2, evenZ_num]
    push_cast
    rw [show (-2 / (-(J:ℂ))) = -(-2 / J) by field_simp]
    module

/-- The partition function (1.2) at (Δ, b, z) equals the one at the transformed parameters (-Δ, -b, z), with J, φ replaced by
-J, φ + πL and h, h_± unchanged; here L = n+2. -/
theorem Zp_reflect {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) :
    Zp J h hL hR φ per Δ b z n = Zp (-J) h hL hR (φ + π * (n+2 : ℕ)) per (-Δ) (-b) z n := by
  have hu : (evenZ (n+2))⁻¹ = evenZ (n+2) := Matrix.inv_eq_right_inv (evenZ_sq _)
  have hU : IsUnit (evenZ (n+2)) := IsUnit.of_mul_eq_one _ (evenZ_sq _)
  have e : evenZ (n+2) * ((-b : ℂ) • bH J h hL hR Δ φ per n + (z : ℂ) • num (n+2)) * (evenZ (n+2))⁻¹ =
      (-((-b : ℝ) : ℂ)) • bH (-J) h hL hR (-Δ) (φ + π * (n+2 : ℕ)) per n + (z : ℂ) • num (n+2) := by
    rw [hu, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, evenZ_bH hJ,
      evenZ_num]
    push_cast
    module
  unfold Zp
  rw [← e, Matrix.exp_conj _ _ hU, Matrix.trace_mul_cycle, hu, evenZ_sq, Matrix.one_mul]

/-- For Δ = cos πα the partition function (1.2) at (α, b, z) equals the one at the transformed parameters (1-α, -b, z). -/
theorem Zp_angle {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool) (α b z : ℝ) (n : ℕ) :
    Zp J h hL hR φ per (Real.cos (π * α)) b z n =
      Zp (-J) h hL hR (φ + π * (n+2 : ℕ)) per (Real.cos (π * (1-α))) (-b) z n := by
  rw [Zp_reflect hJ, show π * (1-α) = π - π * α by ring, Real.cos_pi_sub]

end XXZ.AnnalsGibbs.TBA.Chain

/-! ### The edge term of (3.16) -/

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Raw Asg Smooth Seg
open scoped LogQuad

variable {α : ℝ}

theorem Th_edge {σ d : ℝ} (hs : σ * σ = 1) (h0 : 0 ≤ d) (h1 : d < 1) (x : ℝ) :
    HasDerivAt (fun y => Th x (y - σ * π * d)) (π * (σ * KK d x)) 0 := by
  have hσ : |σ| = 1 := by rcases mul_self_eq_one_iff.1 hs with e | e <;> rw [e] <;> norm_num
  have e1 : (0:ℝ) - σ * π * d = π * (-(σ * d)) := by ring
  have b1 : |(0:ℝ) - σ * π * d| < π := by
    rw [e1, abs_mul, abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg h0, abs_of_pos Real.pi_pos]
    exact mul_lt_of_lt_one_right Real.pi_pos h1
  have b2 : KK (-(σ * d)) x = -(σ * KK d x) := by
    rw [Plane.KK_odd]
    rcases mul_self_eq_one_iff.1 hs with e | e <;> rw [e]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Plane.KK_odd]
  have b3 := (Th_deriv (den_pos' b1 x)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).sub_const (σ * π * d))
  refine b3.congr_deriv ?_
  rw [e1, Th'_KK, b2]
  ring

/-- (3.16), the edge term for 0 ≤ Δ < 1: for D = D_j and H_D^edge = log|𝗌(u_D)| the derivative π⁻¹ ∂_y H_D^edge at y = 0 is the
signed kernel σ_j K_{d_j}(x), whose transform is the term σ_j S_{d_j} of (4.28). -/
theorem edge_kernel {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    HasDerivAt (fun y => edgeH α ((row α j).u + (row α j).v) (wP α j (x, y)))
      (π * ((row α j).σ * KK (row α j).d x)) 0 := by
  have hI := h.inv j h2
  have b1 : (row α j).d < 1 := by
    have a1 := A_anti h h1 h2
    have a2 : (row α 1).A = 1 - α := rfl
    have a3 : (row α j).d = (row α j).A - (row α j).c := rfl
    have a4 := hI.c_pos
    have a5 := h.pos
    linarith
  rw [funext fun y => edgeH_D α j x y]
  exact Th_edge (sg_sq α j) hI.d_nonneg b1 x

/-- (3.16) for the closed forms (4.28): X_{D_j}(x) = f_{D_j}(x) + π⁻¹ ∂_y H_D^edge at y = 0. -/
theorem XDf_normal {J : ℕ} (h : Adm α J) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (H : ℕ → ℝ → ℝ) (x : ℝ) :
    XDf α H j x = fDf α H j x + π⁻¹ * deriv (fun y => edgeH α ((row α j).u + (row α j).v) (wP α j (x, y))) 0 := by
  rw [(edge_kernel h h1 h2 x).deriv, inv_mul_cancel_left₀ Real.pi_ne_zero]
  rfl

/-! ### Definition 1.1 and Theorem A for 1/2 < α < 1 -/

/-- The number of rows of the table used at α: the table of α for α ≤ 1/2 and the table of 1 - α for α > 1/2. -/
def rowsR (α : ℝ) : ℕ∞ := if α ≤ 1/2 then len α else len (1-α)

/-- The densities ρ_j of Definition 1.1 at (α, b, z): those of the solution of (4.22) at (α, b, z) for α ≤ 1/2, and at the
transformed parameters (1-α, -b, z) for α > 1/2. -/
def rhoR (α b z : ℝ) : ℕ → ℝ → ℝ := if α ≤ 1/2 then rhoE (len α) α b z else rhoE (len (1-α)) (1-α) (-b) z

/-- The density ρ_- of the second species of the terminal row at (α, b, z), with the same rule. -/
def tauR (α b z : ℝ) : ℝ → ℝ := if α ≤ 1/2 then tauE (len α) α b z else tauE (len (1-α)) (1-α) (-b) z

/-- The right side of (1.6) at (α, b, z) for 0 < α < 1, with the lengths, angles and densities of Definition 1.1. -/
def targetE (α b z : ℝ) : Measure (ℝ × Circ) := targetR α (rowsR α) (rhoR α b z) (tauR α b z)

/-- For α ≤ 1/2 it is the string measure of the table of α with the equilibrium densities at (b, z). -/
theorem targetE_small (h : α ≤ 1/2) (b z : ℝ) :
    targetE α b z = Plane.target α (len α) (rhoE (len α) α b z) (tauE (len α) α b z) := by
  unfold targetE rowsR rhoR tauR
  simp only [ite_eq_left h]
  exact targetR_small h

/-- **Definition 1.1, last sentence**: for α > 1/2 the measure (1.6) has the lengths and angles of Definition 1.1 at α and the
densities of the solution of (4.22) at 1 - α with the transformed parameters (-b, z). -/
theorem targetE_large (h : 1/2 < α) (b z : ℝ) : targetE α b z =
    targetR α (len (1-α)) (rhoE (len (1-α)) (1-α) (-b) z) (tauE (len (1-α)) (1-α) (-b) z) := by
  unfold targetE rowsR rhoR tauR
  simp only [ite_eq_right (not_le.2 h)]

/-- For α > 1/2 the string measure at (α, b, z) is the translate by iπ of the string measure at (1-α, -b, z). -/
theorem targetE_reflect (h : 1/2 < α) (b z : ℝ) : targetE α b z =
    (targetE (1-α) (-b) z).map fun p => (p.1, p.2 + ((π:ℝ) : Circ)) := by
  rw [targetE_large h, targetE_small (by linarith), targetR_large h]

/-- For α ≤ 1/2 the string measure with the equilibrium densities has the mass Σ_j u_j ∫ρ_j = ν(b, z). -/
theorem target_nuE {N : ℕ∞} (hL : IsLen α N) (b z : ℝ) :
    (Plane.target α N (rhoE N α b z) (tauE N α b z)).real univ = nuE N α b z := by
  cases N with
  | top => exact target_real hL (eqComp hL b z)
  | coe J => exact targetJ_real hL.complete (eqComp hL b z)

/-- For 1/2 < α < 1 the mass Σ_j u_j ∫ρ_j is the particle number of the solution of (4.22) at (1-α, -b, z). -/
theorem targetE_real (h : 1/2 < α) (h1 : α < 1) (b z : ℝ) :
    (targetE α b z).real univ = nuE (len (1-α)) (1-α) (-b) z := by
  have hm : Measurable fun p : ℝ × Circ => (p.1, p.2 + ((π:ℝ) : Circ)) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  rw [targetE_reflect h, targetE_small (by linarith), measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    ← measureReal_def]
  exact target_nuE (isLen_len (by linarith) (by linarith)) (-b) z

/-- The bare energy (7.1) of the root w + iπ at α is minus the bare energy of the root w at 1 - α. -/
theorem bare_reflect (α : ℝ) (w : ℂ) : bare phiH (Real.sin (π * α)) (π * α) (w + (π : ℝ) * Complex.I) =
    -bare phiH (Real.sin (π * (1-α))) (π * (1-α)) w := by
  have hs : Real.sin (π * (1-α)) = Real.sin (π * α) := by
    rw [show π * (1-α) = π - π * α by ring, Real.sin_pi_sub]
  have hp : ∀ v : ℂ, logDeriv phiH (v + 2 * π * Complex.I) = logDeriv phiH v := fun v => by
    rw [dlog_H, dlog_H, show (v + 2 * π * Complex.I) / 2 = v / 2 + π * Complex.I by ring, Complex.cosh_add, Complex.sinh_add,
      Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]
    simp [neg_div_neg_eq]
  unfold bare
  rw [hs, show w + (π:ℝ) * Complex.I + ((π * α : ℝ):ℂ) * Complex.I =
      (w - ((π * (1-α) : ℝ):ℂ) * Complex.I) + 2 * π * Complex.I by push_cast; ring, hp,
    show w + (π:ℝ) * Complex.I - ((π * α : ℝ):ℂ) * Complex.I = w + ((π * (1-α) : ℝ):ℂ) * Complex.I by push_cast; ring]
  ring

section Conv
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}

/-- **Definition 1.1 for α > 1/2, convergence of the roots**: if at the transformed parameters (1-α, -b, z) the normalized
counting measures of the roots w converge weakly in probability to the string measure (1.6), then those of the points w + iπ
converge in the same sense to the string measure at (α, b, z). -/
theorem strings_equilibrium (h : 1/2 < α) (b z : ℝ) (M : ℕ → ℕ) (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE (1-α) (-b) z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (M L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  rw [targetE_small (by linarith)] at hc
  rw [targetE_large h]
  exact strings_large P h M r hc f hε

variable {P}

/-- **Definition 1.1 for 1/2 < α < 1, strings**: if at the transformed parameters (1-α, -b, z) the normalized counting measures
of the roots w converge weakly in probability to the string measure (1.6), then the points w + iπ form strings with the lengths
and angles of Definition 1.1 at α, and their centre measures have the densities of Definition 1.1 at (α, b, z). -/
theorem assigned_equilibrium (e : Ends) (h : 1/2 < α) (h1 : α < 1) (b z : ℝ) {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    (hc : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE (1-α) (-b) z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) :
    Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (halfR e) fun L ω i => posP (shiftP (r L ω i)) := by
  have hL := isLen_len (α := 1-α) (by linarith) (by linarith)
  have e1 : rowsR α = len (1-α) := ite_eq_right (not_le.2 h)
  have e2 : rhoR α b z = rhoE (len (1-α)) (1-α) (-b) z := ite_eq_right (not_le.2 h)
  have e3 : tauR α b z = tauE (len (1-α)) (1-α) (-b) z := ite_eq_right (not_le.2 h)
  rw [targetE_small (by linarith)] at hc
  rw [e1, e2, e3]
  exact assigned_large e h (Dn_of_competitor hL (eqComp hL (-b) z)) hc

end Conv

section ThmA
variable {J : ℕ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- **Theorem A at irrational angles 1/2 < α < 1, from (3.15)**: under the hypotheses of `thmA_irrational` for the roots w at the
transformed parameters (1-α, -b, z), the string measure (1.6) at (α, b, z) has the mass ν, the normalized counting measures of
the points w + iπ converge to it weakly in probability on the cylinder with its two ends, and these points form strings with the
lengths, angles and densities of Definition 1.1 at (α, b, z). -/
theorem thmA_irrational_large (h : 1/2 < α) (h1 : α < 1) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row (1-α) j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ (1-α) I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α))) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (halfR e) fun L ω i => posP (shiftP (r L ω i)) := by
  have h2 : 0 < 1 - α := by linarith
  have h3 : 1 - α ≤ 1/2 := by linarith
  have hi' : Irrational (1-α) := by simpa using hi.natCast_sub 1
  have hL : len (1-α) = ⊤ := (len_eq_top_iff h2 h3).2 hi'
  have hc := (thmA_irrational P h2 h3 hi' hz hd hI hI0 hId e r hr hν h315).2.2.2
  have e1 : Plane.target (1-α) ⊤ (rhoE ⊤ (1-α) (-b) z) (tauE ⊤ (1-α) (-b) z) = targetE (1-α) (-b) z := by
    rw [targetE_small h3, hL]
  rw [e1] at hc
  refine ⟨?_, fun f ε hε => strings_equilibrium P h b z _ r hc f hε, assigned_equilibrium e h h1 b z hc⟩
  rw [targetE_real h h1, hL]
  exact nuE_field (inf_of_irrational h2 h3 hi') (-b) hz hd

/-- **Theorem A at rational angles 1/2 < α < 1, from (3.15) and (5.23)**: under the hypotheses of `thmA_rational` for the roots
w at the transformed parameters (1-α, -b, z) the conclusions of `thmA_irrational_large` hold, both terminal species included. -/
theorem thmA_rational_large (h : 1/2 < α) (h1 : α < 1) (hJ : Complete (1-α) J) {b z ν : ℝ}
    (hd : HasDerivAt (fun z => Pr (1-α) (-b) z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row (1-α) j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x,
      HasDerivAt (I j x) (π * XDf (1-α) (fun i => (hole (1-α) (-b) z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J (1-α) I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*(1-α) : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*(1-α)))
    (h523 : LimitDp (1-α) (π * (row (1-α) J).c) (calP ((row (1-α) J).u + (row (1-α) J).v : ℕ) (I J) fun x =>
      TE (1-α) (-b) z J x - rhoE J (1-α) (-b) z J x - tauE J (1-α) (-b) z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (targetE α b z).real univ = ν ∧
    (∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ shiftP ∘ r L ω)) -
        ∫ q, f (zeta q) ∂((targetE α b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0)) ∧
    Assigned P e.r volume (fun i : Sp (rowsR α) => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ))
      (fun i => spd (rhoR α b z) (tauR α b z) i.1) (halfR e) fun L ω i => posP (shiftP (r L ω i)) := by
  have hL := hJ.isLen
  have hc := (thmA_rational P hJ hd hI hI0 hId e r hr hν h315 h523).2.2.2
  have e1 : Plane.target (1-α) J (rhoE J (1-α) (-b) z) (tauE J (1-α) (-b) z) = targetE (1-α) (-b) z := by
    rw [targetE_small hL.le_half, ← hL.eq_len]
  rw [e1] at hc
  refine ⟨?_, fun f ε hε => strings_equilibrium P h b z _ r hc f hε, assigned_equilibrium e h h1 b z hc⟩
  rw [targetE_real h h1, ← hL.eq_len]
  linarith [(hasDerivAt_Pr_z hL (-b) z).unique hd]

end ThmA

end XXZ.AnnalsGibbs.TBA.Ang

#print axioms XXZ.AnnalsGibbs.TBA.Plane.lemma_4_5_compact
#print axioms XXZ.AnnalsGibbs.TBA.Plane.ft_KK_mul
#print axioms XXZ.AnnalsGibbs.TBA.Plane.hasDerivAt_hP
#print axioms XXZ.AnnalsGibbs.TBA.Plane.KPt_transpose
#print axioms XXZ.AnnalsGibbs.TBA.Plane.hole_ordinary
#print axioms XXZ.AnnalsGibbs.TBA.Plane.hole_terminal
#print axioms XXZ.AnnalsGibbs.TBA.Plane.hole_equal_iff
#print axioms XXZ.AnnalsGibbs.TBA.Plane.one_add_exp_lP0
#print axioms XXZ.AnnalsGibbs.TBA.Plane.exp_lP0_terminal
#print axioms XXZ.AnnalsGibbs.TBA.Raw.cond_easyPlane
#print axioms XXZ.AnnalsGibbs.TBA.Raw.cond_easyAxis
#print axioms XXZ.AnnalsGibbs.TBA.Raw.cond_isotropic
#print axioms XXZ.AnnalsGibbs.TBA.Chain.evenZ_bH
#print axioms XXZ.AnnalsGibbs.TBA.Chain.Zp_reflect
#print axioms XXZ.AnnalsGibbs.TBA.Chain.Zp_angle
#print axioms XXZ.AnnalsGibbs.TBA.Ang.edge_kernel
#print axioms XXZ.AnnalsGibbs.TBA.Ang.XDf_normal
#print axioms XXZ.AnnalsGibbs.TBA.Ang.targetE_large
#print axioms XXZ.AnnalsGibbs.TBA.Ang.targetE_reflect
#print axioms XXZ.AnnalsGibbs.TBA.Ang.targetE_real
#print axioms XXZ.AnnalsGibbs.TBA.Ang.bare_reflect
#print axioms XXZ.AnnalsGibbs.TBA.Ang.strings_equilibrium
#print axioms XXZ.AnnalsGibbs.TBA.Ang.assigned_equilibrium
#print axioms XXZ.AnnalsGibbs.TBA.Ang.thmA_irrational_large
#print axioms XXZ.AnnalsGibbs.TBA.Ang.thmA_rational_large
end
