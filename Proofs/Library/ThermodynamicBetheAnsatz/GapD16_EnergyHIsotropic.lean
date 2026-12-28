import AnnalsGibbs.ClaudeTBAGapD15
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The energy of a regular solution from the Hamiltonian (02_spectrum.tex, l. 35-53; 14_limits.tex, l. 78-87).

Section 2 expresses 𝐇 by the transfer matrix: 𝐇 = -[1]τ(0)⁻¹τ'(0)/r plus LΔ for periodic chains and LΔ - 1/(2Δ) for open ends,
and τ(u) = (-1)^L(2iu - 4u²𝐇 + O(u³)) for open ends at Δ = 0.  The same expressions for the vacuum eigenvalue τ_vac = a + d are
computed here from the coefficients of (eq:TQ).  They give 0 for periodic chains and g_- + g_+ for open ends.  So an eigenvalue
of 𝐇 with a regular solution of (eq:TQ) is this vacuum term plus the sum of (7.1) over the lifted roots with the weight 1/r.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set Asymptotics
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Lim
open Raw

/-- The constant in the relation between 𝐇 and the transfer matrix: LΔ for periodic chains, LΔ - 1/(2Δ) for open ends. -/
def Ends.shift (L : ℕ) (Δ : ℝ) : Ends → ℂ
  | per _ _ => L * Δ
  | op _ _ => L * Δ - 1 / (2 * Δ)

/-- The vacuum term: 0 for periodic chains and g_- + g_+ for open ends. -/
def Ends.vac : Ends → ℝ
  | per _ _ => 0
  | op gm gp => gm + gp

/-- An open chain. -/
def Ends.IsOp : Ends → Prop
  | per _ _ => False
  | op _ _ => True

/-- **The relation between the eigenvalue E of 𝐇 and the eigenvalue τ(u) of the transfer matrix** (02_spectrum.tex, l. 35-43):
E = -[1]τ'(0)/(rτ(0)) plus the constant if τ(0) ≠ 0, and τ(u) = (-1)^L(2iu - 4u²E) + O(u³) for open ends at Δ = 0. -/
def Ends.Hamilton (s : ℂ → ℂ) (η : ℂ) (L : ℕ) (Δ : ℝ) (e : Ends) (τ : ℂ → ℂ) (E : ℂ) : Prop :=
  (¬(e.IsOp ∧ Δ = 0) → τ 0 ≠ 0 ∧ DifferentiableAt ℂ τ 0 ∧ E = -(s η * logDeriv τ 0) / e.r + e.shift L Δ) ∧
    (e.IsOp ∧ Δ = 0 → (fun u => τ u - (-1) ^ L * (2 * Complex.I * u - 4 * u ^ 2 * E)) =O[𝓝 0] fun u : ℂ => u ^ 3)

section General
variable {s c : ℂ → ℂ} {η : ℂ} {L : ℕ}

/-- The expansion of τ/τ_vac at u = 0 if τ(0) and a(0) are not zero. -/
theorem ratio_regular {a d q τ : ℂ → ℂ} (ha : DifferentiableAt ℂ a 0) (ha0 : a 0 ≠ 0) (hq0 : q 0 = 0) (hq : HasDerivAt q 0 0)
    (hd : ∀ᶠ u in 𝓝[≠] (0:ℂ), a u ≠ 0 ∧ d u = a u * q u) (hτ : DifferentiableAt ℂ τ 0) (hτ0 : τ 0 ≠ 0) :
    (fun u => τ u / (a u + d u) - τ 0 / a 0 * (1 + (logDeriv τ 0 - logDeriv a 0) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u := by
  have h1 : HasDerivAt (fun u => a u * (1 + q u)) (deriv a 0) 0 := by
    have h := ha.hasDerivAt.mul (hq.const_add 1)
    rw [hq0, add_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have h2 : a 0 * (1 + q 0) ≠ 0 := by rw [hq0, add_zero, mul_one]; exact ha0
  have h3 := (hasDerivAt_iff_isLittleO.1 (hτ.hasDerivAt.div h1 h2)).mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  refine (h3.congr' ?_ (Eventually.of_forall fun u => sub_zero u))
  filter_upwards [hd] with u hu
  change τ u / (a u * (1 + q u)) - τ 0 / (a 0 * (1 + q 0)) - (u - 0) • _ = _
  rw [show a u + d u = a u * (1 + q u) by rw [hu.2]; ring, hq0, add_zero, mul_one, sub_zero, smul_eq_mul, logDeriv_apply,
    logDeriv_apply]
  field_simp
  ring

/-- The logarithmic derivative of f₁f₂f₃/f₄. -/
theorem logDeriv_four {f₁ f₂ f₃ f₄ : ℂ → ℂ} {x : ℂ} (d1 : DifferentiableAt ℂ f₁ x) (d2 : DifferentiableAt ℂ f₂ x)
    (d3 : DifferentiableAt ℂ f₃ x) (d4 : DifferentiableAt ℂ f₄ x) (n1 : f₁ x ≠ 0) (n2 : f₂ x ≠ 0) (n3 : f₃ x ≠ 0)
    (n4 : f₄ x ≠ 0) :
    DifferentiableAt ℂ (fun u => f₁ u * f₂ u * f₃ u / f₄ u) x ∧ f₁ x * f₂ x * f₃ x / f₄ x ≠ 0 ∧
      logDeriv (fun u => f₁ u * f₂ u * f₃ u / f₄ u) x = logDeriv f₁ x + logDeriv f₂ x + logDeriv f₃ x - logDeriv f₄ x := by
  refine ⟨((d1.fun_mul d2).fun_mul d3).fun_div d4 n4, div_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) n4, ?_⟩
  rw [logDeriv_fun_div (f := fun u => f₁ u * f₂ u * f₃ u) x (mul_ne_zero (mul_ne_zero n1 n2) n3) n4
      ((d1.fun_mul d2).fun_mul d3) d4,
    logDeriv_fun_mul (f := fun u => f₁ u * f₂ u) x (mul_ne_zero n1 n2) n3 (d1.fun_mul d2) d3, logDeriv_fun_mul x n1 n2 d1 d2]

/-- B(0) = 1 and B'(0) = -2(g_- + g_+)/[1]. -/
theorem BEnd_expand (hs : HasDerivAt s 1 0) (hc : HasDerivAt c 0 0) (hs0 : s 0 = 0) (hc0 : c 0 = 1) (gm gp : ℝ) :
    BEnd s c η gm gp 0 = 1 ∧ HasDerivAt (BEnd s c η gm gp) (-(2 * (gm + gp) / s η)) 0 := by
  have b1 : ∀ g : ℝ, HasDerivAt (bEnd s c η g) (-(2 * g / s η)) 0 := fun g => by
    have k := hc.sub ((hs.const_mul (2 * (g:ℂ))).div_const (s η))
    rw [zero_sub, mul_one] at k
    exact k
  have b0 : ∀ g : ℝ, bEnd s c η g 0 = 1 := fun g => by simp [bEnd, hs0, hc0]
  refine ⟨by unfold BEnd; rw [b0, b0, one_mul], ?_⟩
  have k : HasDerivAt (fun v => bEnd s c η gm v * bEnd s c η gp v) _ 0 := (b1 gm).fun_mul (b1 gp)
  rw [b0, b0] at k
  exact k.congr_deriv (by ring)

/-- **The vacuum eigenvalue** (02_spectrum.tex, l. 35-41; 14_limits.tex, l. 86-87).  The relation between 𝐇 and the transfer
matrix gives the vacuum term 0 for periodic chains and g_- + g_+ for open ends. -/
theorem Ends.vac_eq (e : Ends) (hs : ∀ v, HasDerivAt s (c v) v) (hc : HasDerivAt c 0 0) (hs0 : s 0 = 0) (hc0 : c 0 = 1)
    (hη : s η ≠ 0) {Δ : ℝ} (hΔ : c η = Δ) (h2 : s (2*η) = 2 * s η * c η) (h3 : c (2*η) = 2 * c η ^ 2 - 1)
    (h : ¬(e.IsOp ∧ Δ = 0)) :
    DifferentiableAt ℂ (e.a s c η L) 0 ∧ e.a s c η L 0 ≠ 0 ∧
      (e.vac : ℂ) = -(s η * logDeriv (e.a s c η L) 0) / e.r + e.shift L Δ := by
  have k1 : HasDerivAt (fun u : ℂ => s (u + η)) (c η) 0 := by
    have k := (hs (0 + η)).comp_add_const (0:ℂ) η
    rwa [zero_add] at k
  have k1' : s (0 + η) ≠ 0 := by rwa [zero_add]
  have l1 : ∀ m : ℕ, logDeriv (fun u : ℂ => s (u + η) ^ m) 0 = m * (c η / s η) := fun m => by
    rw [logDeriv_apply, (k1.fun_pow m).deriv, zero_add]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  cases e with
  | per tw ht =>
    refine ⟨k1.differentiableAt.fun_pow L, pow_ne_zero L k1', ?_⟩
    change ((0:ℝ):ℂ) = -(s η * logDeriv (fun u : ℂ => s (u + η) ^ L) 0) / ((1:ℕ):ℂ) + L * Δ
    rw [l1, hΔ]
    push_cast
    field_simp
    ring
  | op gm gp =>
    have hΔ0 : (Δ:ℂ) ≠ 0 := by
      intro h4
      exact h ⟨trivial, by exact_mod_cast h4⟩
    have k2 : ∀ b : ℂ, HasDerivAt (fun u : ℂ => s (2*u + b)) (2 * c b) 0 := fun b => by
      have k : HasDerivAt (fun u : ℂ => 2*u + b) (2*1) 0 := ((hasDerivAt_id (0:ℂ)).const_mul 2).add_const b
      have k' : HasDerivAt s (c b) (2*0 + b) := by have := hs b; rwa [mul_zero, zero_add]
      have k'' := k'.comp (0:ℂ) k
      rw [mul_one, mul_comm] at k''
      exact k''
    obtain ⟨B0, B1⟩ := BEnd_expand (η := η) (by simpa [hc0] using hs 0) hc hs0 hc0 gm gp
    have n2 : s (2*0 + 2*η) ≠ 0 := by
      rw [mul_zero, zero_add, h2, hΔ]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hη) hΔ0
    have n1 : s (2*0 + η) ≠ 0 := by rwa [mul_zero, zero_add]
    have nB : BEnd s c η gm gp 0 ≠ 0 := by rw [B0]; exact one_ne_zero
    obtain ⟨r1, r2, r3⟩ := logDeriv_four (k2 (2*η)).differentiableAt B1.differentiableAt (k1.differentiableAt.fun_pow (2*L))
      (k2 η).differentiableAt n2 nB (pow_ne_zero (2*L) k1') n1
    refine ⟨r1, r2, ?_⟩
    have e2 : logDeriv (fun u : ℂ => s (2*u + 2*η)) 0 = 2 * c (2*η) / s (2*η) := by
      rw [logDeriv_apply, (k2 (2*η)).deriv, mul_zero, zero_add]
    have e3 : logDeriv (fun u : ℂ => s (2*u + η)) 0 = 2 * c η / s η := by
      rw [logDeriv_apply, (k2 η).deriv, mul_zero, zero_add]
    have e4 : logDeriv (BEnd s c η gm gp) 0 = -(2 * (gm + gp) / s η) := by rw [logDeriv_apply, B1.deriv, B0, div_one]
    rw [e2, e3, l1] at r3
    have r4 : logDeriv ((op gm gp).a s c η L) 0 =
        2 * c (2*η) / s (2*η) + -(2 * (gm + gp) / s η) + ((2*L : ℕ) : ℂ) * (c η / s η) - 2 * c η / s η := by
      rw [← e4]; exact r3
    change ((gm + gp : ℝ) : ℂ) = -(s η * _) / ((2:ℕ):ℂ) + (L * Δ - 1 / (2 * Δ))
    rw [r4, h3, h2, hΔ]
    push_cast
    field_simp
    ring

/-- **The expansion of τ/τ_vac at u = 0** if the relation between 𝐇 and the transfer matrix has the first form. -/
theorem Ends.expand (e : Ends) (hs : ∀ v, HasDerivAt s (c v) v) (hc : HasDerivAt c 0 0) (hcd : Differentiable ℂ c)
    (hs0 : s 0 = 0) (hc0 : c 0 = 1) (hη : s η ≠ 0) {Δ : ℝ} (hΔ : c η = Δ) (h2 : s (2*η) = 2 * s η * c η)
    (h3 : c (2*η) = 2 * c η ^ 2 - 1) (h4 : s (2*η) ≠ 0 ∨ ∀ u, s (u + 2*η) = -s u) (h : ¬(e.IsOp ∧ Δ = 0)) (hL : 2 ≤ L)
    {τ : ℂ → ℂ} {E : ℂ} (hE : e.Hamilton s η L Δ τ E) :
    (fun u => τ u / (e.a s c η L u + e.d s c η L u) - τ 0 / e.a s c η L 0 * (1 - e.r / s η * (E - e.vac) * u)) =o[𝓝[≠] (0:ℂ)]
      fun u => u := by
  have hsd : Differentiable ℂ s := fun v => (hs v).differentiableAt
  obtain ⟨a1, a2, a3⟩ := e.vac_eq (L := L) hs hc hs0 hc0 hη hΔ h2 h3 h
  obtain ⟨t1, t2, t3⟩ := hE.1 h
  obtain ⟨q, q0, q1, q2⟩ := e.flat hsd hcd hs0 (by rw [hc0]; exact one_ne_zero) (by simpa [hc0] using hs 0) hη h4 hL
  refine (ratio_regular a1 a2 q0 q1 q2 t2 t1).congr_left fun u => ?_
  have hr : (e.r : ℂ) ≠ 0 := by cases e <;> simp [Ends.r]
  have h6 : (e.r : ℂ) / s η * (E - e.vac) = -(logDeriv τ 0 - logDeriv (e.a s c η L) 0) := by
    rw [t3, a3]
    field_simp
    ring
  rw [h6]
  ring

/-- If f(u) = ku + mu² + o(u²), then f(u)/(ku) extends to u = 0 with the value 1 and the derivative m/k. -/
theorem quot_ext {f : ℂ → ℂ} {k m : ℂ} (hk : k ≠ 0) (h : (fun u => f u - (k * u + m * u ^ 2)) =o[𝓝[≠] (0:ℂ)] fun u => u ^ 2) :
    HasDerivAt (fun u => if u = 0 then 1 else f u / (k * u)) (m / k) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := (h.tendsto_div_nhds_zero.const_mul k⁻¹).add_const (m/k)
  rw [mul_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  rw [slope_def_field, ite_eq_right hu0, ite_eq_left rfl, sub_zero]
  field_simp
  ring

/-- sinh 2u = 2u + O(u³). -/
theorem sinh_two : (fun u : ℂ => Complex.sinh (2*u) - 2*u) =O[𝓝 (0:ℂ)] fun u => u ^ 3 := by
  have t : ∀ b : ℂ, Tendsto (fun u : ℂ => b*u) (𝓝 0) (𝓝 0) := fun b => by
    have h := (tendsto_id (x := 𝓝 (0:ℂ))).const_mul b
    rw [mul_zero] at h
    exact h
  have h : ∀ b : ℂ, (fun u : ℂ => Complex.exp (b*u) - ∑ i ∈ Finset.range 3, (b*u) ^ i / (i.factorial : ℂ)) =O[𝓝 (0:ℂ)]
      fun u => u ^ 3 := fun b => by
    refine ((Complex.exp_sub_sum_range_isBigO_pow 3).comp_tendsto (t b)).trans ?_
    refine IsBigO.of_bound (‖b‖ ^ 3) (Eventually.of_forall fun u => ?_)
    simp [mul_pow]
  refine (((h 2).sub (h (-2))).const_mul_left (1/2)).congr_left fun u => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  rw [Complex.sinh, neg_mul]
  push_cast
  ring

end General

/-! ### Open ends at Δ = 0 -/

/-- **The expansion of τ/τ_vac at u = 0 for open ends at Δ = 0** (02_spectrum.tex, l. 43-53).  The common factor u of τ and τ_vac
drops out, and the vacuum term is again g_- + g_+. -/
theorem expand_free (gm gp : ℝ) {L : ℕ} (hL : 2 ≤ L) {η : ℂ} (hη : η = (π / 2 : ℝ) * Complex.I) {τ : ℂ → ℂ} {E : ℂ}
    (hE : (fun u => τ u - (-1) ^ L * (2 * Complex.I * u - 4 * u ^ 2 * E)) =O[𝓝 0] fun u : ℂ => u ^ 3) :
    (fun u => τ u / ((Ends.op gm gp).a Complex.sinh Complex.cosh η L u + (Ends.op gm gp).d Complex.sinh Complex.cosh η L u) -
      1 * (1 - (Ends.op gm gp).r / Complex.sinh η * (E - (Ends.op gm gp).vac) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hσ : ((-1:ℂ)) ^ L ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have s0 : Complex.sinh η = Complex.I := by
    rw [hη, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
  have c0 : Complex.cosh η = 0 := by rw [hη, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have s1 : ∀ v, Complex.sinh (v + η) = Complex.I * Complex.cosh v := fun v => by rw [Complex.sinh_add, s0, c0]; ring
  have s2 : ∀ v, Complex.sinh (v + 2*η) = -Complex.sinh v := fun v => by
    rw [show v + 2*η = (v + η) + η by ring, s1, Complex.cosh_add, s0, c0]
    linear_combination Complex.sinh v * Complex.I_mul_I
  obtain ⟨q, q0, q1, q2⟩ := (Ends.op gm gp).flat Complex.differentiable_sinh Complex.differentiable_cosh Complex.sinh_zero
    (by simp) (by simpa using Complex.hasDerivAt_sinh 0) (by rw [s0]; exact hI) (Or.inr s2) hL
  obtain ⟨B0, B1⟩ := BEnd_expand (s := Complex.sinh) (c := Complex.cosh) (η := η) (by simpa using Complex.hasDerivAt_sinh 0)
    (by simpa using Complex.hasDerivAt_cosh 0) Complex.sinh_zero Complex.cosh_zero gm gp
  -- the factor of a without zero
  have H1 : HasDerivAt (fun u : ℂ => BEnd Complex.sinh Complex.cosh η gm gp u * Complex.cosh u ^ (2*L) / Complex.cosh (2*u))
      (-(2 * (gm + gp) / Complex.I)) 0 := by
    have k1 : HasDerivAt (fun u : ℂ => Complex.cosh u ^ (2*L)) 0 0 := by
      have k := (Complex.hasDerivAt_cosh 0).fun_pow (2*L)
      rw [Complex.sinh_zero, mul_zero] at k
      exact k
    have k2 : HasDerivAt (fun u : ℂ => Complex.cosh (2*u)) 0 0 := by
      have k : HasDerivAt (fun u : ℂ => 2*u) (2*1) 0 := (hasDerivAt_id (0:ℂ)).const_mul 2
      have k' := k.ccosh
      rw [mul_zero, Complex.sinh_zero, zero_mul] at k'
      exact k'
    have k := (B1.fun_mul k1).fun_div k2 (by rw [mul_zero, Complex.cosh_zero]; exact one_ne_zero)
    refine k.congr_deriv ?_
    simp only [s0, B0, mul_zero, Complex.cosh_zero, one_pow, mul_one, add_zero, sub_zero, div_one]
  have ha : ∀ u, (Ends.op gm gp).a Complex.sinh Complex.cosh η L u = (-1) ^ L * Complex.I * Complex.sinh (2*u) *
      (BEnd Complex.sinh Complex.cosh η gm gp u * Complex.cosh u ^ (2*L) / Complex.cosh (2*u)) := fun u => by
    change Complex.sinh (2*u + 2*η) * BEnd Complex.sinh Complex.cosh η gm gp u * Complex.sinh (u + η) ^ (2*L) /
      Complex.sinh (2*u + η) = _
    rw [s2, s1, s1, mul_pow, pow_mul Complex.I, Complex.I_sq, neg_mul, neg_mul, neg_div, ← div_div, Complex.div_I]
    ring
  set H : ℂ → ℂ := fun u => BEnd Complex.sinh Complex.cosh η gm gp u * Complex.cosh u ^ (2*L) / Complex.cosh (2*u) with hH
  have H0 : H 0 = 1 := by simp only [hH, B0, mul_zero, Complex.cosh_zero, one_pow, mul_one, div_one]
  have o1 : (fun u : ℂ => u ^ 3) =o[𝓝[≠] (0:ℂ)] fun u => u ^ 2 := (isLittleO_pow_pow (by norm_num)).mono nhdsWithin_le_nhds
  -- the quotients τ/((-1)^L 2iu) and sinh 2u/(2u)
  have hT := quot_ext (f := τ) (k := (-1) ^ L * (2 * Complex.I)) (m := -((-1) ^ L * (4 * E)))
    (mul_ne_zero hσ (mul_ne_zero two_ne_zero hI)) (((hE.mono nhdsWithin_le_nhds).trans_isLittleO o1).congr_left fun u => by ring)
  have hS := quot_ext (f := fun u => Complex.sinh (2*u)) (k := 2) (m := 0) two_ne_zero
    (((sinh_two.mono nhdsWithin_le_nhds).trans_isLittleO o1).congr_left fun u => by ring)
  have hD := hS.fun_mul (H1.fun_mul (q1.const_add 1))
  have hF := hT.fun_div hD (by simp only [ite_true, q0, add_zero, mul_one, one_mul]; rw [H0]; exact one_ne_zero)
  have h3 := (hasDerivAt_iff_isLittleO.1 hF).mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  refine h3.congr' ?_ (Eventually.of_forall fun u => sub_zero u)
  filter_upwards [q2, self_mem_nhdsWithin, nhdsWithin_le_nhds ((q1.continuousAt.const_add 1).eventually_ne
    (show (1:ℂ) + q 0 ≠ 0 by rw [q0, add_zero]; exact one_ne_zero))] with u hu hu' h8
  have hu0 : u ≠ 0 := hu'
  have h5 := hu.1
  rw [ha] at h5
  have h6 : Complex.sinh (2*u) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h5)
  have h7 : H u ≠ 0 := right_ne_zero_of_mul h5
  have e1 : (Ends.op gm gp).a Complex.sinh Complex.cosh η L u + (Ends.op gm gp).d Complex.sinh Complex.cosh η L u =
      (-1) ^ L * Complex.I * Complex.sinh (2*u) * (H u * (1 + q u)) := by rw [hu.2, ha]; ring
  have e2 : τ u / ((-1) ^ L * (2 * Complex.I) * u) / (Complex.sinh (2*u) / (2*u) * (H u * (1 + q u))) =
      τ u / ((-1) ^ L * Complex.I * Complex.sinh (2*u) * (H u * (1 + q u))) := by field_simp
  have e3 : (Ends.op gm gp).r / Complex.sinh η * (E - (Ends.op gm gp).vac) = -(2 * Complex.I * (E - (gm + gp))) := by
    rw [s0]
    change ((2:ℕ):ℂ) / Complex.I * (E - ((gm + gp : ℝ) : ℂ)) = _
    rw [Complex.div_I]
    push_cast
    ring
  have e4 : -((-1) ^ L * (4 * E)) / ((-1) ^ L * (2 * Complex.I)) = 2 * Complex.I * E := by
    rw [div_eq_iff (mul_ne_zero hσ (mul_ne_zero two_ne_zero hI))]
    linear_combination (-4 * E * (-1) ^ L) * Complex.I_mul_I
  rw [e1, e3]
  simp only [ite_true, ite_eq_right hu0, H0, q0, add_zero, mul_one, one_mul, mul_zero, zero_mul, zero_add, sub_zero, one_pow,
    div_one, smul_eq_mul, e2, e4, Complex.div_I]
  ring

/-! ### The three cases -/

section Cases
variable (e : Ends) {L n : ℕ} {τ : ℂ → ℂ} {E : ℂ}

/-- **The energy of a regular solution at Δ = 1** (14_limits.tex, l. 78-91).  If E is the eigenvalue of 𝐇 that belongs to the
eigenvalue τ(u) of the transfer matrix, then E is the vacuum term, 0 for periodic chains and g_- + g_+ for open ends, plus
r⁻¹ Σ_i 𝓔(w_i), 𝓔(w) = 4/(1+w²), over the lifted roots, with the value zero at infinity. -/
theorem energy_H_isotropic (hL : 2 ≤ L) (r : Fin n → OnePoint ℂ) (hp : Qline r Complex.I ≠ 0) (hm : Qline r (-Complex.I) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qline r (2*u + Complex.I) =
      e.a id (fun _ => 1) Complex.I L u * Qline r (2*u - Complex.I) +
        e.d id (fun _ => 1) Complex.I L u * Qline r (2*u + 3*Complex.I))
    (hE : e.Hamilton id Complex.I L 1 τ E) :
    E = e.vac + (∑ i, (r i).elim 0 fun w => bare phiR 1 1 w) / e.r := by
  refine energy_TQ_isotropic e hL r hp hm TQ (e.expand (c := fun _ => 1) (fun v => hasDerivAt_id v) (hasDerivAt_const _ _)
    (differentiable_const _) rfl rfl Complex.I_ne_zero Complex.ofReal_one.symm ?_ (by norm_num)
    (Or.inl (mul_ne_zero two_ne_zero Complex.I_ne_zero)) (fun h => one_ne_zero h.2) hL hE)
  change 2 * Complex.I = 2 * Complex.I * 1
  rw [mul_one]

/-- **The energy of a regular solution for Δ > 1**, 𝓔(w) = 2 sinh²t/(cosh t - cos w), t = arcosh Δ, with the value zero at the
two ends of the cylinder. -/
theorem energy_H_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hL : 2 ≤ L) (r : Fin n → ℂ ⊕ Bool) {η : ℂ}
    (hη : η = Real.arcosh Δ * Complex.I) (hp : Qcirc r η ≠ 0) (hm : Qcirc r (-η) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qcirc r (2*u + η) = e.a Complex.sin Complex.cos η L u * Qcirc r (2*u - η) +
      e.d Complex.sin Complex.cos η L u * Qcirc r (2*u + 3*η))
    (hE : e.Hamilton Complex.sin η L Δ τ E) :
    E = e.vac + (∑ i, Sum.elim (fun w => bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) w) (fun _ => 0) (r i)) / e.r := by
  have hΔ0 : Δ ≠ 0 := by linarith
  have hc : Complex.cos η = Δ := by
    rw [hη, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh hΔ.le]
  have hs : Complex.sin η ≠ 0 := by
    rw [hη, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 (Real.arcosh_pos hΔ)).ne') Complex.I_ne_zero
  refine energy_TQ_easyAxis e hΔ hL r hη hp hm TQ (e.expand (fun v => Complex.hasDerivAt_sin v)
    (by simpa using Complex.hasDerivAt_cos 0) Complex.differentiable_cos Complex.sin_zero Complex.cos_zero hs hc
    (Complex.sin_two_mul η) (Complex.cos_two_mul η) (Or.inl ?_) (fun h => hΔ0 h.2) hL hE)
  rw [Complex.sin_two_mul, hc]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hs) (by exact_mod_cast hΔ0)

/-- **The energy of a regular solution for Δ = cos πα, 0 < α < 1**, 𝓔(w) = 2 sin²t/(cosh w - cos t), t = πα, with the value
zero at the two ends of the cylinder, including Δ = 0 with open ends. -/
theorem energy_H_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hL : 2 ≤ L) (r : Fin n → ℂ ⊕ Bool) {η : ℂ}
    (hη : η = (π * α : ℝ) * Complex.I) (hp : Qplane r η ≠ 0) (hm : Qplane r (-η) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qplane r (2*u + η) = e.a Complex.sinh Complex.cosh η L u * Qplane r (2*u - η) +
      e.d Complex.sinh Complex.cosh η L u * Qplane r (2*u + 3*η))
    (hE : e.Hamilton Complex.sinh η L (Real.cos (π * α)) τ E) :
    E = e.vac + (∑ i, Sum.elim (fun w => bare phiH (Real.sin (π * α)) (π * α) w) (fun _ => 0) (r i)) / e.r := by
  have ht : 0 < π * α := by positivity
  have ht1 : π * α < π := by nlinarith [Real.pi_pos]
  have hc : Complex.cosh η = (Real.cos (π * α) : ℝ) := by rw [hη, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hs : Complex.sinh η ≠ 0 := by
    rw [hη, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    exact mul_ne_zero (by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht ht1).ne') Complex.I_ne_zero
  have h2 : Complex.cosh (2*η) = 2 * Complex.cosh η ^ 2 - 1 := by
    rw [Complex.cosh_two_mul, Complex.sinh_sq]; ring
  by_cases h : e.IsOp ∧ Real.cos (π * α) = 0
  · have hα : π * α = π / 2 := by
      have k := Real.arccos_cos ht.le ht1.le
      rw [h.2, Real.arccos_zero] at k
      exact k.symm
    cases e with
    | per tw htw => exact h.1.elim
    | op gm gp => exact energy_TQ_easyPlane _ h0 h1 hL r hη hp hm TQ (expand_free gm gp hL (by rw [hη, hα]) (hE.2 h))
  · refine energy_TQ_easyPlane e h0 h1 hL r hη hp hm TQ (e.expand (fun v => Complex.hasDerivAt_sinh v)
      (by simpa using Complex.hasDerivAt_cosh 0) Complex.differentiable_cosh Complex.sinh_zero Complex.cosh_zero hs hc
      (Complex.sinh_two_mul η) h2 ?_ h hL hE)
    by_cases h5 : Complex.cosh η = 0
    · right
      intro u
      rw [Complex.sinh_add, Complex.sinh_two_mul, h2, h5]
      ring
    · left
      rw [Complex.sinh_two_mul]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hs) h5

end Cases

#print axioms Ends.vac_eq
#print axioms Ends.expand
#print axioms expand_free
#print axioms energy_H_isotropic
#print axioms energy_H_easyAxis
#print axioms energy_H_easyPlane

end XXZ.AnnalsGibbs.TBA.Lim
end
