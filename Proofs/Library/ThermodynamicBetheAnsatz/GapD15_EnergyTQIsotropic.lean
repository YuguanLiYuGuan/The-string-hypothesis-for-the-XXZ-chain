import AnnalsGibbs.ClaudeTBAFactor
import AnnalsGibbs.ClaudeTBABare

/-!
The energy of a regular solution of (eq:TQ) (14_limits.tex, l. 78-92).

Let τ_vac = a + d be the vacuum eigenvalue, that is (eq:TQ) with Q = 1.  Near u = 0 one has d = aq with a double zero of q at 0.
This holds also for open ends at Δ = 0, where a and d have a common factor u.  If Q(η) and Q(-η) are not zero, then (eq:TQ) gives

  τ(u)/τ_vac(u) = (Q(-η)/Q(η)) (1 + 2(Q'/Q(-η) - Q'/Q(η)) u + o(u)),

and -[1]·2(Q'/Q(-η) - Q'/Q(η)) is the sum over the roots of the function (7.1), with the value zero for the roots at the ends of
the cylinder or at infinity.  The Hamiltonian is -[1]/r times the logarithmic derivative of the transfer matrix at u = 0, up to a
constant.  Hence E_ψ is the vacuum value plus (7.1) summed over the lifted roots with the weight 1/r.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set Asymptotics
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Lim
open Raw

section General
variable {s c : ℂ → ℂ} {η : ℂ}

/-- g f^m with m ≥ 2 has a double zero at a zero of f. -/
theorem flat_pow {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (h0 : f 0 = 0) (hg : DifferentiableAt ℂ g 0) {m : ℕ} (hm : 2 ≤ m) :
    HasDerivAt (fun u => g u * f u ^ m) 0 0 := by
  have h1 := hg.hasDerivAt.mul (hf.hasDerivAt.fun_pow m)
  convert h1 using 1
  rw [h0, zero_pow (show m ≠ 0 by omega), zero_pow (show m - 1 ≠ 0 by omega)]
  ring

theorem near_ne {f : ℂ → ℂ} (hf : Continuous f) (h0 : f 0 ≠ 0) : ∀ᶠ u in 𝓝[≠] (0:ℂ), f u ≠ 0 :=
  nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)

/-- **d = aq near u = 0 with q(0) = q'(0) = 0** for the coefficients of (eq:TQ) at zero shifts and L ≥ 2.  If 𝗌(2η) = 0, that is
for open ends at Δ = 0, the common zero of a and d at u = 0 drops out. -/
theorem Ends.flat (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0)
    (hs1 : HasDerivAt s 1 0) (hη : s η ≠ 0) (h2 : s (2*η) ≠ 0 ∨ ∀ u, s (u + 2*η) = -s u) {L : ℕ} (hL : 2 ≤ L) :
    ∃ q : ℂ → ℂ, q 0 = 0 ∧ HasDerivAt q 0 0 ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), e.a s c η L u ≠ 0 ∧ e.d s c η L u = e.a s c η L u * q u := by
  have hsh : Differentiable ℂ fun u : ℂ => s (u + η) := hs.comp (by fun_prop)
  have hsh0 : s (0 + η) ≠ 0 := by rwa [zero_add]
  have n1 := near_ne hsh.continuous hsh0
  cases e with
  | per tw ht =>
    refine ⟨fun u => tw * (s (u + η) ^ L)⁻¹ * s u ^ L, ?_, ?_, ?_⟩
    · simp only [hs0, zero_pow (show L ≠ 0 by omega), mul_zero]
    · exact flat_pow (hs 0) hs0 ((((hsh 0).fun_pow L).fun_inv (pow_ne_zero _ hsh0)).const_mul tw) hL
    · filter_upwards [n1] with u hu
      change s (u + η) ^ L ≠ 0 ∧ tw * s u ^ L = s (u + η) ^ L * (tw * (s (u + η) ^ L)⁻¹ * s u ^ L)
      have h3 := pow_ne_zero L hu
      refine ⟨h3, ?_⟩
      field_simp
  | op gm gp =>
    have hb : ∀ g : ℝ, Differentiable ℂ (bEnd s c η g) := fun g => by
      unfold bEnd; exact hc.sub ((hs.const_mul _).div_const _)
    have hB : Differentiable ℂ (BEnd s c η gm gp) := by unfold BEnd; exact (hb gm).mul (hb gp)
    have hB0 : BEnd s c η gm gp 0 ≠ 0 := by unfold BEnd bEnd; simp [hs0, hc0]
    have hB' : Differentiable ℂ fun u : ℂ => BEnd s c η gm gp (-u - η) := hB.comp (by fun_prop)
    have hs2 : Differentiable ℂ fun u : ℂ => s (2*u) := hs.comp (by fun_prop)
    have hs3 : Differentiable ℂ fun u : ℂ => s (2*u + 2*η) := hs.comp (by fun_prop)
    have hs4 : Differentiable ℂ fun u : ℂ => s (2*u + η) := hs.comp (by fun_prop)
    -- the quotient 𝗌(2u)/𝗌(2u+2η)
    obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : ℂ → ℂ, DifferentiableAt ℂ ρ 0 ∧ ∀ᶠ u in 𝓝[≠] (0:ℂ), s (2*u + 2*η) ≠ 0 ∧
        s (2*u) = s (2*u + 2*η) * ρ u := by
      rcases h2 with h | h
      · have h3 : s (2*0 + 2*η) ≠ 0 := by rwa [mul_zero, zero_add]
        refine ⟨fun u => s (2*u) * (s (2*u + 2*η))⁻¹, (hs2 0).mul ((hs3 0).fun_inv h3), ?_⟩
        filter_upwards [near_ne hs3.continuous h3] with u hu
        exact ⟨hu, by rw [mul_left_comm, mul_inv_cancel₀ hu, mul_one]⟩
      · refine ⟨fun _ => -1, differentiableAt_const _, ?_⟩
        have h3 : HasDerivAt (fun u : ℂ => s (2*u)) (1 * (2*1)) 0 := by
          have h4 : HasDerivAt (fun u : ℂ => 2*u) (2*1) 0 := (hasDerivAt_id (0:ℂ)).const_mul 2
          exact HasDerivAt.comp (0:ℂ) (by rwa [mul_zero]) h4
        filter_upwards [h3.eventually_ne (c := 0) (by norm_num)] with u hu
        rw [h]
        exact ⟨neg_ne_zero.2 hu, by ring⟩
    have hd : DifferentiableAt ℂ (fun u => ρ u * BEnd s c η gm gp (-u - η) * (BEnd s c η gm gp u)⁻¹ *
        (s (u + η) ^ (2*L))⁻¹) 0 :=
      ((hρ.mul (hB' 0)).mul ((hB 0).fun_inv hB0)).mul (((hsh 0).fun_pow (2*L)).fun_inv (pow_ne_zero _ hsh0))
    refine ⟨fun u => ρ u * BEnd s c η gm gp (-u - η) * (BEnd s c η gm gp u)⁻¹ * (s (u + η) ^ (2*L))⁻¹ * s u ^ (2*L),
      ?_, flat_pow (hs 0) hs0 hd (by omega), ?_⟩
    · simp only [hs0, zero_pow (show 2*L ≠ 0 by omega), mul_zero]
    · filter_upwards [n1, near_ne hB.continuous hB0, hρ', near_ne hs4.continuous (show s (2*0 + η) ≠ 0 by
        rwa [mul_zero, zero_add])] with u h3 h4 h5 h6
      change s (2*u + 2*η) * BEnd s c η gm gp u * s (u + η) ^ (2*L) / s (2*u + η) ≠ 0 ∧
        s (2*u) * BEnd s c η gm gp (-u - η) * s u ^ (2*L) / s (2*u + η) = _ * _
      have h7 := pow_ne_zero (2*L) h3
      refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero h5.1 h4) h7) h6, ?_⟩
      change _ = s (2*u + 2*η) * BEnd s c η gm gp u * s (u + η) ^ (2*L) / s (2*u + η) * _
      rw [h5.2]
      field_simp

/-- **(eq:TQ) at u = 0** (14_limits.tex, l. 78-81).  If Q(η), Q(-η) ≠ 0 and d = aq with a double zero of q at 0, then τ/(a+d)
extends to u = 0, with a value R(0) ≠ 0 and the logarithmic derivative 2Q'/Q(-η) - 2Q'/Q(η). -/
theorem TQ_expand {a d τ Q q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hp : Q η ≠ 0) (hm : Q (-η) ≠ 0) (hq0 : q 0 = 0)
    (hq : HasDerivAt q 0 0) (ha : ∀ᶠ u in 𝓝[≠] (0:ℂ), a u ≠ 0 ∧ d u = a u * q u)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Q (2*u + η) = a u * Q (2*u - η) + d u * Q (2*u + 3*η)) :
    ∃ R : ℂ → ℂ, R 0 ≠ 0 ∧ HasDerivAt R (R 0 * (2 * logDeriv Q (-η) - 2 * logDeriv Q η)) 0 ∧
      ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u / (a u + d u) = R u := by
  have hl : ∀ b : ℂ, HasDerivAt (fun u : ℂ => Q (2*u + b)) (2 * deriv Q b) 0 := fun b => by
    have h1 : HasDerivAt (fun u : ℂ => 2*u + b) (2*1) 0 := ((hasDerivAt_id (0:ℂ)).const_mul 2).add_const b
    have h2 : HasDerivAt Q (deriv Q b) (2*0 + b) := by rw [mul_zero, zero_add]; exact (hQ b).hasDerivAt
    have h3 := h2.comp (0:ℂ) h1
    rw [mul_one, mul_comm] at h3
    exact h3
  have hN : HasDerivAt (fun u : ℂ => Q (2*u + -η) + q u * Q (2*u + 3*η)) (2 * deriv Q (-η)) 0 := by
    have h1 := (hl (-η)).add (hq.mul (hl (3*η)))
    rw [hq0, zero_mul, zero_mul, add_zero, add_zero] at h1
    exact h1
  have hD : HasDerivAt (fun u : ℂ => Q (2*u + η) * (1 + q u)) (2 * deriv Q η) 0 := by
    have h1 := (hl η).mul (hq.const_add 1)
    rw [hq0, add_zero, mul_one, mul_zero, add_zero] at h1
    exact h1
  have hD0 : Q (2*0 + η) * (1 + q 0) ≠ 0 := by rw [hq0, add_zero, mul_one, mul_zero, zero_add]; exact hp
  refine ⟨fun u => (Q (2*u + -η) + q u * Q (2*u + 3*η)) / (Q (2*u + η) * (1 + q u)), ?_, ?_, ?_⟩
  · simp only [hq0, zero_mul, add_zero, mul_one, mul_zero, zero_add]
    exact div_ne_zero hm hp
  · convert hN.div hD hD0 using 1
    simp only [hq0, zero_mul, add_zero, mul_one, mul_zero, zero_add, logDeriv_apply]
    field_simp
  · filter_upwards [ha, TQ, near_ne (f := fun u => Q (2*u + η)) (hQ.continuous.comp (by fun_prop)) (show Q (2*0 + η) ≠ 0 by
      rwa [mul_zero, zero_add]), nhdsWithin_le_nhds ((hq.continuousAt.const_add 1).eventually_ne (show (1:ℂ) + q 0 ≠ 0 by
      rw [hq0, add_zero]; exact one_ne_zero))] with u h1 h2 h3 h4
    have h5 : a u + d u = a u * (1 + q u) := by rw [h1.2]; ring
    have h6 : τ u = a u * (Q (2*u + -η) + q u * Q (2*u + 3*η)) / Q (2*u + η) := by
      rw [eq_div_iff h3, h2, h1.2, sub_eq_add_neg]; ring
    have h7 := h1.1
    rw [h5, h6]
    field_simp

/-- An expansion F(u) = k(1 + mu) + o(u) for u → 0, u ≠ 0, is unique. -/
theorem first_order {R F : ℂ → ℂ} {R' k m : ℂ} (hR : HasDerivAt R R' 0) (h : ∀ᶠ u in 𝓝[≠] (0:ℂ), F u = R u)
    (hF : (fun u => F u - k * (1 + m * u)) =o[𝓝[≠] (0:ℂ)] fun u => u) : k = R 0 ∧ k * m = R' := by
  have h1 : (fun u : ℂ => R u - R 0 - R' * u) =o[𝓝[≠] (0:ℂ)] fun u => u := by
    have h2 := (hasDerivAt_iff_isLittleO.1 hR).mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    simpa [mul_comm] using h2
  have h3 : (fun u : ℂ => (k - R 0) + (k*m - R') * u) =o[𝓝[≠] (0:ℂ)] fun u => u := by
    refine (h1.sub hF).congr' ?_ EventuallyEq.rfl
    filter_upwards [h] with u hu
    rw [hu]; ring
  have t0 : Tendsto (fun u : ℂ => u) (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h4 : k - R 0 = 0 := by
    have h5 : Tendsto (fun u : ℂ => (k - R 0) + (k*m - R') * u) (𝓝[≠] (0:ℂ)) (𝓝 0) := h3.trans_tendsto t0
    have h6 : Tendsto (fun u : ℂ => (k - R 0) + (k*m - R') * u) (𝓝[≠] (0:ℂ)) (𝓝 ((k - R 0) + (k*m - R') * 0)) :=
      (t0.const_mul _).const_add _
    rw [mul_zero, add_zero] at h6
    exact tendsto_nhds_unique h6 h5
  refine ⟨sub_eq_zero.1 h4, ?_⟩
  have h7 := h3.tendsto_div_nhds_zero
  have h8 : Tendsto (fun u : ℂ => ((k - R 0) + (k*m - R') * u) / u) (𝓝[≠] (0:ℂ)) (𝓝 (k*m - R')) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    rw [h4, zero_add, mul_div_assoc, div_self hu0, mul_one]
  exact sub_eq_zero.1 (tendsto_nhds_unique h8 h7)

/-- The logarithmic derivative of a product at ±η. -/
theorem prod_energy {n : ℕ} {f : Fin n → ℂ → ℂ} {𝓔 : Fin n → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (hp : ∏ i, f i η ≠ 0)
    (hm : ∏ i, f i (-η) ≠ 0) (h : ∀ i, -(s η * (2 * logDeriv (f i) (-η) - 2 * logDeriv (f i) η)) = 𝓔 i) :
    -(s η * (2 * logDeriv (fun w => ∏ i, f i w) (-η) - 2 * logDeriv (fun w => ∏ i, f i w) η)) = ∑ i, 𝓔 i := by
  rw [logDeriv_fun_prod (fun i _ => (Finset.prod_ne_zero_iff.1 hm) i (Finset.mem_univ i)) fun i _ => hf i _,
    logDeriv_fun_prod (fun i _ => (Finset.prod_ne_zero_iff.1 hp) i (Finset.mem_univ i)) fun i _ => hf i _,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The energy (7.1) of one factor φ(w - w'), φ odd. -/
theorem factor_energy {ϕ : ℂ → ℂ} (hϕ : Differentiable ℂ ϕ) (ho : ∀ v, ϕ (-v) = -ϕ v) {g t : ℝ} (hη : η = t * Complex.I)
    (hg : s η = g * Complex.I) (w' : ℂ) :
    -(s η * (2 * logDeriv (fun w => ϕ (w - w')) (-η) - 2 * logDeriv (fun w => ϕ (w - w')) η)) = bare ϕ g t w' := by
  have h1 : ∀ w, logDeriv (fun w => ϕ (w - w')) w = logDeriv ϕ (w - w') := fun w => by
    have h2 : HasDerivAt (fun w : ℂ => w - w') 1 w := (hasDerivAt_id w).sub_const w'
    have h3 := logDeriv_comp (f := ϕ) (g := fun w => w - w') (x := w) (hϕ _) h2.differentiableAt
    rw [h2.deriv, mul_one] at h3
    exact h3
  have h4 : ∀ v, logDeriv ϕ (-v) = -logDeriv ϕ v := fun v => by
    have h5 := logDeriv_comp_neg ϕ v
    rw [show (fun x => ϕ (-x)) = fun x => -ϕ x from funext ho, logDeriv_neg] at h5
    rw [h5, neg_neg]
  unfold bare
  rw [h1, h1, show -η - w' = -(w' + t * Complex.I) by rw [hη]; ring, show η - w' = -(w' - t * Complex.I) by rw [hη]; ring,
    h4, h4, hg]
  ring

/-- A factor without zeros, e^{kw}, contributes nothing. -/
theorem end_energy (k : ℂ) : -(s η * (2 * logDeriv (fun w => Complex.exp (k * w)) (-η) -
    2 * logDeriv (fun w => Complex.exp (k * w)) η)) = 0 := by
  have h1 : ∀ w, logDeriv (fun w => Complex.exp (k * w)) w = k := fun w => by
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (k * w)) (Complex.exp (k * w) * (k * 1)) w :=
      ((hasDerivAt_id w).const_mul k).cexp
    rw [logDeriv_apply, h2.deriv, mul_one, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [h1, h1]; ring

/-- **The energy from (eq:TQ)**, for a product Q over the roots.  Let the eigenvalue of the transfer matrix satisfy
τ(u)/τ_vac(u) = k(1 - (r/[1])(E - E₀)u) + o(u) as u → 0.  Then E - E₀ is the sum of the energies of the roots with the
weight 1/r. -/
theorem energy_of_TQ (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0)
    (hs1 : HasDerivAt s 1 0) (hη : s η ≠ 0) (h2 : s (2*η) ≠ 0 ∨ ∀ u, s (u + 2*η) = -s u) {L : ℕ} (hL : 2 ≤ L) {n : ℕ}
    {f : Fin n → ℂ → ℂ} {𝓔 : Fin n → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (hp : ∏ i, f i η ≠ 0) (hm : ∏ i, f i (-η) ≠ 0)
    (h𝓔 : ∀ i, -(s η * (2 * logDeriv (f i) (-η) - 2 * logDeriv (f i) η)) = 𝓔 i) {τ : ℂ → ℂ}
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * ∏ i, f i (2*u + η) =
      e.a s c η L u * ∏ i, f i (2*u - η) + e.d s c η L u * ∏ i, f i (2*u + 3*η)) {E E₀ k : ℂ}
    (hE : (fun u => τ u / (e.a s c η L u + e.d s c η L u) - k * (1 - e.r / s η * (E - E₀) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u) :
    E = E₀ + (∑ i, 𝓔 i) / e.r := by
  obtain ⟨q, q0, q1, q2⟩ := e.flat hs hc hs0 hc0 hs1 hη h2 hL
  have hQ : Differentiable ℂ fun w => ∏ i, f i w := Differentiable.fun_finsetProd fun i _ => hf i
  obtain ⟨R, R0, R1, R2⟩ := TQ_expand (τ := τ) hQ hp hm q0 q1 q2 TQ
  have hE' : (fun u => τ u / (e.a s c η L u + e.d s c η L u) - k * (1 + -(e.r / s η * (E - E₀)) * u)) =o[𝓝[≠] (0:ℂ)]
      fun u => u := by
    refine hE.congr_left fun u => ?_
    ring
  obtain ⟨k1, k2⟩ := first_order R1 R2 hE'
  rw [k1] at k2
  have k3 := mul_left_cancel₀ R0 k2
  have k4 := prod_energy (s := s) hf hp hm h𝓔
  rw [← k3] at k4
  have hr : (e.r : ℂ) ≠ 0 := by cases e <;> simp [Ends.r]
  rw [← k4]
  field_simp
  ring

end General

/-! ### The table of Section 1.2 -/

/-- **The functions of the table in Section 1.2** (01_statement.tex, l. 41-51): 𝗌(v) = φ(2v) is sinh v, sin v and v, its
derivative 𝖼 is cosh v, cos v and 1, and g = 𝗌(η)/i, η = it, is sin t, sinh t and 1. -/
theorem edge_table (v : ℂ) (t : ℝ) :
    (phiH (2*v) = Complex.sinh v ∧ HasDerivAt Complex.sinh (Complex.cosh v) v ∧
      Complex.sinh (t * Complex.I) / Complex.I = Real.sin t) ∧
    (phiT (2*v) = Complex.sin v ∧ HasDerivAt Complex.sin (Complex.cos v) v ∧
      Complex.sin (t * Complex.I) / Complex.I = Real.sinh t) ∧
    phiR (2*v) = v ∧ HasDerivAt (fun v : ℂ => v) 1 v ∧ Complex.I / Complex.I = 1 := by
  have h : 2 * v / 2 = v := by ring
  refine ⟨⟨by unfold phiH; rw [h], Complex.hasDerivAt_sinh v, ?_⟩, ⟨by unfold phiT; rw [h], Complex.hasDerivAt_sin v, ?_⟩,
    by unfold phiR; exact h, hasDerivAt_id v, div_self Complex.I_ne_zero⟩
  · rw [Complex.sinh_mul_I, mul_div_assoc, div_self Complex.I_ne_zero, mul_one, Complex.ofReal_sin]
  · rw [Complex.sin_mul_I, mul_div_assoc, div_self Complex.I_ne_zero, mul_one, Complex.ofReal_sinh]

/-! ### The three cases -/

section Cases
variable (e : Ends) {L n : ℕ} {τ : ℂ → ℂ} {E E₀ k : ℂ}

/-- **The energy of a regular solution at Δ = 1** (14_limits.tex, l. 78-91): E = E₀ + r⁻¹ Σ_i 𝓔(w_i), 𝓔(w) = 4/(1+w²), over the
lifted roots, with the value zero at infinity.  Here E₀ is the vacuum eigenvalue, g_- + g_+ for open and 0 for periodic ends, and
the input is the expansion of the transfer eigenvalue at u = 0, τ(u)/τ_vac(u) = k(1 - (r/[1])(E - E₀)u) + o(u). -/
theorem energy_TQ_isotropic (hL : 2 ≤ L) (r : Fin n → OnePoint ℂ) (hp : Qline r Complex.I ≠ 0) (hm : Qline r (-Complex.I) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qline r (2*u + Complex.I) =
      e.a id (fun _ => 1) Complex.I L u * Qline r (2*u - Complex.I) +
        e.d id (fun _ => 1) Complex.I L u * Qline r (2*u + 3*Complex.I))
    (hE : (fun u => τ u / (e.a id (fun _ => 1) Complex.I L u + e.d id (fun _ => 1) Complex.I L u) -
      k * (1 - e.r / Complex.I * (E - E₀) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u) :
    E = E₀ + (∑ i, (r i).elim 0 fun w => bare phiR 1 1 w) / e.r := by
  have hφ : Differentiable ℂ phiR := by unfold phiR; fun_prop
  refine energy_of_TQ (s := id) (c := fun _ => 1) e differentiable_id (differentiable_const _) rfl one_ne_zero
    (hasDerivAt_id (0:ℂ)) Complex.I_ne_zero (Or.inl (mul_ne_zero two_ne_zero Complex.I_ne_zero)) hL
    (f := fun i w => (r i).elim 1 fun w' => (w - w') / 2) (fun i => ?_) hp hm (fun i => ?_) TQ hE
  · induction r i using OnePoint.rec with
    | infty => exact differentiable_const _
    | coe w' => exact (differentiable_id.sub_const w').div_const 2
  · induction r i using OnePoint.rec with
    | infty =>
      have h := end_energy (s := id) (η := Complex.I) 0
      simp only [zero_mul, Complex.exp_zero] at h
      exact h
    | coe w' =>
      have e1 : Complex.I = ((1:ℝ):ℂ) * Complex.I := by rw [Complex.ofReal_one, one_mul]
      exact factor_energy (s := id) (η := Complex.I) (g := 1) (t := 1) hφ (fun v => by unfold phiR; ring) e1 e1 w'

/-- **The energy of a regular solution for Δ > 1**, 𝓔(w) = 2 sinh²t/(cosh t - cos w), t = arcosh Δ, with the value zero at the
two ends of the cylinder. -/
theorem energy_TQ_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hL : 2 ≤ L) (r : Fin n → ℂ ⊕ Bool) {η : ℂ}
    (hη : η = Real.arcosh Δ * Complex.I) (hp : Qcirc r η ≠ 0) (hm : Qcirc r (-η) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qcirc r (2*u + η) = e.a Complex.sin Complex.cos η L u * Qcirc r (2*u - η) +
      e.d Complex.sin Complex.cos η L u * Qcirc r (2*u + 3*η))
    (hE : (fun u => τ u / (e.a Complex.sin Complex.cos η L u + e.d Complex.sin Complex.cos η L u) -
      k * (1 - e.r / Complex.sin η * (E - E₀) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u) :
    E = E₀ + (∑ i, Sum.elim (fun w => bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) w) (fun _ => 0) (r i)) / e.r := by
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  have hg : ∀ x : ℝ, Complex.sin (x * Complex.I) = Real.sinh x * Complex.I := fun x => by
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  have h0 : ∀ x : ℝ, 0 < x → Complex.sin (x * Complex.I) ≠ 0 := fun x hx => by
    rw [hg]
    exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 hx).ne') Complex.I_ne_zero
  have hφ : Differentiable ℂ phiT := by unfold phiT; exact Complex.differentiable_sin.comp (by fun_prop)
  refine energy_of_TQ e Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero (by simp)
    (by simpa using Complex.hasDerivAt_sin 0) (by rw [hη]; exact h0 _ ht) (Or.inl ?_) hL
    (f := fun i w => facC w (r i)) (fun i => ?_) hp hm (fun i => ?_) TQ hE
  · rw [hη, show (2:ℂ) * (Real.arcosh Δ * Complex.I) = ((2 * Real.arcosh Δ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h0 _ (by linarith)
  · rcases r i with w' | b
    · exact hφ.comp (differentiable_id.sub_const w')
    · unfold facC; exact Complex.differentiable_exp.comp (by fun_prop)
  · rcases r i with w' | b
    · exact factor_energy hφ (fun v => by unfold phiT; rw [neg_div, Complex.sin_neg]) hη (by rw [hη]; exact hg _) w'
    · have h := end_energy (s := Complex.sin) (η := η) (cond b 1 (-1) * (Complex.I / 2))
      rw [show (fun w : ℂ => Complex.exp ((cond b 1 (-1) * (Complex.I / 2)) * w)) = fun w => facC w (Sum.inr b) from
        funext fun w => congrArg Complex.exp (by ring)] at h
      exact h

/-- **The energy of a regular solution for Δ = cos πα, 0 < α < 1**, 𝓔(w) = 2 sin²t/(cosh w - cos t), t = πα, with the value
zero at the two ends of the cylinder.  At α = 1/2 with open ends the coefficients of (eq:TQ) have a common zero at u = 0, which
drops out. -/
theorem energy_TQ_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hL : 2 ≤ L) (r : Fin n → ℂ ⊕ Bool) {η : ℂ}
    (hη : η = (π * α : ℝ) * Complex.I) (hp : Qplane r η ≠ 0) (hm : Qplane r (-η) ≠ 0)
    (TQ : ∀ᶠ u in 𝓝[≠] (0:ℂ), τ u * Qplane r (2*u + η) = e.a Complex.sinh Complex.cosh η L u * Qplane r (2*u - η) +
      e.d Complex.sinh Complex.cosh η L u * Qplane r (2*u + 3*η))
    (hE : (fun u => τ u / (e.a Complex.sinh Complex.cosh η L u + e.d Complex.sinh Complex.cosh η L u) -
      k * (1 - e.r / Complex.sinh η * (E - E₀) * u)) =o[𝓝[≠] (0:ℂ)] fun u => u) :
    E = E₀ + (∑ i, Sum.elim (fun w => bare phiH (Real.sin (π * α)) (π * α) w) (fun _ => 0) (r i)) / e.r := by
  have hg : ∀ x : ℝ, Complex.sinh (x * Complex.I) = Real.sin x * Complex.I := fun x => by
    rw [Complex.sinh_mul_I, Complex.ofReal_sin]
  have ht : 0 < π * α := by positivity
  have ht1 : π * α < π := by nlinarith [Real.pi_pos]
  have hφ : Differentiable ℂ phiH := by unfold phiH; exact Complex.differentiable_sinh.comp (by fun_prop)
  refine energy_of_TQ e Complex.differentiable_sinh Complex.differentiable_cosh Complex.sinh_zero (by simp)
    (by simpa using Complex.hasDerivAt_sinh 0) ?_ ?_ hL
    (f := fun i w => facP w (r i)) (fun i => ?_) hp hm (fun i => ?_) TQ hE
  · rw [hη, hg]
    exact mul_ne_zero (by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht ht1).ne') Complex.I_ne_zero
  · have e2 : (2:ℂ) * η = ((2 * (π * α) : ℝ) : ℂ) * Complex.I := by rw [hη]; push_cast; ring
    by_cases h2 : α = 1/2
    · right
      intro u
      rw [e2, h2, show 2 * (π * (1/2)) = π by ring]
      exact Complex.sinh_add_pi_mul_I u
    · left
      rw [e2, hg]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have h3 : Real.sin (2 * (π * α)) ≠ 0 := by
        rcases lt_or_gt_of_ne h2 with h | h
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith [Real.pi_pos])).ne'
        · have h4 : Real.sin (2 * (π * α)) = -Real.sin (2 * (π * α) - π) := by rw [Real.sin_sub_pi, neg_neg]
          rw [h4]
          exact neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne'
      exact_mod_cast h3
  · rcases r i with w' | b
    · exact hφ.comp (differentiable_id.sub_const w')
    · unfold facP; exact Complex.differentiable_exp.comp (by fun_prop)
  · rcases r i with w' | b
    · exact factor_energy hφ (fun v => by unfold phiH; rw [neg_div, Complex.sinh_neg]) hη (by rw [hη]; exact hg _) w'
    · have h := end_energy (s := Complex.sinh) (η := η) (cond b (-1) 1 * (1 / 2))
      rw [show (fun w : ℂ => Complex.exp ((cond b (-1) 1 * (1 / 2)) * w)) = fun w => facP w (Sum.inr b) from
        funext fun w => congrArg Complex.exp (by ring)] at h
      exact h

end Cases

#print axioms Ends.flat
#print axioms energy_of_TQ
#print axioms edge_table
#print axioms energy_TQ_isotropic
#print axioms energy_TQ_easyAxis
#print axioms energy_TQ_easyPlane

end XXZ.AnnalsGibbs.TBA.Lim
end
