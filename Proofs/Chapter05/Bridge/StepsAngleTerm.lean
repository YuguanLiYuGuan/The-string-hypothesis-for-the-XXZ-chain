import Bridge.TermActual

/-!
The terminal equation in the proof of Proposition 5.6 for the finite chain (12_endpoints.tex:55-66, 145-234), at every rational
angle α = p/s with 0 < α ≤ 1/2, for all real z and x₀ ≠ 0.  There is no premise on the chain.

α = p/s in lowest terms is the angle of a model c of StringsIX (`c.t = πα`, `c.s = s = D_{J_*}`, `c.strip`: p and s are coprime;
`Rational.model_of` gives c for every such α).  `atMid c x₀` has the extra site at w = x₀ + iπ.  B ζ is any continuation of the
simple eigenline of the column with n temperature pairs and the extra site of highest weight ε/2 at the field ζ; it exists for
every real ζ (`Highest.branch_exists`).  On it `extT` is 𝒯_D(λ; ε, ζ; y) and `extD` is δ_*𝒯_D(λ; y).  At the points with
`Term.offW` no factor φ(w - y - mη), m an integer, vanishes.

* `extra_identities`: 𝒯_1 = qtm_1, 𝒯_D = qtm_D at ε = 0, (3.24) with its multiplier, and the relation for 𝒯_{s+1}.
* `odd_identities`: qtm_D + e δ_*𝒯_D satisfies (3.24), (3.21) and the variation of (4.29) modulo e², and has the period 2πi.
* `odd_strips`: δ_* log 𝒯_D is holomorphic and bounded in the closed strips.
* `terminal_rows`: δ_*l = 𝒦δ_*h, δ_*h = q δ_*l + e_{J_*}B_* and δ_* log 𝒯_2(0) = (s_α * δ_*h_1)(0).
The formulas F'/F = 𝒥, the odd part -2 sinh(γ) 𝒥 of the end weights and the value 𝒥(w-u+(v-1)η) = (s/2) tanh(s(x₀-x)/2) at
u = x + iφ_{u_*} contain no data of the chain: `Term.FF_logDeriv`, `Term.endW_odd`, `Term.JJ_end`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane Src Fus Rows Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch)
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid)

/-! ### The odd variation at all points -/

section Generic
variable {n : ℕ} {α : ℝ} {J p : ℕ} {z x₀ : ℝ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ} {lam : Fin n → ℂ}

/-- Two functions that are continuous at y and agree at all points with a generic real part agree at y. -/
theorem of_generic (x₀ : ℝ) (lam : Fin n → ℂ) {F G : ℂ → ℂ} {y : ℂ} (hF : ContinuousAt F y) (hG : ContinuousAt G y)
    (h : ∀ y : ℂ, Term.Gen x₀ lam y.re → F y = G y) : F y = G y := by
  have hd : Dense (Complex.re ⁻¹' {x | Term.Gen x₀ lam x}) := (Term.Gen.dense x₀ lam).preimage Complex.isOpenMap_re
  have := mem_closure_iff_nhdsWithin_neBot.1 (hd y)
  have h1 : ∀ᶠ y' in 𝓝[Complex.re ⁻¹' {x | Term.Gen x₀ lam x}] y, F y' = G y' :=
    eventually_mem_nhdsWithin.mono fun y hy => h y hy
  exact tendsto_nhds_unique_of_eventuallyEq (hF.mono_left nhdsWithin_le_nhds) (hG.mono_left nhdsWithin_le_nhds) h1

theorem JJ_cont {s : ℕ} (hs : 0 < s) {η : ℂ} (h : IsPrimitiveRoot (Complex.exp (2 * η)) s) {r : ℂ → ℂ} {y : ℂ}
    (hr : ContinuousAt r y) (h1 : Term.FF s η (r y) ≠ 0) : ContinuousAt (fun y => Term.JJ s η (r y)) y := by
  rw [Term.FF_eq hs h] at h1
  have a1 : ContinuousAt (fun y => (s:ℂ) * (r y + (s - 1) * η) / 2) y :=
    (continuousAt_const.mul (hr.add continuousAt_const)).div_const _
  exact continuousAt_const.mul ((Complex.continuous_cosh.continuousAt.comp a1).div
    (Complex.continuous_sinh.continuousAt.comp a1) (right_ne_zero_of_mul h1))

variable (H : Term.TermData α J p z x₀ n U T Tr N) (hl : lam ∈ U)
include H hl

theorem fused_cont {D : ℕ} (hD : 1 ≤ D) (a y : ℂ) : ContinuousAt (fun y => T D lam (y + a)) y :=
  ((H.base.T_diff hl hD).continuous.comp (continuous_id.add continuous_const)).continuousAt

theorem odd_cont {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : Term.offW α x₀ y) (m : ℤ) {a : ℂ} (ha : a = m * etaP α) :
    ContinuousAt (fun y => Term.oddT α x₀ z N lam D (y + a)) y := by
  subst ha
  have h1 : ContinuousAt (Term.oddT α x₀ z N lam D) (y + m * etaP α) := by
    rcases hD.eq_or_lt with rfl | h
    · rw [show Term.oddT α x₀ z N lam 1 = fun _ => 0 from funext (H.odd_one hl)]; exact continuousAt_const
    · rw [show Term.oddT α x₀ z N lam D = fun y => _ from funext (Term.oddT_eq α x₀ z N lam D)]
      exact (H.dNum_diff hl h).continuous.continuousAt.div (Term.exD_diff α x₀ D).continuous.continuousAt
        ((hy.shift m).exD_ne D)
  exact ContinuousAt.comp (f := fun y => y + m * etaP α) h1 (by fun_prop)

theorem odd_cont0 {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : Term.offW α x₀ y) : ContinuousAt (Term.oddT α x₀ z N lam D) y := by
  have h := odd_cont H hl hD hy 0 (a := 0) (by simp)
  simpa only [add_zero] using h

theorem gen_ok {y : ℂ} (h : Term.Gen x₀ lam y.re) : Term.offW α x₀ y ∧ ∀ m : ℤ, T 1 lam (y + m * etaP α) ≠ 0 :=
  ⟨Term.offW.of_re h.1, H.orbit_ne hl h rfl⟩

/-- δ_*𝒯_D has the period 2πi at all points where it is defined. -/
theorem odd_period_all {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : Term.offW α x₀ y) :
    Term.oddT α x₀ z N lam D (y + 2 * π * Complex.I) = Term.oddT α x₀ z N lam D y := by
  refine of_generic x₀ lam (F := fun y => Term.oddT α x₀ z N lam D (y + 2 * π * Complex.I)) ?_ (odd_cont0 H hl hD hy)
    fun y h => H.odd_period hl h D hD y rfl
  exact ContinuousAt.comp (f := fun y => y + 2 * π * Complex.I) (odd_cont0 H hl hD hy.period) (by fun_prop)

/-- The coefficient of e in (3.21) at all points where δ_*𝒯 is defined. -/
theorem odd_plucker_all {D v : ℕ} (h1 : 1 ≤ v) (hv : v < D) {y : ℂ} (hy : Term.offW α x₀ y) :
    Term.oddT α x₀ z N lam D (y + v * etaP α) * T D lam (y - v * etaP α) +
        T D lam (y + v * etaP α) * Term.oddT α x₀ z N lam D (y - v * etaP α) =
      Term.oddT α x₀ z N lam (D+v) y * T (D-v) lam y + T (D+v) lam y * Term.oddT α x₀ z N lam (D-v) y +
        (Term.oddT α x₀ z N lam v (y + D * etaP α) * T v lam (y - D * etaP α) +
          T v lam (y + D * etaP α) * Term.oddT α x₀ z N lam v (y - D * etaP α)) := by
  simp only [sub_eq_add_neg]
  have cT := fun {D : ℕ} (hD : 1 ≤ D) (a : ℂ) => fused_cont H hl hD a y
  have a1 := cT (D := D+v) (by omega) 0
  have a2 := cT (D := D-v) (by omega) 0
  simp only [add_zero] at a1 a2
  refine of_generic x₀ lam (F := fun y => Term.oddT α x₀ z N lam D (y + v * etaP α) * T D lam (y + -(v * etaP α)) +
        T D lam (y + v * etaP α) * Term.oddT α x₀ z N lam D (y + -(v * etaP α)))
    (G := fun y => Term.oddT α x₀ z N lam (D+v) y * T (D-v) lam y + T (D+v) lam y * Term.oddT α x₀ z N lam (D-v) y +
        (Term.oddT α x₀ z N lam v (y + D * etaP α) * T v lam (y + -(D * etaP α)) +
          T v lam (y + D * etaP α) * Term.oddT α x₀ z N lam v (y + -(D * etaP α)))) ?_ ?_ fun y h => ?_
  · exact ((odd_cont H hl (by omega) hy v (by push_cast; ring)).mul (cT (by omega) _)).add
      ((cT (by omega) _).mul (odd_cont H hl (by omega) hy (-v) (by push_cast; ring)))
  · exact (((odd_cont0 H hl (by omega) hy).mul a2).add (a1.mul (odd_cont0 H hl (by omega) hy))).add
      (((odd_cont H hl h1 hy D (by push_cast; ring)).mul (cT h1 _)).add
        ((cT h1 _).mul (odd_cont H hl h1 hy (-D) (by push_cast; ring))))
  · have := (Term.Branch.odd_plucker (H.branchP hl) (H.branchQ hl) (gen_ok H hl h).1 (gen_ok H hl h).2 h1 hv).2
    simp only [sub_eq_add_neg] at this
    exact this

/-- The derivative 𝒥 is continuous at the points used in (4.29). -/
theorem weight_cont (hC : Complete α J) (v : ℕ) {y : ℂ} (hy : Term.offW α x₀ y) : ContinuousAt (fun y =>
    Term.JJ (dimD α J) (etaP α) (x₀ + π * Complex.I - y + ((v:ℂ) - 1) * etaP α)) y := by
  have e1 := (H.branchP hl).FF_ne (hy.shift (1 - v))
  rw [show x₀ + π * Complex.I - (y + ((1 - v : ℤ) : ℂ) * etaP α) = x₀ + π * Complex.I - y + ((v:ℂ) - 1) * etaP α by
    push_cast; ring] at e1
  exact JJ_cont (Nat.lt_of_lt_of_le two_pos (Term.dimD_two hC.one_le)) (Term.root hC) (by fun_prop) e1

/-- The variation of (4.29) at all points where δ_*𝒯 is defined. -/
theorem odd_closure_all (hC : Complete α J) (hp : dimD α J * α = p) {v : ℕ} (h1 : 1 ≤ v) (hv : v < dimD α J) {y : ℂ}
    (hy : Term.offW α x₀ y) : Term.oddT α x₀ z N lam (dimD α J + v) y = Term.oddT α x₀ z N lam (dimD α J - v) y +
      2 * epsS α p (fun _ : Fin n => 1) * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) *
        Term.oddT α x₀ z N lam v (y + dimD α J * etaP α) -
      2 * epsS α p (fun _ : Fin n => 1) * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) *
        Term.JJ (dimD α J) (etaP α) (x₀ + π * Complex.I - y + ((v:ℂ) - 1) * etaP α) * T v lam (y + dimD α J * etaP α) := by
  have hη : 2 * (dimD α J : ℂ) * etaP α = 2 * π * ((p : ℤ) : ℂ) * Complex.I := by
    have : ((dimD α J : ℝ) : ℂ) * (α : ℂ) = ((p:ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hp]
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at this
    unfold etaP
    push_cast
    linear_combination (2 * π * Complex.I) * this
  refine of_generic x₀ lam (F := Term.oddT α x₀ z N lam (dimD α J + v))
    (G := fun y => Term.oddT α x₀ z N lam (dimD α J - v) y +
      2 * epsS α p (fun _ : Fin n => 1) * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) *
        Term.oddT α x₀ z N lam v (y + dimD α J * etaP α) -
      2 * epsS α p (fun _ : Fin n => 1) * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) *
        Term.JJ (dimD α J) (etaP α) (x₀ + π * Complex.I - y + ((v:ℂ) - 1) * etaP α) * T v lam (y + dimD α J * etaP α))
    (odd_cont0 H hl (by omega) hy) ?_ fun y h => ?_
  · exact ((odd_cont0 H hl (by omega) hy).add
      (continuousAt_const.mul (odd_cont H hl h1 hy (dimD α J) (by push_cast; ring)))).sub
      ((continuousAt_const.mul (weight_cont H hl hC v hy)).mul (fused_cont H hl h1 _ y))
  · refine (Term.Branch.odd_closure (H.branchP hl) (H.branchQ hl) (Term.dimD_two hC.one_le) (Term.root hC) (gen_ok H hl h).1
      (gen_ok H hl h).2 (fun y _ => ?_) (fun y _ => ?_) (fun y hw => ?_) h1 hv).2
    · rw [hη]; exact H.base.period_int hl le_rfl _ y
    · rw [hη]; exact H.base.period_int hl one_le_two _ y
    · have p3 : ∀ m : ℕ, Term.offW α x₀ (y + 2 * π * m * Complex.I) ∧
          Term.oddT α x₀ z N lam 2 (y + 2 * π * m * Complex.I) = Term.oddT α x₀ z N lam 2 y := by
        intro m
        induction m with
        | zero => simpa using hw
        | succ m ih =>
          rw [show y + 2 * π * ((m+1 : ℕ) : ℂ) * Complex.I = y + 2 * π * m * Complex.I + 2 * π * Complex.I by push_cast; ring]
          exact ⟨ih.1.period, (odd_period_all H hl one_le_two ih.1).trans ih.2⟩
      rw [hη, Int.cast_natCast]
      exact (p3 p).2
end Generic

/-- p = sα for the model of the angle α. -/
theorem num_eq {c : XXZ.StringsIX.Resonance.Model} {α : ℝ} {J : ℕ} (hα : c.t = π * α) (hsJ : c.s = dimD α J) :
    (dimD α J : ℝ) * α = c.p := by
  have h1 := c.hp
  rw [hα, hsJ] at h1
  refine mul_right_cancel₀ Real.pi_ne_zero ?_
  linear_combination h1

/-! ### The extra site -/

section Extra
variable {n : ℕ} (c : XXZ.StringsIX.Resonance.Model) (α x₀ z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n)

/-- 𝒯_D(λ; ε, ζ; y) of 12_endpoints.tex:55-63: qtm_1 for D = 1, and for D ≥ 2 the eigenvalue of the fused column of dimension D on
the continued line, divided by the scalars of the temperature sites and by ∏_{j=1}^{D-1} φ(w - y - (D-2j)η). -/
def extT (D : ℕ) (lam : Fin n → ℂ) (ζ : ℝ) (ε y : ℂ) : ℂ :=
  Term.calT α x₀ (numT (atMid c x₀) (qtm (atMid c x₀) z n 1) B) D lam ζ ε y

/-- δ_*𝒯_D(λ; y) = [ε](𝒯_D(λ; ε, z; y) - 𝒯_D(λ; ε, -z; y)). -/
def extD (D : ℕ) (lam : Fin n → ℂ) (y : ℂ) : ℂ :=
  deriv (fun ε => extT c α x₀ z B D lam z ε y) 0 - deriv (fun ε => extT c α x₀ z B D lam (-z) ε y) 0

variable {c α x₀ z B} {J : ℕ} (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = dimD α J) (hx : x₀ ≠ 0)
include hs hα hsJ hx

/-- The scalar identities of the column for every choice of the continued line. -/
theorem extra_data (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∃ U, Term.TermData α J c.p z x₀ n U (qtm (atMid c x₀) z n)
    (redT n (qtm (atMid c x₀) z n)) (numT (atMid c x₀) (qtm (atMid c x₀) z n 1) B) := by
  have hw : (atMid c x₀).w = x₀ + π * Complex.I :=
    XXZ.StringsIX.Resonance.Model.returnModel_w c
      (by simpa [XXZ.StringsIX.Resonance.Opp.Primitive.shift] using hx)
  exact termData_of_three (c := atMid c x₀) hα hsJ hs.1 hw B (three_actual (atMid c x₀) z n B)

/-- **The identities at the extra site** (12_endpoints.tex:55-66, 145-196) for all λ near 0, ζ = ±z, and all y at which no factor
φ(w - y - mη) vanishes, w = x₀ + iπ, r = w - y: 𝒯_1 = qtm_1; at ε = 0 one has 𝒯_D = qtm_D for both signs of ζ; for ε near 0 (3.24)
holds with the multiplier φ(r-(D-1)η-ε)/φ(r-(D-1)η), and with s = D_{J_*}, γ = sζ/2, ε_* = (-1)^{pn},
𝒯_{s+1}(y) = φ(r+(s-1)η-ε)/φ(r+(s-1)η) 𝒯_{s-1}(y) + ε_* (e^{-γ} + e^{γ} F(r-ε)/F(r)) qtm_1(y+sη). -/
theorem extra_identities (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    (∀ (ζ : ℝ) (ε y : ℂ), extT c α x₀ z B 1 lam ζ ε y = qtm (atMid c x₀) z n 1 lam y) ∧
    ∀ ζ : ℝ, ζ = z ∨ ζ = -z → ∀ y : ℂ, Term.offW α x₀ y →
      (∀ D : ℕ, 1 ≤ D → extT c α x₀ z B D lam ζ 0 y = qtm (atMid c x₀) z n D lam y) ∧
      (∀ D : ℕ, 2 ≤ D → ∀ᶠ ε in 𝓝 (0:ℂ),
        extT c α x₀ z B D lam ζ ε (y - etaP α) * extT c α x₀ z B 2 lam ζ ε (y + ((D:ℂ) - 1) * etaP α) =
          extT c α x₀ z B (D+1) lam ζ ε y * extT c α x₀ z B 1 lam ζ ε (y + ((D:ℂ) - 2) * etaP α) +
            Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α - ε) /
              Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α) *
                extT c α x₀ z B (D-1) lam ζ ε (y - 2 * etaP α) * extT c α x₀ z B 1 lam ζ ε (y + D * etaP α)) ∧
      ∀ᶠ ε in 𝓝 (0:ℂ), extT c α x₀ z B (dimD α J + 1) lam ζ ε y =
        Raw.phiH (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α - ε) /
            Raw.phiH (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α) * extT c α x₀ z B (dimD α J - 1) lam ζ ε y +
          (-1) ^ (c.p * n) * (Complex.exp (-((dimD α J * ζ / 2 : ℝ) : ℂ)) + Complex.exp ((dimD α J * ζ / 2 : ℝ) : ℂ) *
            (Term.FF (dimD α J) (etaP α) (x₀ + π * Complex.I - y - ε) /
              Term.FF (dimD α J) (etaP α) (x₀ + π * Complex.I - y))) *
              qtm (atMid c x₀) z n 1 lam (y + dimD α J * etaP α) := by
  obtain ⟨U, H⟩ := extra_data hs hα hsJ hx z B
  have hn : epsS α c.p (fun _ : Fin n => 1) = (-1) ^ (c.p * n) := by unfold epsS; rw [downS_one]
  filter_upwards [H.base.nhds] with lam hl
  have one (ζ : ℝ) (ε y : ℂ) : extT c α x₀ z B 1 lam ζ ε y = qtm (atMid c x₀) z n 1 lam y := by
    unfold extT Term.calT; rw [Term.exD_one, div_one]; exact H.first lam hl ε ζ y
  refine ⟨one, fun ζ hζ y hy => ⟨fun D hD => ?_, fun D hD => H.three lam hl ζ hζ D hD y hy, ?_⟩⟩
  · rcases hD.eq_or_lt with rfl | h
    · exact one ζ 0 y
    · exact H.even lam hl ζ hζ D h y hy
  · rw [← hn]; exact H.last lam hl ζ hζ y hy

/-! ### The odd variation -/

/-- **The odd variation of the fusion relations** (12_endpoints.tex:183-210).  For all λ near 0 and all y at which no factor
φ(w - y - mη) vanishes, w = x₀ + iπ: δ_*𝒯_1 = 0, δ_*𝒯_D has the period 2πi, and qtm_D + e δ_*𝒯_D satisfies modulo e² the relation
(3.24) for D ≥ 2, the relation (3.21) for 1 ≤ v < D, and for 1 ≤ v < s = D_{J_*} the relation (4.29) with the variation of the end
weights at r = w - y + (v-1)η; γ = sz/2, ε_* = (-1)^{pn}, 𝒥(r) = (s/2) coth(s(r+(s-1)η)/2) (`Term.JJ`). -/
theorem odd_identities (hC : Complete α J) (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    let T := fun D => qtm (atMid c x₀) z n D lam
    let dT := fun D => extD c α x₀ z B D lam
    ∀ y : ℂ, Term.offW α x₀ y → dT 1 y = 0 ∧ (∀ D : ℕ, 1 ≤ D → dT D (y + 2 * π * Complex.I) = dT D y) ∧
      (∀ D : ℕ, 2 ≤ D →
        T D (y - etaP α) * T 2 (y + ((D:ℂ) - 1) * etaP α) =
          T (D+1) y * T 1 (y + ((D:ℂ) - 2) * etaP α) + T (D-1) (y - 2 * etaP α) * T 1 (y + D * etaP α) ∧
        dT D (y - etaP α) * T 2 (y + ((D:ℂ) - 1) * etaP α) + T D (y - etaP α) * dT 2 (y + ((D:ℂ) - 1) * etaP α) =
          dT (D+1) y * T 1 (y + ((D:ℂ) - 2) * etaP α) + dT (D-1) (y - 2 * etaP α) * T 1 (y + D * etaP α)) ∧
      (∀ D v : ℕ, 1 ≤ v → v < D →
        T D (y + v * etaP α) * T D (y - v * etaP α) =
          T (D+v) y * T (D-v) y + T v (y + D * etaP α) * T v (y - D * etaP α) ∧
        dT D (y + v * etaP α) * T D (y - v * etaP α) + T D (y + v * etaP α) * dT D (y - v * etaP α) =
          dT (D+v) y * T (D-v) y + T (D+v) y * dT (D-v) y +
            (dT v (y + D * etaP α) * T v (y - D * etaP α) + T v (y + D * etaP α) * dT v (y - D * etaP α))) ∧
      ∀ v : ℕ, 1 ≤ v → v < dimD α J →
        T (dimD α J + v) y = T (dimD α J - v) y +
          2 * (-1) ^ (c.p * n) * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) * T v (y + dimD α J * etaP α) ∧
        dT (dimD α J + v) y = dT (dimD α J - v) y +
          2 * (-1) ^ (c.p * n) * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) * dT v (y + dimD α J * etaP α) -
          2 * (-1) ^ (c.p * n) * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) *
            Term.JJ (dimD α J) (etaP α) (x₀ + π * Complex.I - y + ((v:ℂ) - 1) * etaP α) * T v (y + dimD α J * etaP α) := by
  obtain ⟨U, H⟩ := extra_data hs hα hsJ hx z B
  have hn : epsS α c.p (fun _ : Fin n => 1) = (-1) ^ (c.p * n) := by unfold epsS; rw [downS_one]
  have hp := num_eq hα hsJ
  filter_upwards [H.base.nhds] with lam hl
  intro T dT y hy
  have hP := H.branchP hl
  refine ⟨H.odd_one hl y, fun D hD => odd_period_all H hl hD hy,
    fun D hD => ⟨hP.three_zero hD hy, Term.Branch.odd_three hP (H.branchQ hl) hD hy⟩,
    fun D v h1 hv => ⟨H.base.plucker hl h1 hv y, odd_plucker_all H hl h1 hv hy⟩, fun v h1 hv => ⟨?_, ?_⟩⟩
  · have := H.base.closure hp hl h1 hv y
    rw [hn, Complex.ofReal_cosh] at this
    exact this
  · rw [← hn]; exact odd_closure_all H hl hC hp h1 hv hy

/-- **The variations in the closed strips** (12_endpoints.tex:212-216). For all λ near 0 and every length D_i of the table, on the
closed strip |Im y - φ_{D_i}| ≤ πc_i the denominator ∏_j φ(w - y - (D_i-2j)η) of the extra site and qtm_{D_i} do not vanish, and
δ_* log 𝒯_{D_i} = δ_*𝒯_{D_i}/qtm_{D_i} is holomorphic and bounded, with one bound for all rows. -/
theorem odd_strips (hC : Complete α J) (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    ∃ M : ℝ, ∀ i : ℕ, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c →
      ∏ j ∈ Finset.Icc 1 (dimD α i - 1), Raw.phiH (x₀ + π * Complex.I - y - ((dimD α i : ℂ) - 2 * (j:ℂ)) * etaP α) ≠ 0 ∧
      qtm (atMid c x₀) z n (dimD α i) lam y ≠ 0 ∧
      DifferentiableAt ℂ (fun y => extD c α x₀ z B (dimD α i) lam y / qtm (atMid c x₀) z n (dimD α i) lam y) y ∧
      ‖extD c α x₀ z B (dimD α i) lam y / qtm (atMid c x₀) z n (dimD α i) lam y‖ ≤ M := by
  obtain ⟨U, H⟩ := extra_data hs hα hsJ hx z B
  have hA := hC.toAdm
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, hA.one_le⟩
  filter_upwards [H.base.good hC.isLen hk] with lam ⟨hl, hG⟩
  obtain ⟨M, S⟩ := H.strips hl hC hG
  refine ⟨M, fun i h1 h2 y hy => ?_⟩
  have e (y : ℂ) : extD c α x₀ z B (dimD α i) lam y / qtm (atMid c x₀) z n (dimD α i) lam y =
      Term.GT α J x₀ z (qtm (atMid c x₀) z n) (numT (atMid c x₀) (qtm (atMid c x₀) z n 1) B) lam (dimD α i)
        (y - phD α i * Complex.I) := by
    unfold Term.GT; rw [phL_dim h1 h2, sub_add_cancel]; rfl
  have hy' : |(y - phD α i * Complex.I).im| ≤ π * (row α i).c := by simpa using hy
  refine ⟨Term.exD_ne hA h1 h2 x₀ hy, ?_, ?_, ?_⟩
  · rw [H.T_Tr hl (Term.dimD_two h1)]; exact (H.base.strip_exp hA hk hl hG (Fit.dim h1 h2) hy).2.1
  · simp only [e]
    exact DifferentiableAt.comp (f := fun y => y - phD α i * Complex.I) y (S.diff i h1 h2 _ hy') (by fun_prop)
  · rw [e]; exact S.bdd i h1 h2 _ hy'

/-- **The terminal equation for the finite chain** (12_endpoints.tex:217-234). For all λ near 0 there are bounded continuous
functions δ_*l_j, δ_*h_j, j = 1, …, J_*, such that
* at every x ≠ x₀, x ≠ ±Re λ_i/2 they are the differences at the fields z and -z of the ε-derivatives at ε = 0 of the logarithms
  of the quotients F_uF_{D+v}/(F_v(x+iπd)F_v(x-iπd)) (j < J_*), ε_* F_u/F_v (j = J_*) for e^{l_j}, and
  F_D(x+iπc)F_D(x-iπc)/(F_v(x+iπd)F_v(x-iπd)) for e^{h_j}, F_D(x) = 𝒯_D(x + iφ_D);
* δ_*l = 𝒦δ_*h, and at every real x, with q = e^{l_j} at the displacement λ, γ = sz/2: δ_*h_j = q/(1+q) δ_*l_j for j < J_*, and
  δ_*h_{J_*} = (2 cosh(γ) q + 2q²)/(1 + 2 cosh(γ) q + q²) δ_*l_{J_*} + B_*, B_*(x) = -2 sinh(γ) q/(1 + 2 cosh(γ) q + q²) (s/2)
  tanh(s(x₀-x)/2);
* δ_* log 𝒯_2(0) = (s_α * δ_*h_1)(0). -/
theorem terminal_rows (hC : Complete α J) (z : ℝ) (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    ∃ dl dh : Tay.TabC J,
      (∀ (i : Fin J) (x : ℝ), x ≠ x₀ → (∀ ν, x ≠ (lam ν).re / 2 ∧ x ≠ -((lam ν).re / 2)) →
        dl i x =
          logDeriv (fun ε => quoL α J c.p (fun _ : Fin n => 1) (fun D lam y => extT c α x₀ z B D lam z ε y) (i+1) lam x) 0 -
          logDeriv (fun ε => quoL α J c.p (fun _ : Fin n => 1) (fun D lam y => extT c α x₀ z B D lam (-z) ε y) (i+1) lam x) 0 ∧
        dh i x =
          logDeriv (fun ε => quoH α (fun D lam y => extT c α x₀ z B D lam z ε y) (i+1) lam x) 0 -
          logDeriv (fun ε => quoH α (fun D lam y => extT c α x₀ z B D lam (-z) ε y) (i+1) lam x) 0) ∧
      dl = Tay.KC α J dh ∧
      (∀ (i : Fin J) (x : ℝ),
        let q := elP α J c.p (fun _ : Fin n => 1) (fun _ => 0) (redT n (qtm (atMid c x₀) z n)) (i+1) lam x
        dh i x = Term.qfP α z (i+1) q * dl i x + if (i:ℕ) + 1 = J then Term.BsP α J z x₀ q x else 0) ∧
      logDeriv (fun ε => extT c α x₀ z B 2 lam z ε 0) 0 - logDeriv (fun ε => extT c α x₀ z B 2 lam (-z) ε 0) 0 =
        ∫ y : ℝ, (sP α (0 - y) : ℂ) * Tay.rowC 1 dh y := by
  obtain ⟨U, H⟩ := extra_data hs hα hsJ hx z B
  filter_upwards [H.terminal hC (num_eq hα hsJ) hx] with lam h
  refine ⟨_, _, fun i x h1 h2 => ⟨h.var_l i x ⟨h1, h2⟩, h.var_h i x ⟨h1, h2⟩⟩, h.kernel, h.rows, h.value.trans ?_⟩
  rw [Tay.ellC_apply, Tay.cvC_sM hC.pos]

end Extra

#print axioms extra_identities
#print axioms odd_identities
#print axioms odd_strips
#print axioms terminal_rows
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
