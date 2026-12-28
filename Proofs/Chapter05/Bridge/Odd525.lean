import Bridge.Premises
import Bridge.Column
import Bridge.Uncond
import StringsIX.FreeIXTaylor
import StringsIX.HighestIXTotal

/-!
(5.25) and (5.24) for the finite chain, from the scalar identities of the column with one extra site.

StringsIX proves (`odd_taylor`, FreeIXTaylor.lean) that the derivatives of b ↦ μ_0 - μ_s at b = 0, x₀ ≠ 0, are the mixed
derivatives of the logarithm of the eigenvalue `Highest.Branch` of the column with n temperature pairs and one extra site of
highest weight ε/2 at x₀ + iπ, the values at z and -z subtracted (12_endpoints.tex:38-71).  Here this is brought into the form of
`Plane.Term.OddTaylor`.

* `oddTaylor_of_branch`: a factor of N_2 that is the same for z and -z cancels.
* `raw_one`, `numT_two`: the component N_2 of the unnormalized column is scale(ε)·norm·Λ(ε,λ) with the eigenvalue Λ.
* `oddTaylor_of_termData`, `returns524_of_termData`: (5.25) and (5.24) for all b and one z, if the numerators `numT` of the chain
  have the scalar identities `Plane.Term.TermData` for all x₀ ≠ 0 and all n.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Plane Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch Param Vec Space distinguished normPair)
open XXZ.StringsIX.Highest.Ends
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid atMid_line odd_taylor returns)
open XXZ.StringsIX.QtmClose (weights shift_physical shift_nonzero shift_eta)
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature)

/-! ### The derivatives of the eigenvalue at the extra site -/

section Leading
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem leading_reg {F : ℂ × E → ℂ} (h : AnalyticAt ℂ F 0) : AnalyticAt ℂ (XXZ.StringsIX.Projected.leading F) 0 := by
  have e : XXZ.StringsIX.Projected.leading F =ᶠ[𝓝 0] fun b => Jets.partialAt ((1:ℂ),(0:E)) F (0,b) := by
    have h1 : Tendsto (fun b : E => ((0:ℂ),b)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h1.eventually h.eventually_analyticAt] with b hb
    have h2 : HasDerivAt (fun y : ℂ => (y,b)) ((1:ℂ),(0:E)) 0 := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const _ _)
    exact (hb.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℂ) h2).deriv
  refine AnalyticAt.congr ?_ e.symm
  exact (Jets.partial_analytic h _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem mixed_real {n : ℕ} {G₁ G₂ : (Fin n → ℂ) → ℂ} (h₁ : AnalyticAt ℂ G₁ 0) (h₂ : AnalyticAt ℂ G₂ 0) :
    Taylor.mixed n (fun β : Fin n → ℝ => G₁ (fun i => (β i : ℂ)) - G₂ fun i => (β i : ℂ)) =
      Jets.mixed direction Finset.univ G₁ 0 - Jets.mixed direction Finset.univ G₂ 0 := by
  have r : ∀ {G : (Fin n → ℂ) → ℂ}, AnalyticAt ℂ G 0 → Taylor.Reg n G := fun h =>
    Taylor.Reg.of_differentiable (h.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  have e := Taylor.mixed_ofReal (r (h₁.sub h₂))
  refine e.trans ?_
  rw [← mixed_eq h₁, ← mixed_eq h₂]
  have h3 := Taylor.mixed_add (r h₁) (r h₂).neg
  have h4 := Taylor.mixed_clm (-ContinuousLinearMap.id ℂ ℂ) (r h₂)
  have h5 : Taylor.mixed n (fun β => -G₂ β) = -Taylor.mixed n G₂ := h4
  rw [h5, ← sub_eq_add_neg] at h3
  rw [← h3]
  exact Taylor.mixed_congr (Eventually.of_forall fun β => sub_eq_add_neg _ _)
end Leading

section Taylor525
variable {n : ℕ} {c : XXZ.StringsIX.Resonance.Model} {α x₀ z : ℝ} {J : ℕ}

theorem value_regular (v : Branch c z n) : ∀ᶠ b in 𝓝 (0 : Variables n),
    DifferentiableAt ℂ (fun ε : ℂ => v.value (ε,b)) 0 ∧ v.value (0,b) ∈ Complex.slitPlane := by
  have h1 : Tendsto (fun b : Variables n => ((0:ℂ),b)) (𝓝 0) (𝓝 (0 : Param n)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have h2 : v.value 0 ∈ Complex.slitPlane := by
    rw [v.value_zero]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  filter_upwards [h1.eventually v.value_analytic.eventually_analyticAt,
    h1.eventually (v.value_analytic.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h2))] with b a1 a2
  have a3 : DifferentiableAt ℂ (fun ε : ℂ => ((ε,b) : Param n)) 0 := by fun_prop
  exact ⟨DifferentiableAt.comp (g := v.value) (0:ℂ) a1.differentiableAt a3, a2⟩

/-- A factor that does not depend on the source cancels in δ_* log 𝒯_2. -/
theorem logDeriv_factor {g C f : ℂ → ℂ} {E : ℂ} (hE : E ≠ 0) (h : ∀ᶠ ε in 𝓝 0, g ε = C ε * f ε) (hC : DifferentiableAt ℂ C 0)
    (hC0 : C 0 ≠ 0) (hf : DifferentiableAt ℂ f 0) (hf0 : f 0 ∈ Complex.slitPlane) :
    logDeriv (fun ε => g ε / E) 0 = logDeriv C 0 + deriv (fun ε => Complex.log (f ε)) 0 := by
  have h1 : HasDerivAt (fun ε => g ε / E) ((deriv C 0 * f 0 + C 0 * deriv f 0) / E) 0 :=
    ((hC.hasDerivAt.mul hf.hasDerivAt).div_const E).congr_of_eventuallyEq (h.mono fun ε e => by
      change g ε / E = (C * f) ε / E; rw [e]; rfl)
  have hn : f 0 ≠ 0 := Complex.slitPlane_ne_zero hf0
  rw [logDeriv_apply, h1.deriv, (hf.hasDerivAt.clog hf0).deriv, h.self_of_nhds, logDeriv_apply]
  field_simp

theorem dlogT_branch {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ} {lam : Fin n → ℂ} {b : Variables n} {v : Branch c z n}
    {u : Branch c (-z) n} {C : ℂ → ℂ} (hx : x₀ ≠ 0) (hC : DifferentiableAt ℂ C 0) (hC0 : C 0 ≠ 0)
    (h1 : ∀ᶠ ε in 𝓝 0, N 2 lam ε z 0 = C ε * v.value (ε,b)) (h2 : ∀ᶠ ε in 𝓝 0, N 2 lam ε (-z) 0 = C ε * u.value (ε,b))
    (hv : DifferentiableAt ℂ (fun ε : ℂ => v.value (ε,b)) 0 ∧ v.value (0,b) ∈ Complex.slitPlane)
    (hu : DifferentiableAt ℂ (fun ε : ℂ => u.value (ε,b)) 0 ∧ u.value (0,b) ∈ Complex.slitPlane) :
    Term.dlogT α x₀ z N lam = XXZ.StringsIX.Projected.leading (fun p => Complex.log (v.value p)) b -
      XXZ.StringsIX.Projected.leading (fun p => Complex.log (u.value p)) b := by
  have hE : Term.exD α x₀ 2 0 ≠ 0 := (Term.offW.of_re (by simpa using hx.symm)).exD_ne 2
  have e1 := logDeriv_factor (g := fun ε => N 2 lam ε z 0) hE h1 hC hC0 hv.1 hv.2
  have e2 := logDeriv_factor (g := fun ε => N 2 lam ε (-z) 0) hE h2 hC hC0 hu.1 hu.2
  unfold Term.dlogT Term.calT XXZ.StringsIX.Projected.leading
  rw [e1, e2]
  ring

theorem toBeta_lamT (hα : c.t = π * α) (β : Fin n → ℝ) : toBeta (weights c) (Term.lamT α β) = fun i => (β i : ℂ) := by
  have h0 := shift_nonzero c
  have h1 : (weights c).s (weights c).η = Complex.I * (Real.sin (π*α) : ℝ) := by
    change Complex.sinh (Complex.I * (c.t : ℂ)) = _
    rw [mul_comm, Complex.sinh_mul_I, ← hα, Complex.ofReal_sin, mul_comm]
  funext i
  unfold toBeta Term.lamT
  rw [h1] at h0 ⊢
  field_simp
  exact mul_div_cancel_left₀ _ (right_ne_zero_of_mul h0)

/-- **The second clause of (5.25)**, from the identity of the numerator N_2 with the eigenvalue of `Highest.Branch` up to a factor
C(λ,ε) that is the same for z and -z.  StringsIX proves the limit L → ∞ of the finite chain (`odd_taylor`). -/
theorem oddTaylor_of_branch (hs : c.strip) (hα : c.t = π * α) (hc : BergamaschiChen (linkTemperature 0 z (Real.cos c.t)))
    (H : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n : ℕ, ∃ (v : Branch (atMid c x₀) z n) (u : Branch (atMid c x₀) (-z) n)
      (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ),
      Term.TermData α J c.p z x₀ n U T Tr N ∧ ∃ C : (Fin n → ℂ) → ℂ → ℂ, ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
        DifferentiableAt ℂ (C lam) 0 ∧ C lam 0 ≠ 0 ∧
          (∀ᶠ ε in 𝓝 0, N 2 lam ε z 0 = C lam ε * v.value (ε, toBeta (weights c) lam)) ∧
            ∀ᶠ ε in 𝓝 0, N 2 lam ε (-z) 0 = C lam ε * u.value (ε, toBeta (weights c) lam)) :
    Term.OddTaylor α J c.p z fun b w => returns c b z w := by
  intro x₀ hx n
  obtain ⟨v, u, U, T, Tr, N, hN, C, h⟩ := H x₀ hx n
  refine ⟨U, T, Tr, N, hN, ?_⟩
  have l : ∀ {ζ : ℝ} (v : Branch (atMid c x₀) ζ n),
      AnalyticAt ℂ (XXZ.StringsIX.Projected.leading (fun p => Complex.log (v.value p))) (0 : Variables n) := fun v =>
    leading_reg (v.value_analytic.clog (by rw [v.value_zero]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)))
  have hb : Tendsto (fun lam : Fin n → ℂ => toBeta (weights c) lam) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := weights c) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have key : (fun β : Fin n → ℝ => Term.dlogT α x₀ z N (Term.lamT α β)) =ᶠ[𝓝 0] fun β : Fin n → ℝ =>
      XXZ.StringsIX.Projected.leading (fun p => Complex.log (v.value p)) (fun i => (β i : ℂ)) -
        XXZ.StringsIX.Projected.leading (fun p => Complex.log (u.value p)) fun i => (β i : ℂ) := by
    filter_upwards [(Term.lamT_tendsto α).eventually h, (hb.comp (Term.lamT_tendsto α)).eventually (value_regular v),
      (hb.comp (Term.lamT_tendsto α)).eventually (value_regular u)] with β h1 h2 h3
    obtain ⟨a1, a2, a3, a4⟩ := h1
    have e := toBeta_lamT (n := n) hα β
    simp only [Function.comp_apply] at h2 h3
    rw [e] at a3 a4 h2 h3
    exact dlogT_branch hx a1 a2 a3 a4 h2 h3
  rw [Taylor.mixed_congr key, mixed_real (l v) (l u)]
  exact odd_taylor hs hx hc v u
end Taylor525


section Numerators
variable {n : ℕ}

/-- The matrix elements of one step at the extra site. -/
theorem entry_one (c : XXZ.StringsIX.Resonance.Model) (e v : ℂ) :
    entry c e v 1 0 0 = step c e v false false ∧ entry c e v 1 0 1 = step c e v false true ∧
      entry c e v 0 1 0 = step c e v true false ∧ entry c e v 0 1 1 = step c e v true true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [entry, basis, word, act]

/-- At height one the unnormalized column with the extra site is the operator of `Highest.Branch` up to the scalar of the site and
of the pairs. -/
theorem raw_one (c : XXZ.StringsIX.Resonance.Model) (z : ℝ) (b : Variables n) {e : ℂ} (he : c.scale e ≠ 0) (w : Vec c n)
    (i : Space c n) : raw c e ((c.w-e)/2) (shifted (weights c) (shift (weights c) b) 1 0) w i z 1 =
      c.scale e * normPair c n * XXZ.StringsIX.Highest.joint c z (e,b) w i := by
  have h (x y : Bool) (l : Fin c.s) : step c e ((c.w-e)/2) x y i.1 l = c.scale e * c.highest (x,y) e i.1 l := by
    rw [actual, mul_inv_cancel_left₀ he]
  obtain ⟨e1, e2, e3, e4⟩ := entry_one c e ((c.w-e)/2)
  have hn := XXZ.StringsIX.Highest.normPair_ne c n
  have t (k j : ℕ) (l : Fin c.s) : thermalStep c 1 k (shifted (weights c) (shift (weights c) b) 1 0) w l j i.2 =
      ordered (weights c).s 1 (weights c).η (shifted (weights c) (shift (weights c) b) 1 0) (pairs n)
        (Step61.Site.Fusion.Spin.slot k fun y => w (l,y)) j i.2 := by
    rw [shift_eta]; rfl
  have w0 : XXZ.StringsIX.Highest.weight z false = twist z 1 := by
    simp [XXZ.StringsIX.Highest.weight, twist]
  have w1 : XXZ.StringsIX.Highest.weight z true = twist z 1 * Complex.exp z := by
    simp only [XXZ.StringsIX.Highest.weight, twist, ite_true, Nat.cast_one, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  unfold raw close XXZ.StringsIX.Highest.joint XXZ.StringsIX.Highest.half
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, t,
    w0, w1, Nat.sub_zero, Nat.sub_self, e1, e2, e3, e4, h, pow_zero, pow_one, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

/-- **The numerators N_D(λ, ε, ζ, y)** of `Plane.Term.TermData` for the finite chain: N_1 = qtm_1, and for D ≥ 2 the
unnormalized fused column of dimension D with n temperature pairs and one extra site of highest weight ε/2, applied to the
continued line `B ζ`, read at the highest weight and the first word of the pairs. -/
def numT (c : XXZ.StringsIX.Resonance.Model) (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (D : ℕ) (lam : Fin n → ℂ)
    (ε : ℂ) (ζ : ℝ) (y : ℂ) : ℂ :=
  if D = 1 then T₁ lam y else
    raw c ε ((c.w - y - ((D:ℂ)-2) * c.eta 0 - ε)/2)
      (shifted (weights c) (shift (weights c) (toBeta (weights c) lam)) (D-1) y)
      ((B ζ).line (ε, toBeta (weights c) lam)) (distinguished c n) ζ (D-1)

theorem numT_two (c : XXZ.StringsIX.Resonance.Model) (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ)
    {ε : ℂ} (hε : c.scale ε ≠ 0) (ζ : ℝ) :
    numT c T₁ B 2 lam ε ζ 0 = c.scale ε * normPair c n * (B ζ).value (ε, toBeta (weights c) lam) := by
  have e : (c.w - 0 - (((2:ℕ):ℂ)-2) * c.eta 0 - ε)/2 = (c.w-ε)/2 := by push_cast; ring
  unfold numT
  rw [ite_eq_right (by decide), e]
  exact raw_one c ζ _ hε _ _

variable {c : XXZ.StringsIX.Resonance.Model} {α z : ℝ} {J : ℕ}

/-- **The second clause of (5.25) from the scalar identities** `TermData` of the numerators `numT` of the finite chain. -/
theorem oddTaylor_of_termData (hs : c.strip) (hα : c.t = π * α) (hc : BergamaschiChen (linkTemperature 0 z (Real.cos c.t)))
    (H : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n : ℕ, ∃ (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) (U : Set (Fin n → ℂ))
      (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ), Term.TermData α J c.p z x₀ n U T Tr (numT (atMid c x₀) (T 1) B)) :
    Term.OddTaylor α J c.p z fun b w => returns c b z w := by
  refine oddTaylor_of_branch hs hα hc fun x₀ hx n => ?_
  obtain ⟨B, U, T, Tr, hN⟩ := H x₀ hx n
  have h0 : (atMid c x₀).scale 0 ≠ 0 := by
    rw [XXZ.StringsIX.Resonance.Model.scale_zero]; exact (atMid c x₀).bulk_ne
  have h1 := (atMid c x₀).a_scale.continuousAt.eventually_ne h0
  exact ⟨B z, B (-z), U, T, Tr, _, hN, fun _ ε => (atMid c x₀).scale ε * normPair (atMid c x₀) n, Eventually.of_forall fun lam =>
    ⟨(atMid c x₀).a_scale.differentiableAt.mul_const _, mul_ne_zero h0 (XXZ.StringsIX.Highest.normPair_ne _ n),
      h1.mono fun ε h => numT_two _ _ B lam h z, h1.mono fun ε h => numT_two _ _ B lam h (-z)⟩⟩

/-- **(5.24) for the finite chain, all b, from `TermData`** for the numerators `numT` at the given z. -/
theorem returns524_of_termData (hC : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (H : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n : ℕ, ∃ (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) (U : Set (Fin n → ℂ))
      (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ), Term.TermData α J c.p z x₀ n U T Tr (numT (atMid c x₀) (T 1) B)) (b : ℝ) :
    Returns524 c α J b z :=
  returns524_of_oddTaylor hC hs hα hsJ (fun b => temperatures z _ b) (oddTaylor_of_termData hs hα (temperatures z _ 0) H) b
end Numerators

#print axioms raw_one
#print axioms oddTaylor_of_branch
#print axioms oddTaylor_of_termData
#print axioms returns524_of_termData
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
