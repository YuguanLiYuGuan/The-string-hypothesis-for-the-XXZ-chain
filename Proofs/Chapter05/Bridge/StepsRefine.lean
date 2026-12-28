import Bridge.StepsAngleTerm
import Bridge.StepsLocal
import Bridge.StepsAxisResp

/-!
Three statements of Sections 3 to 5 for the chains in the exact form of the paper; there is no premise on the chain.

* `extra_identities_unif`: the relations (3.24) at the extra site and the relation for 𝒯_{s+1} hold for all (ε,λ) in one
  neighbourhood of 0, simultaneously in ζ = ±z, y and D (12_endpoints.tex:55-66, 145-196).  In `extra_identities` the
  neighbourhood of ε may depend on y and D.
* `returns_mirror`, `returns_mirror_sum`: the returns on the reverse pass have the same means as those on the forward pass, and
  their sum is μ_a(w;b,z) (11_resonance.tex:116-117).
* `response_unique_complex`: the equation u = 𝒦(q(b)u) + f has at most one bounded continuous solution, so the solution u(b) of
  `respond_coeff_isotropic`, `respond_coeff_easyAxis` is the only one (07_thermal.tex:123-125).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps

/-! ### The extra site -/

section Site
open Plane Src Fus Rows Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch Param distinguished)
open XXZ.StringsIX.Highest.Ends
open XXZ.StringsIX.Highest.Join (scalar_fusion)
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid)
open XXZ.StringsIX.QtmClose (weights shift_eta)
open XXZ.StringsIX.Terminal (orbit)

variable {n : ℕ} {c : XXZ.StringsIX.Resonance.Model} {α x₀ : ℝ} {J : ℕ}

local notation "c'" => atMid c x₀

set_option maxHeartbeats 800000 in
/-- **`extra_identities` with one neighbourhood for all y and D** (12_endpoints.tex:55-66, 145-196): for all (ε,λ) near 0, ζ = ±z
and all y at which no factor φ(w - y - mη) vanishes, (3.24) holds with its multiplier for every D ≥ 2, and 𝒯_{s+1} has the
relation of the last row, s = D_{J_*}. -/
theorem extra_identities_unif (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = dimD α J) (hx : x₀ ≠ 0) (z : ℝ)
    (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) : ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 0,
    ∀ ζ : ℝ, ζ = z ∨ ζ = -z → ∀ y : ℂ, Term.offW α x₀ y →
      (∀ D : ℕ, 2 ≤ D →
        extT c α x₀ z B D p.2 ζ p.1 (y - etaP α) * extT c α x₀ z B 2 p.2 ζ p.1 (y + ((D:ℂ) - 1) * etaP α) =
          extT c α x₀ z B (D+1) p.2 ζ p.1 y * extT c α x₀ z B 1 p.2 ζ p.1 (y + ((D:ℂ) - 2) * etaP α) +
            Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α - p.1) /
              Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α) *
                extT c α x₀ z B (D-1) p.2 ζ p.1 (y - 2 * etaP α) * extT c α x₀ z B 1 p.2 ζ p.1 (y + D * etaP α)) ∧
      extT c α x₀ z B (dimD α J + 1) p.2 ζ p.1 y =
        Raw.phiH (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α - p.1) /
            Raw.phiH (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α) * extT c α x₀ z B (dimD α J - 1) p.2 ζ p.1 y +
          (-1) ^ (c.p * n) * (Complex.exp (-((dimD α J * ζ / 2 : ℝ) : ℂ)) + Complex.exp ((dimD α J * ζ / 2 : ℝ) : ℂ) *
            (Term.FF (dimD α J) (etaP α) (x₀ + π * Complex.I - y - p.1) /
              Term.FF (dimD α J) (etaP α) (x₀ + π * Complex.I - y))) *
              qtm (atMid c x₀) z n 1 p.2 (y + dimD α J * etaP α) := by
  have hw : (atMid c x₀).w = x₀ + π * Complex.I :=
    XXZ.StringsIX.Resonance.Model.returnModel_w c
      (by simpa [XXZ.StringsIX.Resonance.Opp.Primitive.shift] using hx)
  have hsJ' : (atMid c x₀).s = dimD α J := hsJ
  have he : (atMid c x₀).eta 0 = etaP α := by
    rw [← shift_eta]
    change Complex.I * (c.t:ℂ) = ((π*α:ℝ):ℂ) * Complex.I
    rw [hα, mul_comm]
  have hn : epsS α c.p (fun _ : Fin n => 1) = (-1) ^ (c.p * n) := by unfold epsS; rw [downS_one]
  have h2 : 2 ≤ (c').s := XXZ.StringsIX.Resonance.Model.two_le _
  have hb : Tendsto (fun lam : Fin n → ℂ => toBeta (weights c') lam) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := weights c') n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have h0 : Tendsto (fun p : ℂ × (Fin n → ℂ) => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
  have hq : Tendsto (fun p : ℂ × (Fin n → ℂ) => ((p.1, toBeta (weights c') p.2) : Param n)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto (0 : ℂ × (Fin n → ℂ))).prodMk_nhds (hb.comp h0)
  have key : ∀ ζ : ℝ, ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 0, (∀ y, qtm c' z n 1 p.2 y = vacT c' p.2 y) →
      ∀ y : ℂ, Term.offW α x₀ y → (∀ D : ℕ, 2 ≤ D → Three c' (qtm c' z n 1) B p.2 p.1 ζ D y) ∧
        Term.calT α x₀ (numT c' (qtm c' z n 1) B) (dimD α J + 1) p.2 ζ p.1 y =
          Term.mulR (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α) p.1 *
              Term.calT α x₀ (numT c' (qtm c' z n 1) B) (dimD α J - 1) p.2 ζ p.1 y +
            epsS α c.p (fun _ : Fin n => 1) *
              Term.endW (dimD α J) (etaP α) ((dimD α J * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I - y) p.1 *
                qtm c' z n 1 p.2 (y + dimD α J * etaP α) := by
    intro ζ
    filter_upwards [hq.eventually (((B ζ).selected.and (scalar_fusion (B ζ))).and (B ζ).sector)] with p hp h1 y hy
    obtain ⟨⟨hsel, hf⟩, hsec⟩ := hp
    refine ⟨fun D hD => three_point B h1 hsel.normalized hf hD y, ?_⟩
    have E : ∀ (m : ℕ) (y : ℂ), Term.exD α x₀ (m+1) y = orbit m ((c').eta 0) ((c').w-y) := fun m y => by rw [exD_orbit, he, hw]
    have hr := hy.exD_ne ((c').s+1)
    rw [E] at hr
    have h := numT_last c' hs.1 (qtm c' z n 1) B p.2 p.1 ζ y h1 hsec hsel.normalized hr
    have e1 : (((c').s * ζ / 2 : ℝ) : ℂ) = ((c').s:ℂ) * ζ / 2 := by push_cast; ring
    unfold Term.calT epsS
    rw [← hsJ', ← he, ← hw, downS_one, e1, E, show (c').s - 1 = (c').s - 2 + 1 by omega, E,
      ← show (c').s - 1 = (c').s - 2 + 1 by omega]
    exact h
  have fin : ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 0, ∀ ζ : ℝ, ζ = z ∨ ζ = -z → ∀ y : ℂ, Term.offW α x₀ y →
      (∀ D : ℕ, 2 ≤ D → Three c' (qtm c' z n 1) B p.2 p.1 ζ D y) ∧
        Term.calT α x₀ (numT c' (qtm c' z n 1) B) (dimD α J + 1) p.2 ζ p.1 y =
          Term.mulR (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α) p.1 *
              Term.calT α x₀ (numT c' (qtm c' z n 1) B) (dimD α J - 1) p.2 ζ p.1 y +
            epsS α c.p (fun _ : Fin n => 1) *
              Term.endW (dimD α J) (etaP α) ((dimD α J * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I - y) p.1 *
                qtm c' z n 1 p.2 (y + dimD α J * etaP α) := by
    filter_upwards [key z, key (-z), h0.eventually (qtm_vac c' z n)] with p g1 g2 g3 ζ hζ y hy
    rcases hζ with rfl | rfl
    exacts [g1 g3 y hy, g2 g3 y hy]
  filter_upwards [fin] with p g ζ hζ y hy
  obtain ⟨a1, a2⟩ := g ζ hζ y hy
  refine ⟨fun D hD => (a1 D hD).calT hw he hD hy, ?_⟩
  rw [← hn]
  exact a2

end Site

/-! ### The reverse pass -/

section Reverse
open scoped Matrix.Norms.L2Operator Matrix
open XXZ.AnnalsGibbs.Product Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster
open Step61.Site.Fusion.Spin.Pass

variable {c : XXZ.StringsIX.Resonance.Model}

/-- **The returns on the reverse pass have the same means** (11_resonance.tex:116-117): `c.array r a` are the translates of the
returns O_{a,l} on the forward (r = `false`) and on the reverse pass (r = `true`). -/
theorem returns_mirror (a : Bool) (b z Δ : ℝ) :
    bulkMean (freeExponent b z Δ) (c.array true a) = c.localSeries a b z Δ := by
  obtain ⟨C, γ, -, hγ, hc⟩ := clusters b z Δ
  have h2 := hc.self_of_nhds.1 (c.localOps false a) (c.local_charge false a)
  rw [← c.translated_array] at h2
  refine bulk_unique (X := c.localOps true a) hγ (fun n k i => ?_) (c.reflected_one h2)
  rw [c.translated_array]
  exact translates_inserted true _ n k i

/-- The sum over the lengths on the reverse pass is μ_a(w;b,z). -/
theorem returns_mirror_sum (hs : c.strip) (a : Bool) (b z Δ : ℝ) :
    HasSum (bulkMean (freeExponent b z Δ) (c.array true a)) (c.mu a b z Δ) := by
  obtain ⟨B, γ, -, -, h⟩ := returns_sum hs a b z Δ
  rwa [returns_mirror]

end Reverse

/-! ### Uniqueness of the bounded response -/

section Unique
open scoped BoundedContinuousFunction
open Column (KOpC)

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {z : ℝ}

set_option maxHeartbeats 800000 in
/-- A real part (L = re) or imaginary part (L = im) of 𝒦(qu) for real q. -/
theorem kop_part (L : ℂ →L[ℝ] ℝ) {q : ℕ → X → ℝ} {u : ℕ → X → ℂ} (hq : ∀ i, Continuous (q i))
    (hq1 : ∀ i y, |q i y| ≤ 1) (hu : ∀ i, Continuous (u i)) {C : ℝ} (hC : ∀ i x, ‖u i x‖ ≤ C) (j : ℕ) (x : X) :
    L (KOpC μ M.S.s (fun i y => (q i y : ℂ) * u i y) j x) = KOp μ M.S.s (fun i y => q i y * L (u i y)) j x := by
  have h0 (w : ℕ → X → ℂ) (y : X) : (if j = 1 then (0:ℂ) else w (j-1) y) + w (j+1) y =
      (if j = 1 then (0:ℝ) else 1) • w (j-1) y + w (j+1) y := by split_ifs <;> simp
  rw [Column.KOpC_eq, HalfKernel.cv, ← L.integral_comp_comm]
  · unfold KOp
    rw [convolution_def]
    change _ = ∫ t, M.S.s t * _ ∂μ
    rw [M.S.integral_ν]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have e (i : ℕ) (y : X) : L ((q i y : ℂ) * u i y) = q i y * L (u i y) := by
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    change M.S.s y • L ((if j = 1 then (0:ℂ) else (q (j-1) (x-y) : ℂ) * u (j-1) (x-y)) + (q (j+1) (x-y) : ℂ) * u (j+1) (x-y)) =
      M.S.s y * ((if j = 1 then (0:ℝ) else q (j-1) (x-y) * L (u (j-1) (x-y))) + q (j+1) (x-y) * L (u (j+1) (x-y)))
    rw [smul_eq_mul, map_add, e]
    by_cases h : j = 1
    · simp only [h, ite_true, map_zero]
    · simp only [h, ite_false, e]
  · have hb (i : ℕ) (y : X) : ‖(q i y : ℂ) * u i y‖ ≤ C := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |q i y| * ‖u i y‖ ≤ 1 * ‖u i y‖ := mul_le_mul_of_nonneg_right (hq1 i y) (norm_nonneg _)
        _ ≤ C := by rw [one_mul]; exact hC i y
    have hc (i : ℕ) : Continuous fun y => (q i y : ℂ) * u i y := (Complex.continuous_ofReal.comp (hq i)).mul (hu i)
    simp only [h0 (fun i y => (q i y : ℂ) * u i y)]
    refine Integrable.of_bound (C := C + C) (Continuous.aestronglyMeasurable (by
      have h1 := hc (j-1); have h2 := hc (j+1); fun_prop)) (.of_forall fun y => ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ (hb _ _))
    rw [norm_smul]
    refine le_trans ?_ (hb (j-1) (x - y))
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    split_ifs <;> simp

set_option maxHeartbeats 800000 in
/-- **Bounded continuous solutions of u = 𝒦(q(b)u) + f are unique**, q(b) = h'(l(b)) for the solution l(b) of (4.2), (4.4). -/
theorem response_unique_complex {b : ℝ} {l : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l) {f u u' : ℕ → X → ℂ}
    (hc : ∀ i, Continuous (u i)) (hb : ∃ C, ∀ i x, ‖u i x‖ ≤ C) (hc' : ∀ i, Continuous (u' i)) (hb' : ∃ C, ∀ i x, ‖u' i x‖ ≤ C)
    (h : ∀ j, 1 ≤ j → ∀ x, u j x = KOpC μ M.S.s (fun i y => (fill (l i y) : ℂ) * u i y) j x + f j x)
    (h' : ∀ j, 1 ≤ j → ∀ x, u' j x = KOpC μ M.S.s (fun i y => (fill (l i y) : ℂ) * u' i y) j x + f j x)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : u j x = u' j x := by
  have e1 (w : ℕ → X → ℂ) (j : ℕ) (x : X) (hj : 1 ≤ j) : KOpC μ M.S.s (fun i y => (fill (l i y) : ℂ) * w i y) j x =
      KOpC μ M.S.s (fun i y => (M.q z b i y : ℂ) * w i y) j x := by
    rw [Column.KOpC_eq, Column.KOpC_eq]
    refine congrArg (fun F : X → ℂ => M.S.cv F x) (funext fun y => ?_)
    have e2 (i : ℕ) (hi : 1 ≤ i) : fill (l i y) = M.q z b i y := congrArg fill (M.nonlinear_unique hl hi y)
    by_cases h2 : j = 1
    · simp only [h2, ite_true, e2 (1+1) (by omega)]
    · simp only [h2, ite_false, e2 (j-1) (by omega), e2 (j+1) (by omega)]
  have key (L : ℂ →L[ℝ] ℝ) : L (u j x) = L (u' j x) := by
    have part {w : ℕ → X → ℂ} (hw : ∀ i, Continuous (w i)) {C : ℝ} (hC : ∀ i x, ‖w i x‖ ≤ C)
        (hw' : ∀ j, 1 ≤ j → ∀ x, w j x = KOpC μ M.S.s (fun i y => (fill (l i y) : ℂ) * w i y) j x + f j x) :
        (∀ j, 1 ≤ j → Measurable fun x => L (w j x)) ∧ (∃ C, ∀ j, 1 ≤ j → ∀ x, |L (w j x)| ≤ C) ∧
          ∀ j, 1 ≤ j → ∀ x, L (w j x) = KOp μ M.S.s (fun i y => M.q z b i y * L (w i y)) j x + L (f j x) := by
      refine ⟨fun j _ => (L.continuous.comp (hw j)).measurable, ⟨‖L‖ * C, fun j _ x => ?_⟩, fun j hj x => ?_⟩
      · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC j x) (norm_nonneg _))
      · conv_lhs => rw [hw' j hj x, map_add, e1 w j x hj]
        rw [kop_part L (M.q_cont z b) (fun i y => ?_) hw hC]
        rw [abs_of_pos (M.q_pos z b i y)]; exact (M.q_lt_one z b i y).le
    obtain ⟨C, hC⟩ := hb
    obtain ⟨C', hC'⟩ := hb'
    obtain ⟨a1, a2, a3⟩ := part hc hC h
    obtain ⟨b1, b2, b3⟩ := part hc' hC' h'
    exact M.response_unique z b (f := fun j x => L (f j x)) a1 a2 b1 b2 a3 b3 hj x
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)
end General

end Unique

#print axioms extra_identities_unif
#print axioms returns_mirror
#print axioms returns_mirror_sum
#print axioms response_unique_complex
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
