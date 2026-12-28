import StringsIX.GridIXBranch
import StringsIX.GridIXMultiplier
import AnnalsGibbs.ClaudeTBATruncM
import Paper117B.PhaseZero
import XXZ.PhaseFourGAngleRouche

/-!
The available positions of a row and the zeros of 1 + Ψ, 13b_precision.tex:60-61, 76-88 and 309-310, and Lemma B.2
(appendices/fus_roots.tex:76-116), for the functions Ψ of `Trunc.PhaseOn`.

A real x is an available position of Ψ if Ψ(x) = -|Ψ(x)| (`Pos`).  On the intervals used here Ψ has no zero; the theorems for
the finite chains are stated with `Avail`, which excludes zeros.  If |log|Ψ|| ≤ 2πNE on the real interval, the available
positions and the zeros of 1 + Ψ near the interval correspond to each other with distances at most E/b₀, and the positions are at
distance at least 1/(NM) from each other.  All zeros of 1 + Ψ are simple.  Hence m ≤ #{zeros in D} gives m different positions
within diam D + E/b₀ of D, the centres of the strings of a component D.

Main results: `zeros_positions`, `count_simple`, `phase_simple`, `centres`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open XXZ.StringsIX XXZ.Paper117B
open XXZ.Step70.Angles.Phase (exponential)
open XXZ.Step70.Angles (Booking.Numbered)

theorem rect_eq (x₁ x₂ τ : ℝ) :
    Har.Rect x₁ x₂ 0 τ = PhaseZero.rectangle (x₁ - τ) (x₂ + τ) (-τ) τ := by
  ext w
  simp only [Har.Rect, PhaseZero.rectangle, mem_ofPred_eq, add_zero, abs_lt, mem_Ioo]

theorem wave_eq (σ n : ℝ) (P : ℂ → ℂ) (z : ℂ) : exponential σ n P z = GridIX.wave σ n (P z) := by
  unfold exponential GridIX.wave GridIX.coefficient
  congr 1; ring

/-- x is an available position of Ψ. -/
def Pos (Ψ : ℂ → ℂ) (x : ℝ) : Prop := Ψ x = -((‖Ψ x‖ : ℝ) : ℂ)

/-- A holomorphic phase P with Ψ = exp(2πiσN P) on the rectangle satisfies the hypotheses of Lemma B.2
with b₀, M from `PhaseOn` and |Im P| ≤ E on the real interval. -/
theorem hyp_of_phaseOn {x₁ x₂ τ σ N b₀ M E : ℝ} {Ψ : ℂ → ℂ} (hx : x₁ ≤ x₂) (hτ : 0 < τ)
    (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (h : Trunc.PhaseOn (Har.Rect x₁ x₂ 0 τ) σ N b₀ M Ψ)
    (hE : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ x‖| ≤ 2 * π * N * E) :
    ∃ P : ℂ → ℂ, PhaseZero.Hyp P (x₁ - τ) (x₂ + τ) (-τ) τ b₀ M E ∧
      (∀ w ∈ Har.Rect x₁ x₂ 0 τ, exponential σ N P w = Ψ w) ∧
      ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), Booking.Numbered (fun t : ℝ => (P t).re) N x ↔ Pos Ψ x := by
  have hs := mul_self_eq_one_iff.1 hσ
  have hU := Har.Rect_open x₁ x₂ 0 τ
  have hreal : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), (x:ℂ) ∈ Har.Rect x₁ x₂ 0 τ := fun x hx' =>
    ⟨by simpa using hx', by simpa using hτ⟩
  have hc : Convex ℝ (Har.Rect x₁ x₂ 0 τ) := by rw [rect_eq]; exact PhaseZero.rectangle_convex _ _ _ _
  obtain ⟨P, hP⟩ := GridIX.exists_branch hc hU ⟨(x₁:ℂ), hreal x₁ ⟨by linarith, by linarith⟩⟩
    (h.hol.analyticOnNhd hU) h.ne hs hN
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc0 := GridIX.coefficient_ne hs hN
  have hd : ∀ w ∈ Har.Rect x₁ x₂ 0 τ, deriv P w = Har.dph σ N Ψ w := by
    intro w hw
    have h1 : HasDerivAt P (deriv P w) w := (hP.analytic w hw).differentiableAt.hasDerivAt
    have h2 : HasDerivAt Ψ (Ψ w * (GridIX.coefficient σ N * deriv P w)) w := by
      have h3 := (h1.const_mul (GridIX.coefficient σ N)).cexp
      rw [show Complex.exp (GridIX.coefficient σ N * P w) = Ψ w from hP.eq w hw] at h3
      exact h3.congr_of_eventuallyEq (by filter_upwards [hU.mem_nhds hw] with v hv using (hP.eq v hv).symm)
    have h4 : logDeriv Ψ w = GridIX.coefficient σ N * deriv P w := by
      rw [logDeriv_apply, h2.deriv, mul_div_cancel_left₀ _ (h.ne w hw)]
    have hσc : (σ:ℂ) * σ = 1 := by exact_mod_cast hσ
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Har.dph, h4, GridIX.coefficient]
    have := Complex.I_ne_zero
    field_simp
    linear_combination -(deriv P w) * hσc
  refine ⟨P, ⟨⟨by linarith, hτ⟩, hb, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun x hx' => ?_⟩,
    fun w hw => (wave_eq σ N P w).trans (hP.eq w hw), fun x hx' => ?_⟩
  · rw [← rect_eq] at hz; exact (hP.analytic z hz).differentiableAt
  · rw [← rect_eq] at hz; rw [hd z hz]; exact h.low z hz
  · rw [← rect_eq] at hz; rw [hd z hz]; exact h.up z hz
  · have e1 := hE x hx'
    rw [← hP.eq x (hreal x hx'), GridIX.wave, Complex.norm_exp, Real.log_exp] at e1
    have e2 : (GridIX.coefficient σ N * P x).re = -(2 * π * N * σ) * (P x).im := by
      simp only [GridIX.coefficient, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hσ' : |σ| = 1 := by rcases hs with h1 | h1 <;> simp [h1]
    have hp : 0 < 2 * π * N := by positivity
    rw [e2, abs_mul, abs_neg, abs_mul, hσ', mul_one, abs_of_pos hp] at e1
    exact le_of_mul_le_mul_left e1 hp
  · have e := GridIX.level_iff (z := P x) hs hN
    rw [hP.eq x (hreal x hx')] at e
    unfold Pos
    rw [← e]
    refine exists_congr fun k => ?_
    rw [GridIX.level, eq_div_iff hN.ne', mul_comm]

/-- Available positions and zeros of 1 + Ψ near the real interval: positions are at distance at least
1/(NM), every position has a simple zero at distance at most E/b₀, every zero has a position at distance
at most E/b₀, and different zeros have different positions. -/
theorem zeros_positions {x₁ x₂ τ σ N b₀ M E : ℝ} {Ψ : ℂ → ℂ} (hx : x₁ ≤ x₂) (hτ : 0 < τ)
    (hσ : σ * σ = 1) (hN : 0 < N) (hb : 0 < b₀) (h : Trunc.PhaseOn (Har.Rect x₁ x₂ 0 τ) σ N b₀ M Ψ)
    (hE : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ x‖| ≤ 2 * π * N * E) (hm : E / b₀ < τ)
    (hm' : M * E / b₀^2 < τ) :
    (∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc x₁ x₂, Pos Ψ x → Pos Ψ y → x ≠ y → 1 / (N * M) ≤ dist x y) ∧
      (∀ x ∈ Icc x₁ x₂, Pos Ψ x → ∃ z ∈ Har.Rect x₁ x₂ 0 τ, 1 + Ψ z = 0 ∧ dist z (x:ℂ) ≤ E / b₀) ∧
      ∃ f : ℂ → ℝ, (∀ z ∈ Har.Rect x₁ x₂ 0 τ, z.re ∈ Icc x₁ x₂ → 1 + Ψ z = 0 →
          f z ∈ Ioo (x₁ - τ) (x₂ + τ) ∧ Pos Ψ (f z) ∧ dist z (f z : ℂ) ≤ E / b₀) ∧
        InjOn f {z | z ∈ Har.Rect x₁ x₂ 0 τ ∧ z.re ∈ Icc x₁ x₂ ∧ 1 + Ψ z = 0} := by
  classical
  obtain ⟨P, H, he, hpos⟩ := hyp_of_phaseOn hx hτ hσ hN hb h hE
  have hs := mul_self_eq_one_iff.1 hσ
  have hin : ∀ x ∈ Icc x₁ x₂, x ∈ Ioo (x₁ - τ) (x₂ + τ) := fun x hx' =>
    ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hconv : ∀ z ∈ Har.Rect x₁ x₂ 0 τ, z.re ∈ Icc x₁ x₂ → 1 + Ψ z = 0 → ∃ x ∈ Ioo (x₁ - τ) (x₂ + τ),
      Pos Ψ x ∧ P z = ((P x).re : ℂ) ∧ dist z (x:ℂ) ≤ E / b₀ := by
    intro z hz hr h0
    rw [← he z hz] at h0
    obtain ⟨-, x, h1, h2, h3, -, h5⟩ := H.converse hs hN (by rwa [← rect_eq]) h0
      (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
    exact ⟨x, h1, (hpos x h1).1 h2, h3, h5⟩
  choose! f hf using hconv
  refine ⟨fun x hx' y hy' h1 h2 hne => H.spacing hN (hin x hx') (hin y hy') ((hpos x (hin x hx')).2 h1)
    ((hpos y (hin y hy')).2 h2) hne, fun x hx' h1 => ?_, f, fun z hz hr h0 =>
    ⟨(hf z hz hr h0).1, (hf z hz hr h0).2.1, (hf z hz hr h0).2.2.2⟩, ?_⟩
  · obtain ⟨z, hz, -, h3, h4, -⟩ := H.position hs hN (hin x hx') ((hpos x (hin x hx')).2 h1)
      (lt_min (lt_min (by linarith [hx'.1]) (by linarith [hx'.2])) (lt_min (by linarith) hm))
    rw [← rect_eq] at hz
    exact ⟨z, hz, by rwa [he z hz] at h4, h3⟩
  · rintro z ⟨hz, hr, h0⟩ z' ⟨hz', hr', h0'⟩ e
    refine H.inj (by rwa [← rect_eq]) (by rwa [← rect_eq]) ?_
    rw [(hf z hz hr h0).2.2.1, (hf z' hz' hr' h0').2.2.1, e]

/-! ### The centres of the strings of one component -/
section Centres
open XXZ.Step70.Angles
variable {D : Set ℂ} {Ψ : ℂ → ℂ}

/-- If all zeros of f in the compact set D are simple, then `Rouche.count` is the number of the zeros. -/
theorem count_simple {f : ℂ → ℂ} (hD : IsCompact D) (hf : AnalyticOnNhd ℂ f D)
    (h1 : ∀ z ∈ D, f z = 0 → analyticOrderAt f z = 1) :
    {z ∈ D | f z = 0}.Finite ∧ Rouche.count f D = ({z ∈ D | f z = 0}.ncard : ℤ) := by
  have h2 : ∀ z ∈ {z ∈ D | f z = 0}, MeromorphicOn.divisor f D z = 1 := fun z hz => by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz.1, h1 z hz.1 hz.2]; rfl
  have h3 : ∀ z, z ∉ {z ∈ D | f z = 0} → MeromorphicOn.divisor f D z = 0 := fun z hz => by
    by_cases h4 : z ∈ D
    · exact Rouche.divisor_zero hf fun h5 => hz ⟨h4, h5⟩
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h4
  have h4 : {z ∈ D | f z = 0}.Finite := ((MeromorphicOn.divisor f D).finiteSupport hD).subset fun z hz => by
    rw [Function.mem_support, h2 z hz]; exact one_ne_zero
  refine ⟨h4, ?_⟩
  unfold Rouche.count
  rw [finsum_eq_sum_of_support_subset _ (s := h4.toFinset) fun z hz => by
      rw [h4.coe_toFinset]; by_contra h5; exact hz (h3 z h5),
    Finset.sum_congr rfl fun z hz => h2 z (h4.mem_toFinset.1 hz), ncard_eq_toFinset_card _ h4]
  simp

/-- The zeros of 1 + Ψ in D under `PhaseOn`: they are simple. -/
theorem phase_simple {U : Set ℂ} {σ N b₀ M : ℝ} (hU : IsOpen U) (hb : 0 < b₀) (h : Trunc.PhaseOn U σ N b₀ M Ψ) (hD : D ⊆ U) :
    AnalyticOnNhd ℂ (fun z => 1 + Ψ z) D ∧ ∀ z ∈ D, 1 + Ψ z = 0 → analyticOrderAt (fun z => 1 + Ψ z) z = 1 :=
  ⟨fun z hz => analyticAt_const.add (h.hol.analyticAt (hU.mem_nhds (hD hz))), fun z hz h0 =>
    Trunc.zero_simple (σ := σ) (N := N) hU h.hol (hD hz) h0 fun h1 => by
      have := h.low z (hD hz)
      rw [h1, Complex.zero_re] at this
      linarith⟩

/-- **The centres** (13b_precision.tex:308-310, 322-324): if m does not exceed the number of the zeros of 1 + Ψ in D, there are m
different available positions, each at distance at most diam D + e from every point of D.  Here f is the map from the zeros to
the positions of `zeros_positions`, and e = E/b₀. -/
theorem centres (hD : IsCompact D) (ha : AnalyticOnNhd ℂ (fun z => 1 + Ψ z) D)
    (h1 : ∀ z ∈ D, 1 + Ψ z = 0 → analyticOrderAt (fun z => 1 + Ψ z) z = 1) {f : ℂ → ℝ} {e : ℝ}
    (hf : ∀ z ∈ D, 1 + Ψ z = 0 → Pos Ψ (f z) ∧ dist z (f z : ℂ) ≤ e) (hi : InjOn f {z | z ∈ D ∧ 1 + Ψ z = 0}) {m : ℕ}
    (hm : (m:ℤ) ≤ Rouche.count (fun z => 1 + Ψ z) D) :
    ∃ c : ℕ → ℝ, (∀ r < m, Pos Ψ (c r) ∧ ∃ z ∈ D, 1 + Ψ z = 0 ∧ c r = f z) ∧ (∀ r < m, ∀ r' < m, c r = c r' → r = r') ∧
      ∀ r < m, ∀ z ∈ D, dist z (c r : ℂ) ≤ diam D + e := by
  obtain ⟨h2, h3⟩ := count_simple hD ha h1
  rw [h3, Nat.cast_le, ncard_eq_toFinset_card _ h2] at hm
  obtain ⟨A, hA, hAm⟩ := Finset.exists_subset_card_eq hm
  let g := A.equivFinOfCardEq hAm
  have hg : ∀ x : Fin m, (g.symm x : ℂ) ∈ D ∧ 1 + Ψ (g.symm x) = 0 := fun x => h2.mem_toFinset.1 (hA (g.symm x).2)
  refine ⟨fun r => if h : r < m then f (g.symm ⟨r, h⟩) else 0, fun r hr => ?_, fun r hr r' hr' h => ?_, fun r hr z hz => ?_⟩
  · simp only [hr, dite_true]
    exact ⟨(hf _ (hg _).1 (hg _).2).1, _, (hg _).1, (hg _).2, rfl⟩
  · simp only [hr, hr', dite_true] at h
    have h4 := hi (hg _) (hg _) h
    exact congrArg Fin.val (g.symm.injective (Subtype.ext h4))
  · simp only [hr, dite_true]
    exact (dist_triangle _ _ _).trans (add_le_add (dist_le_diam_of_mem hD.isBounded hz (hg _).1) (hf _ (hg _).1 (hg _).2).2)

/-- **At most one position of one row in a small component** (13b_precision.tex:322-324, 333-334): if diam D + 2e is smaller than
the spacing of the positions, then 1 + Ψ has at most one zero in D. -/
theorem zeros_le_one (hD : IsCompact D) {f : ℂ → ℝ} {e q : ℝ} (hf : ∀ z ∈ D, 1 + Ψ z = 0 → Pos Ψ (f z) ∧ dist z (f z : ℂ) ≤ e)
    (hi : InjOn f {z | z ∈ D ∧ 1 + Ψ z = 0})
    (hq : ∀ z ∈ D, ∀ z' ∈ D, 1 + Ψ z = 0 → 1 + Ψ z' = 0 → f z ≠ f z' → q ≤ dist (f z) (f z')) (h : diam D + 2 * e < q) :
    {z | z ∈ D ∧ 1 + Ψ z = 0}.Subsingleton := by
  intro z hz z' hz'
  by_contra hne
  have h1 : f z ≠ f z' := fun h2 => hne (hi hz hz' h2)
  have h2 := hq z hz.1 z' hz'.1 hz.2 hz'.2 h1
  have h3 := dist_le_diam_of_mem hD.isBounded hz.1 hz'.1
  have h4 : dist (f z) (f z') ≤ dist z (f z : ℂ) + dist z z' + dist z' (f z' : ℂ) := by
    rw [← Complex.isometry_ofReal.dist_eq]
    exact (dist_triangle4 (f z : ℂ) z z' (f z')).trans (by rw [dist_comm (f z : ℂ) z])
  linarith [(hf z hz.1 hz.2).2, (hf z' hz'.1 hz'.2).2]
end Centres

#print axioms hyp_of_phaseOn
#print axioms zeros_positions
#print axioms count_simple
#print axioms phase_simple
#print axioms centres
#print axioms zeros_le_one

end XXZ.AnnalsGibbs.TBA.Bridge.Six
