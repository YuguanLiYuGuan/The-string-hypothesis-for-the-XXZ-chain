import Bridge.Actual
import Bridge.ThmA
import StringsIX.OddIXTemperature
import StringsIX.HotResponse
import AnnalsGibbs.ClaudeTBATermE6

/-!
Interface with StringsIX: the premises (P3) and (5.24) of `Actual.lean` in the forms used in the other modules.

* `mid_iff`: `Mid428` is the hypothesis `h3` of `Bridge.chain_irrational`, `Bridge.chain_rational` for all rows.
* `returns524_of_oddTaylor`: (5.24) for the chain follows from (5.25) in the form `Plane.Term.OddTaylor` for D(b,u) = μ_0 - μ_s at
  w = u + iπ.  Analyticity in b and holomorphy in u are the theorems `temperature`, `returns_diff` of StringsIX.
* `hcoef_iff`, `hcoef_of_oddTaylor`: the hypothesis `hcoef` of `OddIXTemperature.from_spatial_coefficients`.
* `returns_hot`: signs and normalizations agree at b = 0.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Plane Seg Ang Inv
open XXZ.StringsIX.Resonance.Opp.Absolute (returns returns_diff temperature temperature_coeff translatesMean)
open XXZ.StringsIX.Resonance.Opp.Primitive (band shift)
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open StringsIX.SplitIX (interior_of_strip)

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞} {c : XXZ.StringsIX.Resonance.Model} {b z : ℝ}

theorem sine_row (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : SineC (dimR α r - 2) (π*α) (parityD α r) := by
  obtain ⟨M, hM, hp, -⟩ := row_conditions hL.pos hL.le_half h1 (hL.eq_len ▸ h2)
  rw [hM, Nat.add_sub_cancel]
  exact hp

/-- The functions d_D(x + iφ) of `ThmA.lean` and of `Mid428` agree. -/
theorem dMean_centred {M : ℕ} {t : ℝ} {bit : Bool} (hp : SineC M t bit) (b z x : ℝ) :
    dMean M t bit b z x = XXZ.StringsIX.Resonance.Opp.Primitive.centred M (interior_of_strip hp) bit b z x := by
  unfold dMean
  exact dite_eq_left (interior_of_strip hp)

/-- The boundary values (P3) in the notation of `ThmA.lean`. -/
theorem mid_iff (hL : IsLen α Λ) : Mid428 α Λ b z ↔ ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ x : ℝ, x ≠ 0 →
    (dMean (dimR α r - 2) (π*α) (parityD α r) b z x).im = π * fDf α (fun i => (hole α b z i).fn) r x := by
  constructor
  · intro h r h1 h2 x hx
    rw [dMean_centred (sine_row hL h1 h2)]
    exact h r h1 h2 _ (sine_row hL h1 h2) x hx
  · intro h r h1 h2 bit hp x hx
    obtain rfl := same_bit hp (sine_row hL h1 h2)
    rw [← dMean_centred hp]
    exact h r h1 h2 x hx

/-- The right side of (5.24) is the same function on both sides. -/
theorem value_oddP (α : ℝ) (J : ℕ) (b z : ℝ) (w : ℂ) :
    XXZ.StringsIX.Odd.value ((Src.dimD α J : ℝ) / 2) (WE α J b z) w = oddP α J b z w := by
  have h : ((Src.dimD α J : ℕ) : ℝ) = per α J := by unfold Src.dimD per; push_cast; rfl
  rw [h]
  have e : ∀ x : ℝ, ((per α J / 2 : ℝ) : ℂ) * (w - x) = per α J * (w - x) / 2 := fun x => by push_cast; ring
  exact congrArg (fun q : ℂ => ((per α J / 2 : ℝ) : ℂ) * q) (integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (fun q : ℂ => (WE α J b z x : ℂ) * Complex.tanh q) (e x)))

/-- (5.24) for the chain in the notation of `Odd.lean`. -/
theorem returns524_iff (hsJ : c.s = Src.dimD α J) :
    Returns524 c α J b z ↔ ∀ u ∈ band (π / c.s), returns c b z u = oddP α J b z u := by
  unfold Returns524
  refine forall₂_congr fun u _ => ?_
  rw [← value_oddP, hsJ]

/-- (5.24) for the sums of local expectations, from (5.25) in the form `OddTaylor`. -/
theorem returns_of_oddTaylor (hC : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos c.t)))
    (h525 : Term.OddTaylor α J c.p z (fun b u => returns c b z u)) (b : ℝ) {u : ℂ} (hu : u ∈ band (π / c.s)) :
    returns c b z u = oddP α J b z u := by
  have h : (c.s : ℝ) = per α J := by rw [hsJ]; unfold Src.dimD per; push_cast; rfl
  have hπ : 0 < π / (c.s : ℝ) := div_pos Real.pi_pos (by rw [h]; exact per_pos α J)
  refine Term.odd_of_chain hC (num_eq hα hsJ) z (D := fun b u => returns c b z u) (fun x₀ hx => ?_) (fun b => ?_) h525 b
    hu.1 (by rw [← h]; exact hu.2)
  · have hx' : ((x₀ : ℝ) : ℂ) ∈ band (π / c.s) := ⟨by rwa [Complex.ofReal_re], by rw [Complex.ofReal_im, abs_zero]; exact hπ⟩
    exact fun b _ => temperature hs hx' (hc b)
  · rw [← h]
    exact returns_diff hs (XXZ.StringsIX.Resonance.Model.bulk_cited_at (hc b))

/-- **(5.24) for the chain from (5.25)**: the premise `Returns524` of Theorem A follows from the comparison `OddTaylor` of the
derivatives in b at b = 0 with the coefficients of the column with an extra site. -/
theorem returns524_of_oddTaylor (hC : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos c.t)))
    (h525 : Term.OddTaylor α J c.p z (fun b u => returns c b z u)) (b : ℝ) : Returns524 c α J b z :=
  (returns524_iff hsJ).2 fun _ hu => returns_of_oddTaylor hC hs hα hsJ hc h525 b hu

/-- The hypothesis `hcoef` of `from_spatial_coefficients` says that all derivatives in b at b = 0 agree. -/
theorem hcoef_iff (hs : c.strip) (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos c.t))) (W : ℝ → ℝ → ℝ) :
    (∀ x : ℝ, x ≠ 0 → ∀ m : ℕ, ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun n => iteratedDeriv m (translatesMean c x z false (l n) n) 0 -
        iteratedDeriv m (translatesMean c x z true (l n) n) 0) atTop
        (𝓝 (iteratedDeriv m (fun t => XXZ.StringsIX.Odd.value (c.s / 2) (W t) x) 0))) ↔
    ∀ x : ℝ, x ≠ 0 → ∀ m : ℕ, iteratedDeriv m (fun t => returns c t z x) 0 =
      iteratedDeriv m (fun t => XXZ.StringsIX.Odd.value (c.s / 2) (W t) x) 0 := by
  have hπ : 0 < π / (c.s : ℝ) := div_pos Real.pi_pos (by exact_mod_cast c.hs)
  have hx' : ∀ x : ℝ, x ≠ 0 → ((x : ℝ) : ℂ) ∈ band (π / c.s) := fun x hx =>
    ⟨by rwa [Complex.ofReal_re], by rw [Complex.ofReal_im, abs_zero]; exact hπ⟩
  constructor
  · intro h x hx m
    obtain ⟨l, hl, h1⟩ := h x hx m
    exact tendsto_nhds_unique (temperature_coeff hs (hx' x hx) (hc 0) hl m) h1
  · intro h x hx m
    refine ⟨id, tendsto_id, ?_⟩
    rw [← h x hx m]
    exact temperature_coeff hs (hx' x hx) (hc 0) tendsto_id m

/-- `OddTaylor` gives `hcoef` with W = T_J - ρ_J - τ. -/
theorem hcoef_of_oddTaylor (hC : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hc : ∀ b, BergamaschiChen (linkTemperature b z (Real.cos c.t)))
    (h525 : Term.OddTaylor α J c.p z (fun b u => returns c b z u)) :
    ∀ x : ℝ, x ≠ 0 → ∀ m : ℕ, ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun n => iteratedDeriv m (translatesMean c x z false (l n) n) 0 -
        iteratedDeriv m (translatesMean c x z true (l n) n) 0) atTop
        (𝓝 (iteratedDeriv m (fun t => XXZ.StringsIX.Odd.value (c.s / 2) (WE α J t z) x) 0)) := by
  refine (hcoef_iff hs hc fun t => WE α J t z).2 fun x hx m => ?_
  have hπ : 0 < π / (c.s : ℝ) := div_pos Real.pi_pos (by exact_mod_cast c.hs)
  have hx' : ((x : ℝ) : ℂ) ∈ band (π / c.s) := ⟨by rwa [Complex.ofReal_re], by rw [Complex.ofReal_im, abs_zero]; exact hπ⟩
  congr 1
  funext b
  rw [returns_of_oddTaylor hC hs hα hsJ hc h525 b hx', hsJ, value_oddP]

/-- (5.24) at b = 0 holds without any premise: both sides are -½ tanh(z/2) tanh(u/2). -/
theorem returns_hot (hC : Complete α J) (c : XXZ.StringsIX.Resonance.Model) (z : ℝ) {X : ℝ} (hX : X ≠ 0) :
    returns c 0 z X = oddP α J 0 z X := by
  rw [Term.oddP_at_zero hC]
  unfold returns
  have h1 : (shift π (X:ℂ)).re ≠ 0 := by simpa [shift] using hX
  refine ((c.returnModel (shift π X)).hot_response (X := X) ?_ z (Real.cos c.t)).trans (by push_cast; ring)
  rw [c.returnModel_w h1]
  rfl

#print axioms mid_iff
#print axioms returns524_of_oddTaylor
#print axioms hcoef_iff
#print axioms hcoef_of_oddTaylor
#print axioms returns_hot

end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
