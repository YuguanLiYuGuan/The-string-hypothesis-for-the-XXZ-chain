import AnnalsGibbs.ClaudeTBAEqP
import AnnalsGibbs.ClaudeTBAPrP
import AnnalsGibbs.ClaudeTBAPtw
import AnnalsGibbs.ClaudeTBAPos

/-!
(5.3) for Δ < 1 from (3.15).  The limits at almost every point give positive gaps in all rows, for finite and for infinite
tables, and they relate every segment to its two children (`kids_ae`).  At irrational angles this gives (5.3) for all rows.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth

variable {α : ℝ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl}

/-! ### Null sets -/

theorem ae_sh {P : ℝ × ℝ → Prop} (c : ℝ) (h : ∀ᵐ p, P p) : ∀ᵐ p : ℝ × ℝ, P (p.1, p.2 + c) :=
  Lim.ae_shift (mX := (volume : Measure ℝ)) h c

theorem ae_abs {P : ℝ × ℝ → Prop} (h : ∀ᵐ p, P p) : ∀ᵐ p : ℝ × ℝ, P (p.1, |p.2|) := by
  have h1 : ∀ᵐ p : ℝ × ℝ, P (p.1, -p.2) := by
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    rw [Measure.volume_eq_prod] at h ⊢
    exact h2.quasiMeasurePreserving.ae h
  filter_upwards [h, h1] with p a1 a2
  rcases abs_choice p.2 with e | e <;> rw [e]
  · exact a1
  · exact a2

theorem ae_ne_zero : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:ℝ))

/-- The gaps of row r are positive at almost every point. -/
def Gap (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) : Prop :=
  ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α r).c) →
    ((row α r).u ≠ 1 → 0 < gU α H r p.1 p.2) ∧ ((row α r).v ≠ 1 → 0 < gV α H r p.1 p.2)

theorem Pos_ae {R : ℕ} (h : ∀ r, 1 ≤ r → r < R → Gap α H r) : ∀ᵐ p : ℝ × ℝ, Pos α H R p.1 p.2 := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ (r i : ℕ) (n : ℤ), 1 ≤ r → r < R →
      (let q := p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π))
      q ≠ 0 ∧ (|q| ∈ Ioo 0 (π * (row α r).c) →
        ((row α r).u ≠ 1 → 0 < gU α H r p.1 |q|) ∧ ((row α r).v ≠ 1 → 0 < gV α H r p.1 |q|))) := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    by_cases hr : 1 ≤ r ∧ r < R
    · filter_upwards [ae_sh (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) ae_ne_zero,
        ae_sh (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) (ae_abs (h r hr.1 hr.2))] with p a1 a2 _ _ using ⟨a1, a2⟩
    · exact ae_of_all _ fun p h1 h2 => absurd ⟨h1, h2⟩ hr
  filter_upwards [h1] with p hp r hr1 hr2 i n y hy hs
  obtain rfl : p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y := by linear_combination hs
  obtain ⟨a1, a2⟩ := hp r i n hr1 hr2
  exact ⟨a1, a2 ⟨abs_pos.2 a1, hy⟩⟩

section Assembly
local notation "ℋ" => Plane.holes Λ T ρ τ
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hr : Reg Λ (Plane.holes Λ T ρ τ))
  (hT : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < Λ → ∀ᵐ x, 0 < T r x) (hρ : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < Λ → ∀ᵐ x, 0 < ρ r x)
  {V : ℝ → ℝ → ℝ}
  (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α (Plane.holes Λ T ρ τ) Λ (V p.1) p.1 p.2 N κ e q)
include hL C hr hT hρ h

/-- The gaps are positive on every row. -/
theorem Gap_all : ∀ R : ℕ, 1 ≤ R → (R:ℕ∞) ≤ Λ → Gap α ℋ R := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    intro hR hΛ
    have hle : ∀ {r : ℕ}, r ≤ R → (r:ℕ∞) ≤ Λ := fun h => le_trans (by exact_mod_cast h) hΛ
    have h1 : ∀ r, 1 ≤ r → r ≤ R → ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo 0 (π * (row α r).c) →
        ((row α r).u ≠ 1 → 0 ≤ gU α ℋ r p.1 p.2) ∧ ((row α r).v ≠ 1 → 0 ≤ gV α ℋ r p.1 p.2) := by
      intro r hr1 hr2
      rcases hr2.lt_or_eq with hlt | rfl
      · filter_upwards [ih r hlt hr1 (hle hr2)] with p hp hp2
        exact ⟨fun hu => ((hp hp2).1 hu).le, fun hv => ((hp hp2).2 hv).le⟩
      · have h2 := Pos_ae (α := α) (H := ℋ) (R := r) fun r' h1 h2 => ih r' h2 h1 (hle h2.le)
        filter_upwards [ae_sh ((row α r).σ * π * (row α r).d) h2, ae_sh ((row α r).σ * π * (row α r).d) h] with p a1 a2 hp
        obtain ⟨N, κ, e, q, a3⟩ := a2
        have h3 := gaps_nonneg hL a3.toPtF hr1 hΛ a1 (y := p.2) hp.1.ne' (by rw [abs_of_pos hp.1]; exact hp.2) rfl
        rwa [abs_of_pos hp.1] at h3
    have h2 : ∀ᵐ x : ℝ, ∀ r, 1 ≤ r → r ≤ R → ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α r).c) →
        ((row α r).u ≠ 1 → 0 ≤ gU α ℋ r x t) ∧ ((row α r).v ≠ 1 → 0 ≤ gV α ℋ r x t) := by
      refine ae_all_iff.2 fun r => ?_
      by_cases hr' : 1 ≤ r ∧ r ≤ R
      · have h3 := h1 r hr'.1 hr'.2
        rw [Measure.volume_eq_prod] at h3
        filter_upwards [Measure.ae_ae_of_ae_prod h3] with x hx _ _ using hx
      · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hr'
    have h3 : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α R).c) →
        ((row α R).u ≠ 1 → 0 < gU α ℋ R x t) ∧ ((row α R).v ≠ 1 → 0 < gV α ℋ R x t) := by
      filter_upwards [gaps_pos hL C hr hT hρ, h2] with x a1 a2 using a1 R hR hΛ a2
    obtain ⟨m1, m2⟩ := gaps_meas (α := α) (H := ℋ) R
    unfold Gap
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).2 h3
    have s1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 (π * (row α R).c)} := measurable_snd measurableSet_Ioo
    have s2 : MeasurableSet {p : ℝ × ℝ | 0 < gU α ℋ R p.1 p.2} := measurableSet_lt measurable_const m1
    have s3 : MeasurableSet {p : ℝ × ℝ | 0 < gV α ℋ R p.1 p.2} := measurableSet_lt measurable_const m2
    exact s1.imp (((MeasurableSet.const _).imp s2).inter ((MeasurableSet.const _).imp s3))

/-- At almost every (x,y) with y ≠ 0, |y| < πc_r, one of the limits [Z] of the two children of the segment of length D_r is zero,
the left one if [Z] ≥ 0 for the segment, the right one if [Z] ≤ 0. -/
theorem kids_ae (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α r).c →
      (0 < (row α r).σ * p.2 →
        (0 ≤ ED α ℋ (V p.1) r p.1 p.2 → EU α ℋ (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).c) = 0) ∧
        (ED α ℋ (V p.1) r p.1 p.2 ≤ 0 → EV α ℋ (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).A) = 0)) ∧
      ((row α r).σ * p.2 < 0 →
        (0 ≤ ED α ℋ (V p.1) r p.1 p.2 → EV α ℋ (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).A) = 0) ∧
        (ED α ℋ (V p.1) r p.1 p.2 ≤ 0 → EU α ℋ (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).c) = 0)) := by
  have h3 := Pos_ae (α := α) (H := ℋ) (R := r+1) fun r' h4 h5 => Gap_all hL C hr hT hρ h r' h4
    (le_trans (by exact_mod_cast Nat.lt_succ_iff.1 h5) h2)
  filter_upwards [ae_sh ((row α r).σ * π * (row α r).d) h3, ae_sh ((row α r).σ * π * (row α r).d) h] with p a1 a2 hp0 hp
  obtain ⟨N, κ, e, q, a3⟩ := a2
  exact gaps_E hL a3 h1 h2 a1 hp0 hp rfl (hVp p.1)

end Assembly

/-- **(5.3) from (3.15) at irrational angles.**  The limits of (rL)⁻¹ log|Z_ij| vanish for the lengths D_r of all rows. -/
theorem ED_zero (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hr : Reg ⊤ (Plane.holes ⊤ T ρ τ))
    (hT : ∀ r : ℕ, 1 ≤ r → ∀ᵐ x, 0 < T r x) (hρ : ∀ r : ℕ, 1 ≤ r → ∀ᵐ x, 0 < ρ r x) {V : ℝ → ℝ → ℝ}
    (h : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), PtL α (Plane.holes ⊤ T ρ τ) ⊤ (V p.1) p.1 p.2 N κ e q)
    (hVp : ∀ x s (m : ℤ), V x (s + m * (2*π)) = V x s) (hVm : Measurable fun p : ℝ × ℝ => V p.1 p.2) :
    ∀ r, 1 ≤ r → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α (Plane.holes ⊤ T ρ τ) (V p.1) r p.1 p.2 = 0 :=
  exc_zero hL hVm fun _ h1 => kids_ae hL C hr (fun r h _ => hT r h) (fun r h _ => hρ r h) h hVp h1 le_top

/-- (5.3) at the length D_r in the form used for the modes. -/
theorem DRow_of_ED (hL : IsLen α Λ) (hr : Reg Λ H) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ)
    (h : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (fun s => VP μ s p.1) r p.1 p.2 = 0) : DRow α H μ r := by
  have e := XDh_eq hL hr h1 h2
  have hX := (ft_XDf hL h1 h2 (hr.upto h2) 0).1
  have hd : Decay (π * (row α r).c) (XDh α H r) := by
    rw [e]; exact XD_decay hL h1 h2 (hr.upto h2) (hr.ft r h1 h2)
  refine ⟨hd, by rw [e]; exact ft_cont hX.int, ?_⟩
  have hJ := prim_J hL hr
  filter_upwards [h] with p hp hy
  have h3 := prim_eq hd (by rw [e]; exact ft_symm _) (hJ.zero r h1 h2 p.1) (fun y hy => hJ.deriv r h1 h2 p.1 y hy) hy
  rw [← h3]
  exact congrArg _ (sub_eq_zero.1 (hp hy)).symm

#print axioms Gap_all
#print axioms kids_ae
#print axioms DRow_of_ED
#print axioms ED_zero
end XXZ.AnnalsGibbs.TBA.Ang
end
