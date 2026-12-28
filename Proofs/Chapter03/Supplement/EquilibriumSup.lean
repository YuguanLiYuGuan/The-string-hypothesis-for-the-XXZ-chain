import Bridge.StepsUnif

/-!
Annals 2ceadfc, 04_inversion.tex:262–280.
Adapted from this project's AnnalsGibbs.Compact.compact_estimate and
Bridge.StepsUnifBase.uniform_core. Bound the supremum separately for each
state before summing over states. No tail estimate is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.Inversion
open Metric

/-- A bound on the pointwise expectations on U bounds the expectation
of the supremum on K, with a factor independent of the finite sample space. -/
theorem compact_mean_sup {K U : Set ℂ} (hk : IsCompact K) (hu : IsOpen U)
    (hku : K ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (F : ι → ℂ → ℂ) {a : ℝ},
    (∀ i, 0 ≤ p i) → (∀ i, DifferentiableOn ℂ (F i) U) →
    (∀ z ∈ U, ∑ i, p i * ‖F i z‖ ≤ a) →
    ∑ i, ENNReal.ofReal (p i) * (⨆ z : K, ‖F i z‖ₑ) ≤ ENNReal.ofReal (C * a) := by
  choose r hr hd using fun x : K =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hku x.property))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover
    (fun x : K => ball x.val (r x/2)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩)
  refine ⟨s.card * 2,by positivity,?_⟩
  intro ι inst p F a hp hf hm
  let m (x : K) := majorant p F x.val (r x)
  have hF (x : K) (i : ι) := (hf i).mono (hd x)
  have hn (x : K) (i : ι) : 0 ≤ m x i :=
    (mul_nonneg (hp i) (norm_nonneg _)).trans
      (majorant_controls hp (hr x) (hF x) (mem_ball_self (half_pos (hr x))) i)
  calc
    _ ≤ ENNReal.ofReal (∑ i, ∑ x ∈ s, m x i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun x _ => hn x i]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun z => ?_
      obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (hs z.property)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hp i)]
      exact ENNReal.ofReal_le_ofReal ((majorant_controls hp (hr x) (hF x) hb i).trans
        (Finset.single_le_sum (f := fun y => m y i) (fun y _ => hn y i) hx))
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _x ∈ s, 2*a := Finset.sum_le_sum fun x _ =>
          disc_mean (hr x) (hF x) (fun z hz => hm z (hd x (sphere_subset_closedBall hz)))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

#print axioms compact_mean_sup
end XXZ.AnnalsGibbs.Inversion

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Inversion.Reorder.Fusion.Selection (Frame Values)
open Gibbs.Bond (Interior)

/-- Transfer the pointwise exponential estimates to the supremum on a
compact subset. The constants are uniform in the eigenbasis, the sector
in the density window, and the inverse temperature in a bounded interval. -/
theorem mean_sup_core {A : ∀ L N, Frame L N → Values L N → Prop}
    (hex : ∀ L N, ∃ V f, A L N V f)
  {Δ : ℝ} {per : Bool} {a g : ℝ} {F : ℕ → (ℂ → ℂ) → ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
  (han : ∀ L N V f, A L N V f → ∀ i, DifferentiableOn ℂ (F L (f i)) O)
  (hmean : ∀ (b : ℝ) (K : Set ℂ), IsCompact K → K ⊆ O → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L))
    (f : Inversion.Reorder.Fusion.Ends.Values m) [∀ L, Nonempty (Sector L (m L))], (∀ L, A L (m L) (V L) (f L)) → Interior m →
    ∃ C γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop, ∀ ζ ∈ K,
      ∫⁻ i, ‖F L (f L i) ζ‖ₑ ∂gibbsD Δ per a g V b L ≤ ENNReal.ofReal (C * Real.exp (-(γ * L))))
  {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, A L (m L) (V L) (f L)) → ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L →
      ∀ b : ℝ, |b| ≤ β → ∫⁻ i, (⨆ ζ : K, ‖F L (f L i) ζ‖ₑ) ∂gibbsD Δ per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(γ * L))) := by
  obtain ⟨K', hK', hKi, hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨c, hc⟩ := mean_core hex hmean (lt_min hε (by norm_num : (0:ℝ) < 1/4)) (min_le_right ε _) β hK' hKO'
  obtain ⟨A₀, hA₀, hA⟩ := Inversion.compact_mean_sup hK isOpen_interior hKi
  refine ⟨(A₀+1) * Real.exp c, Real.exp (-c), by positivity, by positivity,
    ⌈c⌉₊, fun m V f _ hF L hL h1 h2 b hb => ?_⟩
  have hn : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hW : min ε (1/4) * L ≤ m L ∧ (m L:ℝ) ≤ (1 - min ε (1/4)) * L := by
    have := mul_le_mul_of_nonneg_right (min_le_left ε (1/4)) hn
    constructor <;> linarith
  have h3 := hc b (abs_le.1 hb) L (Nat.ceil_le.1 hL) ⟨m, V, f, inferInstance, hF⟩ hW
  let w := StringsIX.Boundary.thermal b (levelsD Δ per a g V)
  have h4 : ∀ ζ ∈ interior K', ∑ i, w.p L i * ‖F L (f L i) ζ‖ ≤ rho c L := fun ζ hζ =>
    sum_le (Real.exp_pos _).le (h3 ζ (interior_subset hζ))
  unfold gibbsD
  rw [lint_lawM]
  refine (hA (w.p L) (fun i => F L (f L i)) (w.pos L)
    (fun i => (han _ _ _ _ (hF L) i).mono (interior_subset.trans hKO')) h4).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (A₀+1), ← Real.exp_add, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

#print axioms mean_sup_core
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
