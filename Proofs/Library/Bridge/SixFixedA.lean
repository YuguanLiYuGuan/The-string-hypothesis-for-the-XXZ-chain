import AnnalsGibbs.ClaudeTBASplitC7
import Bridge.SixAxis
import Bridge.SixLine
import Bridge.SixProb

/-!
Theorem 6.2 for Δ ≥ 1, 13c_distinct.tex: the steps that Δ = 1 and Δ > 1 have in common.

* `far_axis`: over one interval of centres, all but few strings of the length i have a deviation at most e^{-cL}, from the data
  `DataA` of the rows j ≤ i on a larger interval and the bound for the pairs of close positions of two lengths;
* `posPsi_row`: these positions in the coordinate of Ψ_U, in which the bound is proved;
* `fixed_scales`, `Strong.mono`: the strings are chosen with a deviation at most e^{-10 b_L}, b_L = h_L + log²(L+1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc Axis Lim Seg

/-- The available positions of the row j+1 in the coordinate of the string centres and in the coordinate of Ψ_U, where the first
edge of the row has the height 0. -/
theorem posPsi_row (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t u v : ℝ) (j : ℕ) :
    {y ∈ Icc u v | Pos (psiRow h F t (j+1)) y} = Pairs.PosPsi (Har.PsiO h F (j+1) 1) u v ((j+3 : ℕ) * t) := by
  have e : ∀ x : ℝ, (x:ℂ) + rowSh t (j+1) = x - (((j+3 : ℕ) * t : ℝ) : ℂ) * Complex.I := fun x => by
    unfold rowSh; push_cast; ring
  ext x
  simp only [Pos, psiRow, Pairs.PosPsi, e]

/-- The first scale 10 b_L, b_L = h_L + log²(L+1), of the strings of Theorem 6.2: it tends to infinity, is o(L), and is at least
h_L for large L. -/
theorem fixed_scales {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    Tendsto (fun L => 10 * bL (h L) L) atTop atTop ∧ Tendsto (fun L => 10 * bL (h L) L / L) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, h L ≤ 10 * bL (h L) L := by
  obtain ⟨h1, h2⟩ := bL_scales (F := atTop) (n := fun L : ℕ => L) tendsto_id hh hh'
  refine ⟨h1.const_mul_atTop (by norm_num), by simpa [mul_div_assoc] using h2.const_mul 10, ?_⟩
  filter_upwards [hh.eventually_ge_atTop 0] with L hL
  unfold bL
  nlinarith [sq_nonneg (Real.log ((L:ℝ) + 1))]

section Strong
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam] {len : ι → ℕ}
  {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ}
  {P : ∀ L, Measure (Ω L)} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {r : ℕ} {Pos : ∀ L, Ω L → ι → X → Prop}

/-- Strings with the deviations e^{-h'_L} are strings with the deviations e^{-h_L} if h_L ≤ h'_L for large L. -/
theorem Strong.mono {h h' : ℕ → ℝ} {S : ∀ L ω, Strings len X (n L ω)} (H : Strong P r lam len hgt ρ G w Pos h' S)
    (hh : ∀ᶠ L in atTop, h L ≤ h' L) : Strong P r lam len hgt ρ G w Pos h S :=
  ⟨H.cover, tendsto_sub H.dev (hh.mono fun _ hL _ hω h1 => hω (h1.mono (Real.exp_le_exp.2 (neg_le_neg hL)))), H.pos, H.sep⟩
end Strong

section Far
variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {lam : Measure X}
  [SFinite lam] {φ : ℝ → X} {ρ : ℕ → X → ℝ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ}
  {P : ∀ L, Measure (Ω L)} {w : ∀ L ω, Fin (n L ω) → Option (X × ℝ)}

/-- **The loss of few strings of the length i over [x₁,x₂] for Δ ≥ 1** (13c_distinct.tex), from the data `DataA` of the rows j ≤ i
on an interval [a₁,a₂] that contains [x₁,x₂] in its interior.  `hcl` is the bound for the pairs of positions of the lengths i and
k ≠ i at a distance o(1/L). -/
theorem far_axis (hC : Coord φ (id : ℝ → ℝ)) (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x)) {t : ℝ}
    (ht : 0 < t) {q : ℕ} (hq : 0 < q) (hR : RootsTo P (fun L => q * L) w (strP lam (fun j : ℕ => j) (axisH t) ρ))
    (hD : Dn lam (fun j : ℕ => j) ρ) {G₀ : Set X} (hG₀ : lam (frontier G₀) = 0) {i : ℕ} (hi : 1 ≤ i) {a₁ a₂ x₁ x₂ : ℝ}
    (h1 : a₁ < x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ < a₂) (hφ : InjOn φ (Ioo a₁ a₂)) (hG : φ '' Ioo a₁ a₂ ⊆ G₀) {h : ℕ → ℝ}
    (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L : ℕ => h L / L) atTop (𝓝 0)) {κ' : (Σ L, Ω L) → Type*}
    [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ} {G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop} {Ψ : ℕ → (Σ L, Ω L) → ℂ → ℂ}
    {γ τ b₀ M : ℝ} (H : DataA t P φ w a₁ a₂ h q i p G Ψ γ τ b₀ M) {Px : ∀ L, Ω L → ℕ → X → Prop}
    (hPx : ∀ L ω k ξ, Px L ω k ξ → ∀ y ∈ Ioo a₁ a₂, φ y = ξ → Pos (Ψ k ⟨L, ω⟩) y)
    (hcl : ∀ k, 1 ≤ k → k ≠ i → ∀ ε : ℕ → ℝ, Tendsto (fun L : ℕ => ((q * L : ℕ) : ℝ) * ε L) atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ a : Σ L, Ω L in likely P,
        (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y} (ε a.1)).Finite ∧
        ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y} (ε a.1)).ncard : ℝ) ≤
          δ * (q * a.1 : ℕ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S : Strings (fun j : ℕ => j) X (n L ω),
      Fits lam (fun j : ℕ => j) (axisH t) ρ G₀ (q * L) (w L ω) ε S →
      S.Near (axisH t) G₀ (w L ω) (Real.exp (-(10 * bL (h L) L))) → (∀ s, Px L ω (S.t s) (S.c s)) → Sep S →
      ((far S (axisH t) (w L ω) i (φ '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (q * L : ℕ)}) atTop (𝓝 0) := by
  have hN : (0:ℝ) ≤ i := Nat.cast_nonneg i
  refine far_of_contours (E := fun j : ℕ => {((j:ℝ) + 1) * t}) (T := Finset.Icc 1 i) hC hlift hq hR hD hG₀
    (fun j hj => (Finset.mem_Icc.1 hj).1) (Finset.mem_Icc.2 ⟨hi, le_rfl⟩) (fun k k' _ _ _ _ e => ?_) (fun k _ hk e => ?_)
    h1 h12 h2 hφ hG hh hh' H.width H.rate H.con (σ := fun _ => 1) (fun _ => one_mul 1) H.low H.phase
    (H.modulus.mono fun a ha j hj x hx => ha j hj x (Ioo_subset_Icc_self hx)) (ε₀ := 1/((i:ℝ) + 4)) (η₀ := 1/((i:ℝ) + 6))
    (by positivity) (by positivity) (H.loc.mono fun a ha ε h0 h1 D hDc hDs hDf => ha ε h0 h1 D hDc hDs hDf _ subset_rfl)
    (Eventually.of_forall H.pts) H.listed (Eventually.of_forall fun a => hPx a.1 a.2) hcl
  · have h3 := mul_right_cancel₀ ht.ne' (show (2*(k:ℝ) - i - 1) * t = (2*(k':ℝ) - i - 1) * t from e)
    exact_mod_cast (by linarith : (k:ℝ) = k')
  · have h3 := mul_right_cancel₀ ht.ne' (show (2*(k:ℝ) - i - 1) * t = ((i:ℝ) + 1) * t from Finset.mem_singleton.1 e)
    have h4 : (k:ℝ) ≤ i := by exact_mod_cast hk
    linarith
end Far

#print axioms fixed_scales
#print axioms far_axis

end XXZ.AnnalsGibbs.TBA.Bridge.Six
