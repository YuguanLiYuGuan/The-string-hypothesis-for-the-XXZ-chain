import AFUChain
import Bridge.StepsRateAxis
import Bridge.StepsLocalLimit
/-! Compact inverse-temperature estimate in Proposition 3.8, adapted from Bridge/StepsRate.lean. -/
set_option maxHeartbeats 1250000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Matrix Finset Product StringsIX StringsIX.Resonance
open Filter hiding join
open Gibbs Gibbs.Centered Gibbs.Bond
open Inversion.Reorder (op)
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open StringsIX.Resonance.Model (rootAt Letter)
open StringsIX.Resonance.Opp (Both)
open StringsIX.Resonance.Opp.General (mult scale scale_cast rn_ne)
open AxPass (passR derR derC backR backC ringR insertR)

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] {K : Set ℂ} {H : ℂ → Letter → ℂ → Matrix ι ι ℂ}
  {a : ℂ → T → ℂ → ℂ} {d : ℝ → ℝ → ℂ → ℂ}

theorem from_box {P : ℝ → ℝ → ℝ → Prop} (β Z : ℝ)
    (h : ∀ {Ξ : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] {b z : Ξ → ℝ},
      Continuous b → Continuous z → ∃ C, ∀ w, P C (b w) (z w)) :
    ∃ C, ∀ b z : ℝ, |b| ≤ β → |z| ≤ Z → P C b z := by
  let W := Set.Icc (-β) β ×ˢ Set.Icc (-Z) Z
  have : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := h (b := fun p : W => p.val.1) (z := fun p : W => p.val.2) (by fun_prop) (by fun_prop)
  exact ⟨C,fun b z hb hz => hC ⟨(b,z),abs_le.mp hb,abs_le.mp hz⟩⟩

theorem insert_compact (hK : IsCompact K) (β Δ gL gR φ : ℝ) (periodic : Bool) {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) (per : Bool)
    (l r : T → ι × ι)
    (hN : ∀ ζ₀ ∈ K, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, (∀ n i j, ‖passR (H ζ) n false 0 i j‖ ≤ C) ∧
      ∀ t, ‖a ζ t 0‖ + ‖deriv (a ζ t) 0‖ ≤ C)
    (hd : ∀ Z : ℝ, ∃ C : ℝ, ∀ b w : ℝ, |b| ≤ β → |w| ≤ Z → ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ (r : Bool) (i j : ι), Both (rootAt b w Δ)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - d b w ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L))) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < L₀ ∧ ∀ b : ℝ, |b| ≤ β → ∀ L : ℕ, L₀ ≤ L → ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ,
      HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
      ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ), Eigen Δ gL gR φ periodic e E →
      ∀ ζ ∈ K, ∀ F : I → ℂ, (∀ i, L * ‖F i‖ ≤
        k * ‖⟪liftVector (e i), op (∑ t, insertR per (H ζ) (a ζ) l r (d b z ζ) L t) (liftVector (e i))⟫_ℂ‖) →
      ∑ i, boltzmann (fun i => -b * E i) i * ‖F i‖ ≤ C * ((L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L)) := by
  obtain ⟨B, hB⟩ := compact_const hK (P := fun C ζ => (∀ n i j, ‖passR (H ζ) n false 0 i j‖ ≤ C) ∧
    ∀ t, ‖a ζ t 0‖ + ‖deriv (a ζ t) 0‖ ≤ C) (fun C C' ζ h1 h2 => ⟨fun n i j => (h2.1 n i j).trans h1,
      fun t => (h2.2 t).trans h1⟩) hN
  obtain ⟨Q, L₁, hQ, H₁⟩ := mean_vector (max (max β |Δ|) (max |gL| |gR|)) hε
  obtain ⟨c₀, C₀, Z, L₂, _, _, H₂⟩ := limit_free (pairBound_nonneg (max β |Δ|) (max β |Δ|)) hε
  obtain ⟨C₁, h₁⟩ := hd Z
  refine ⟨k * (Fintype.card T * (|B| * ((|B|+1)*(|B|+1) + 2*(|B|+1)*(Q*|C₁|)))), max (max L₁ L₂) 3, by omega,
    fun b hβ L hL M hM hM' z hz I _ _ e E he ζ hζ F hF => ?_⟩
  have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : 3 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0:ℝ) < L := Nat.cast_pos.2 (by omega)
  have hz' := (H₂ b Δ (pairBound_mono (hβ.trans (le_max_left ..)) (le_max_right ..)) L hL2 (by omega) M hM hM' z (SlopeIX.subgradient_of_hasDerivAt (pressure_convex b Δ) hz)).1
  have h2 := h₁ b z hβ hz' ζ hζ L (by omega)
  obtain ⟨hB1, hB2⟩ := hB ζ hζ
  have hp := boltzmann_nonneg fun i => -b * E i
  have hs : (0:ℝ) ≤ Real.sqrt (Real.log L / L) := Real.sqrt_nonneg _
  have h3 : ∀ (r : Bool) (i j : ι), Both (rootAt b z Δ) (derC (H ζ) (d b z ζ) L r i j)
      (L * (|C₁| * Real.sqrt (Real.log L / L))) := fun r i j =>
    derC_both (by omega) ((h2 r i j).le (mul_le_mul_of_nonneg_right (le_abs_self _) hs))
  have h4 : ∀ p : ι × ι, Both (rootAt b z Δ) (backC per (H ζ) (d b z ζ) L p)
      (L * (|C₁| * Real.sqrt (Real.log L / L))) := fun p => by
    cases per
    · exact h3 true p.1 p.2
    · refine Both.of_norm ?_
      change ‖(0 : Physical L)‖ ≤ _
      rw [norm_zero]
      positivity
  have h5 := mean_insert (S := rootAt b z Δ) (p := boltzmann fun i => -b * E i) (x := fun i => liftVector (e i)) hp
    (sum_boltzmann _) (lift_unit e) (Q := Q * (L:ℝ)^(1/4 : ℝ)) (B := |B|+1) (W := |B|)
    (δ := L * (|C₁| * Real.sqrt (Real.log L / L))) (by positivity)
    (H₁ b Δ gL gR φ (hβ.trans ((le_max_left _ _).trans (le_max_left _ _))) ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) periodic L hL1 M hM hM' z hz
        e E he)
    (T := T) (k := fun t => a ζ t 0) (k' := fun t => deriv (a ζ t) 0) (X := fun t => backR per (H ζ) L 0 (l t))
    (X' := fun t => backC per (H ζ) (d b z ζ) L (l t)) (Y := fun t => passR (H ζ) L false 0 (r t).1 (r t).2)
    (Y' := fun t => derC (H ζ) (d b z ζ) L false (r t).1 (r t).2) (fun t => (hB2 t).trans (le_abs_self B))
    (fun t => (AxPass.backR_norm per hB1 L (l t)).trans (add_le_add_left (le_abs_self B) 1))
    (fun t => (hB1 L _ _).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (fun t => h4 (l t))
    fun t => h3 false _ _
  obtain ⟨h6, h7⟩ := rate_arith hL3
  generalize hρ : (L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L) = ρ at h6 h7 ⊢
  have h8 : 1 ≤ L * ρ := by rwa [div_le_iff₀ hL0, mul_comm] at h7
  have h9 : ∑ i, boltzmann (fun i => -b * E i) i * (L * ‖F i‖) ≤
      k * (Fintype.card T * (|B| * ((|B|+1)*(|B|+1) + 2*(|B|+1)*(Q * (L:ℝ)^(1/4 : ℝ) *
        (L * (|C₁| * Real.sqrt (Real.log L / L))))))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 hk)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (hF i) (hp i)
  have h10 : Q * (L:ℝ)^(1/4 : ℝ) * (L * (|C₁| * Real.sqrt (Real.log L / L))) = (Q * |C₁|) * (L * ρ) := by
    rw [← h6]; ring
  rw [h10] at h9
  have h11 : ∑ i, boltzmann (fun i => -b * E i) i * (L * ‖F i‖) = L * ∑ i, boltzmann (fun i => -b * E i) i * ‖F i‖ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h11] at h9
  refine le_of_mul_le_mul_left (h9.trans ?_) hL0
  have h12 : (|B|+1)*(|B|+1) + 2*(|B|+1)*(Q * |C₁| * (L * ρ)) ≤ ((|B|+1)*(|B|+1) + 2*(|B|+1)*(Q*|C₁|)) * (L*ρ) := by
    have h13 : 0 ≤ (|B|+1)*(|B|+1) := by positivity
    linarith [mul_le_mul_of_nonneg_left h8 h13]
  calc _ ≤ k * (Fintype.card T * (|B| * (((|B|+1)*(|B|+1) + 2*(|B|+1)*(Q*|C₁|)) * (L*ρ)))) := by gcongr
    _ = _ := by ring

theorem ring_compact (hK : IsCompact K) (β Δ gL gR φ : ℝ) (periodic : Bool) {ε : ℝ} (hε : 0 < ε) (per : Bool) (l r : T → ι × ι)
    {c : ℂ} (hc : c ≠ 0) (hs : ∀ ζ ∈ K, Returns.Smooth (H ζ)) (ha : ∀ ζ ∈ K, ∀ t, DifferentiableAt ℂ (a ζ t) 0)
    (hN : ∀ ζ₀ ∈ K, ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ζ₀, (∀ n i j, ‖passR (H ζ) n false 0 i j‖ ≤ C) ∧
      ∀ t, ‖a ζ t 0‖ + ‖deriv (a ζ t) 0‖ ≤ C)
    (hd : ∀ Z : ℝ, ∃ C : ℝ, ∀ b w : ℝ, |b| ≤ β → |w| ≤ Z → ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ (r : Bool) (i j : ι), Both (rootAt b w Δ)
      ((L:ℂ)⁻¹ • derR (H ζ) L r i j - d b w ζ • passR (H ζ) L r 0 i j) (C * Real.sqrt (Real.log L / L))) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 < L₀ ∧ ∀ b : ℝ, |b| ≤ β → ∀ L : ℕ, L₀ ≤ L → ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ,
      HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
      ∀ {I : Type} [Fintype I] [Nonempty I] (e : SectorBasis I L M) (E : I → ℝ), Eigen Δ gL gR φ periodic e E →
      ∀ ζ ∈ K, ∀ (A B : I → ℂ → ℂ) (D : ℂ → ℂ), (∀ i, DifferentiableAt ℂ (A i) ζ) →
      (∀ i, DifferentiableAt ℂ (B i) ζ) → (∀ i, ∀ᶠ y in 𝓝 (0:ℂ), ringR per (H ζ) (a ζ) l r L (2*c*y) *ᵥ
        (liftVector (e i)).ofLp = (B i (ζ+y) * A i (ζ-y) / D ζ) • (liftVector (e i)).ofLp) →
      ∑ i, boltzmann (fun i => -b * E i) i *
        ‖SplitIX.difference (scale per L) (A i) (B i) D ζ - A i ζ * B i ζ / D ζ * (c * d b z ζ)‖ ≤
          C * ((L:ℝ)^(-(1/4) : ℝ) * Real.sqrt (Real.log L)) := by
  obtain ⟨C, L₀, hL₀, H₁⟩ := insert_compact hK β Δ gL gR φ periodic hε (norm_nonneg c) per l r hN hd
  refine ⟨C, L₀, hL₀, fun b hβ L hL M hM hM' z hz I _ _ e E he ζ hζ A B D hA hB hring =>
    H₁ b hβ L hL M hM hM' z hz e E he ζ hζ _ fun i => ?_⟩
  have hL0 : 0 < L := hL₀.trans_le hL
  obtain ⟨h0, v, h1, h2⟩ := AxPass.difference_action hc (S := ringR per (H ζ) (a ζ) l r L)
    (fun x y => AxPass.ring_diff per l r (hs ζ hζ) (ha ζ hζ) L x y) (hA i) (hB i) (hring i)
  have h3 : ⟪liftVector (e i), op (∑ t, insertR per (H ζ) (a ζ) l r (d b z ζ) L t) (liftVector (e i))⟫_ℂ =
      v - mult per * L * d b z ζ * (A i ζ * B i ζ / D ζ) := by
    refine inner_eigen (lift_unit e i) ?_
    rw [← AxPass.ring_error per l r (hs ζ hζ) (ha ζ hζ), Matrix.sub_mulVec, Matrix.smul_mulVec, h0, h1, smul_smul, sub_smul]
  have h4 := rn_ne per hL0
  have h5 : SplitIX.difference (scale per L) (A i) (B i) D ζ - A i ζ * B i ζ / D ζ * (c * d b z ζ) =
      c * (v - mult per * L * d b z ζ * (A i ζ * B i ζ / D ζ)) / (mult per * L) := by
    rw [h2, scale_cast]
    generalize A i ζ * B i ζ / D ζ = P
    generalize mult per * (L:ℂ) = R at h4
    field_simp
  have h6 : (0:ℝ) < L := Nat.cast_pos.2 hL0
  have h7 := AxPass.one_le_mult per
  rw [h3, h5, norm_div, norm_mul, norm_mul, Complex.norm_natCast, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc _ = ‖c‖ * ‖v - mult per * L * d b z ζ * (A i ζ * B i ζ / D ζ)‖ * L := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h6.le h7) (by positivity)

#print axioms insert_compact
#print axioms ring_compact
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
