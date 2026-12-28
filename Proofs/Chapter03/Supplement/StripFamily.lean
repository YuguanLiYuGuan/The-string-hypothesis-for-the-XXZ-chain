import ProofFieldJoint
import Bridge.StepsNormPassChain

/-! Lemma 3.7(ii). Adapted from Bridge/StepsNormPass.lean. One constant for the whole
compact family of pairs (b,z), all spectral points, all lengths and both orders. -/
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
variable {Ξ : Type} [TopologicalSpace Ξ] [CompactSpace Ξ] {b z : Ξ → ℝ}
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves)
open AxPass

section Family
variable {ι X : Type} [Fintype ι] [DecidableEq ι] {H : X → Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {Δ B K δ : ℝ}

private theorem linear {κ : Type} [Fintype κ] {n : ℕ} {Y : ℝ} (c : κ → ℂ) (T : κ → Physical n) (h : ∀ i, ‖T i‖ ≤ Y) :
    ‖∑ i, c i • T i‖ ≤ (∑ i, ‖c i‖) * Y := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)))

theorem caps_family_uniform (hb : Continuous b) (hz : Continuous z) (hl : ∀ s, Laws (H s) e f) {R S W g : ℝ} (hR : 0 < R) (hn : ∀ s n i j, ‖passR (H s) n false 0 i j‖ ≤ R)
    (hS : ∀ s, ∑ i, ∑ j, ‖derC (H s) 0 1 false i j‖ ≤ S) (hW : 0 < W) (hg : 0 < g)
    (hw : ∀ w : Ξ, ∀ s n i j, Both (rootAt (b w) (z w) Δ) (resR (H s) e f n i j) (W * Real.exp (-g*n))) :
    ∃ B K δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ w : Ξ, ∀ s, CapsR (H s) e f (b w) (z w) Δ B K δ := by
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size hb hz (continuous_const (y := Δ))
  let E := ∑ j, ‖e j‖
  let A := (∑ i, ‖f i‖) * R
  let V := R * |S| * R + R
  let Y := E * V
  let T := (∑ i, ‖f i‖) * Y
  have hE : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  have hF : 0 ≤ ∑ i, ‖f i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := mul_nonneg hF hR.le
  have hV : 0 ≤ V := by positivity
  have hY : 0 ≤ Y := mul_nonneg hE hV
  have hT : 0 ≤ T := mul_nonneg hF hY
  have hv (s : X) (n : ℕ) (d : ℂ) (i j : ι) : ‖derC (H s) d n false i j‖ ≤ V * (1+‖d‖) * n := by
    refine (der_norm (hl s).smooth hR.le (hn s) n d i j).trans ?_
    have h1 : siteCost (H s) false R ≤ R * |S| * R := by
      unfold siteCost
      have h2 : ∑ a, ∑ b, ‖derC (H s) 0 1 false b a‖ ≤ |S| := (Finset.sum_comm).le.trans ((hS s).trans (le_abs_self S))
      gcongr
    have h3 : siteCost (H s) false R + R ≤ V := by simp only [V]; linarith
    gcongr
  have hY' (s : X) (n : ℕ) (d : ℂ) (i : ι) : ‖colC (H s) e d n i‖ ≤ Y * (1+‖d‖) * n :=
    (linear _ _ (hv s n d i)).trans (le_of_eq (by simp only [Y, E]; ring))
  have hT' (s : X) (n : ℕ) (d : ℂ) : ‖trC (H s) e f d n‖ ≤ T * (1+‖d‖) * n :=
    (linear _ _ (hY' s n d)).trans (le_of_eq (by simp only [T]; ring))
  let B := R+A+V+Y+T+E+W
  have hB : 0 < B := by positivity
  refine ⟨B, cutConstant J, g, hB, hg, ?_⟩
  intro w s
  specialize hw w
  refine ⟨hB, cutConstant_pos _, hg, xxz_cut (hJ w), fun i => ?_, fun n i => ?_, fun n i j => ?_, fun n i j => ?_,
    fun n d i j => ?_, fun n d i => ?_, fun n d => ?_⟩
  · exact (single_le_sum (f := fun j => ‖e j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by simp only [B]; linarith)
  · exact (linear _ _ fun j => hn s n j i).trans (by simp only [B]; linarith)
  · exact (hn s n i j).trans (by simp only [B]; linarith)
  · exact (hw s n i j).le (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) (Real.exp_pos _).le)
  · exact (hv s n d i j).trans (by gcongr; simp only [B]; linarith)
  · exact (hY' s n d i).trans (by gcongr; simp only [B]; linarith)
  · exact (hT' s n d).trans (by gcongr; simp only [B]; linarith)

variable [Nonempty ι]

theorem family_bound_uniform (hb : Continuous b) (hz : Continuous z) (hl : ∀ s, Laws (H s) e f) (hq : ∀ s k, Preserves (respR (H s) e f k)) (hB : 0 < B) (hδ : 0 < δ)
    (hc : ∀ w : Ξ, ∀ s, CapsR (H s) e f (b w) (z w) Δ B K δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ξ, ∀ s, ‖centreR (H s) e f (b w) (z w) Δ‖ ≤ C ∧ ∀ (n : ℕ) (i j : ι),
      Both (rootAt (b w) (z w) Δ) (derC (H s) (centreR (H s) e f (b w) (z w) Δ) n false i j) (C * Real.sqrt (n+1)) := by
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size hb hz (continuous_const (y := Δ))
  obtain ⟨C, γ, hC, hg, hu⟩ := compact_link_bulk hb hz (continuous_const (y := Δ)) Clu.bergamaschiChen
  have hι := card_pos (ι := ι)
  have hKJ := cutConstant_pos J
  let I := incCost ι B K δ
  have hI : 0 ≤ I := by simp only [I, incCost]; positivity
  let I' := (1+cutConstant J)*I
  have hI' : 0 ≤ I' := by positivity
  have hp := blockCost_nonneg hI' hδ C γ
  let D := 2 * blockCost I' C γ δ + 1
  have hD : 0 < D := by positivity
  let N := B + 2*D
  have hN : 0 < N := by positivity
  let G := twoCostR ι B K (1+N) D * (2+δ⁻¹)
  refine ⟨N + |G| + B*(1+N)*4, by positivity, ?_⟩
  intro w s
  have hj := hJ w
  specialize hu w
  specialize hc w
  have h0 := hc s
  have hX := diffF_preserves (respR (H s) e f) (hq s)
  have h1 := fun k => (h0.increment (hl s) k).1
  have h2 := fun k => (h0.increment (hl s) k).2
  have ht (n : ℕ) : Both (rootAt (b w) (z w) Δ) (trC (H s) e f (centreR (H s) e f (b w) (z w) Δ) n) (D * Real.sqrt n) := by
    rw [trC_block (hl s)]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [blockDifference_zero]
      exact Both.of_norm (by simp)
    · rw [blockDifference_order]
      have hr := (block_local_returns hX h1 h2).xxz hI hj (translates_inserted false _)
      refine (Both.of_add (length_sum_both hn (free_self (b w) (z w) Δ) hI' hC hg hδ hr (hu.1 _ hX) (hu.2 n))).le ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  have hd : ‖centreR (H s) e f (b w) (z w) Δ‖ ≤ N := by
    have h3 := finiteR_error (hl s) (b w) (z w) Δ (centreR (H s) e f (b w) (z w) Δ) one_pos
    have h4 : freeNorm (rootAt (b w) (z w) Δ) (trC (H s) e f (centreR (H s) e f (b w) (z w) Δ) 1) ≤ D := by
      simpa using (ht 1).fwd
    have h5 : ‖finiteR (H s) e f (b w) (z w) Δ 1‖ ≤ B := by
      unfold finiteR
      rw [Nat.cast_one, div_one]
      refine (mean_le_freeNorm (H := freeExponent (b w) (z w) Δ) (free_self (b w) (z w) Δ 1) _).trans ?_
      refine (Both.of_norm (b := b w) (z := z w) (Δ := Δ) ?_).fwd
      rw [← trC_zero]
      simpa using h0.tr 1 0
    have h6 := norm_sub_norm_le (centreR (H s) e f (b w) (z w) Δ) (finiteR (H s) e f (b w) (z w) Δ 1)
    rw [norm_sub_rev] at h6
    rw [Nat.cast_one, div_one] at h3
    simp only [N]
    linarith
  have hG : G ≤ N + |G| + B*(1+N)*4 := by linarith [le_abs_self G, show 0 ≤ B*(1+N)*4 by positivity]
  refine ⟨hd.trans (by linarith [abs_nonneg G, show 0 ≤ B*(1+N)*4 by positivity]), fun n i j => ?_⟩
  rcases le_or_gt 16 n with hn | hn
  · refine (h0.grow (hl s) (J := 1+N) (by linarith) hD (fun n => (ht n).le ?_) n hn i j).le ?_
    · gcongr; linarith
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
  · refine Both.of_norm ((h0.der n _ i j).trans ?_)
    have h3 : (n:ℝ) ≤ 4 * Real.sqrt (n+1) := by
      have h4 : (n:ℝ) < 16 := by exact_mod_cast hn
      have h5 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h6 := Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
      have h7 := Real.sqrt_nonneg ((n:ℝ)+1)
      nlinarith
    calc B * (1+‖centreR (H s) e f (b w) (z w) Δ‖) * n ≤ B * (1+N) * (4 * Real.sqrt (n+1)) := by gcongr
      _ = B*(1+N)*4 * Real.sqrt (n+1) := by ring
      _ ≤ _ := by gcongr; linarith [abs_nonneg G]

theorem family_rate_uniform (hb : Continuous b) (hz : Continuous z) (hl : ∀ s, Laws (H s) e f) (hq : ∀ s k, Preserves (respR (H s) e f k)) (hB : 0 < B) (hδ : 0 < δ)
    (hc : ∀ w : Ξ, ∀ s, CapsR (H s) e f (b w) (z w) Δ B K δ) :
    ∃ C : ℝ, ∀ w : Ξ, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : ι), Both (rootAt (b w) (z w) Δ)
      ((L:ℂ)⁻¹ • derR (H s) L r i j - centreR (H s) e f (b w) (z w) Δ • passR (H s) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨C, hC, h⟩ := family_bound_uniform hb hz hl hq hB hδ hc
  refine ⟨2*C, fun w s L hL r i j => ?_⟩
  have hw := h w
  have h1 : Both (rootAt (b w) (z w) Δ) (derC (H s) (centreR (H s) e f (b w) (z w) Δ) L r i j) (C * Real.sqrt (L+1)) := by
    cases r
    · exact (hw s).2 L i j
    · exact reflect_both ((hw s).2 L i j)
  have hL0 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0:ℝ) < L := by linarith
  have h2 : (L:ℂ)⁻¹ • derR (H s) L r i j - centreR (H s) e f (b w) (z w) Δ • passR (H s) L r 0 i j =
      (L:ℂ)⁻¹ • derC (H s) (centreR (H s) e f (b w) (z w) Δ) L r i j := by
    have h3 : (L:ℂ) ≠ 0 := by exact_mod_cast hL1.ne'
    rw [derC, smul_sub, smul_smul, inv_mul_cancel_left₀ h3]
  rw [h2]
  refine (h1.scale (v := (L:ℂ)⁻¹) (J := (L:ℝ)⁻¹) (by rw [norm_inv, Complex.norm_natCast])).le ?_
  have h4 : (L:ℝ)⁻¹ * Real.sqrt (L+1) ≤ 2 * Real.sqrt (Real.log L / L) := by
    have h5 : (0.69:ℝ) < Real.log L := by
      have := Real.log_le_log two_pos hL0
      linarith [Real.log_two_gt_d9]
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq two_pos.le], ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_sq (show (0:ℝ) ≤ (L:ℝ)⁻¹ by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_pow, inv_mul_eq_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hL1]
    nlinarith [mul_pos hL1 hL1]
  calc (L:ℝ)⁻¹ * (C * Real.sqrt (L+1)) = C * ((L:ℝ)⁻¹ * Real.sqrt (L+1)) := by ring
    _ ≤ C * (2 * Real.sqrt (Real.log L / L)) := by gcongr
    _ = _ := by ring
end Family



section Weights
variable {φ : ℂ → ℂ} {M : ℕ} {η : ℂ} {Δ : ℝ}

theorem rate_sinh_uniform (hb : Continuous b) (hz : Continuous z) (hp : ScalarQuotient.Interior M η) {X : Type} (u : X → ℂ)
    (hg : ∀ s, Step61.Site.Fusion.Spin.scalar M η (u s) ≠ 0) {R S W g : ℝ} (hR : 0 < R)
    (hn : ∀ s n i j, ‖Opp.normal M η (u s) n i j‖ ≤ R)
    (hS : ∀ s, ∑ i, ∑ j, ‖derC (localF Complex.sinh M η (u s)) 0 1 false i j‖ ≤ S) (hW : 0 < W) (hg' : 0 < g)
    (hw : ∀ w : Ξ, ∀ s n (i j : ScalarQuotient.Coord M), let A := ScalarQuotient.entry M η (u s) (order false n) i j
      freeNorm (rootAt (b w) (z w) Δ) A + freeNorm (rootAt (b w) (z w) Δ) Aᴴ ≤ W * Real.exp (-g*n)) :
    ∃ C : ℝ, ∀ w : Ξ, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : Aux M), Both (rootAt (b w) (z w) Δ)
      ((L:ℂ)⁻¹ • derR (localF Complex.sinh M η (u s)) L r i j -
        Opp.centre hp (u s) (b w) Δ (z w) • passR (localF Complex.sinh M η (u s)) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨F, hF, hf⟩ := resid_unif hp
  have hl := fun s => laws_sinh hp (hg s)
  obtain ⟨B, K, δ, hB, hδ, hc⟩ := caps_family_uniform (Δ := Δ) hb hz hl hR
    (fun s n i j => by rw [PairAxis.passR_sinh, ← Opp.normal_P]; exact hn s n i j) hS (mul_pos hF hW) hg'
    (fun w s n i j => by
      have h := hw w
      rw [PairAxis.resR_sinh hp, mul_assoc]
      exact hf (u s) n _ _ (by positivity) (h s n) i j)
  obtain ⟨C, hC⟩ := family_rate_uniform hb hz hl (fun s => respR_preserves (graded_localF Complex.sinh_zero _)) hB hδ hc
  refine ⟨C, fun w s L hL r i j => ?_⟩
  have h := hC w
  rw [← centreR_sinh hp]
  exact h s L hL r i j
end Weights

#print axioms caps_family_uniform
#print axioms family_bound_uniform
#print axioms family_rate_uniform
#print axioms rate_sinh_uniform
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.CompactPass
end
