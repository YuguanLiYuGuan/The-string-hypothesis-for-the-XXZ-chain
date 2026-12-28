import Bridge.StepsBase
import Bridge.AxisSplitThm

/-!
The estimate (3.13), 04_inversion.tex:300-318, for the derivative of a pass M_L(λ) of (3.7): entrywise
‖L⁻¹M'_L - d_D M_L‖_{2,0} ≤ C√((log L)/L), and likewise for the adjoint, with d_D at the same field as the norm.  Here
‖·‖_{2,0} is the norm of the Gibbs state of the free chain, and `Both S A c` states ‖A‖_{2,0} ≤ c and ‖A†‖_{2,0} ≤ c for the
state S.  This file contains the parts that are common to all Δ, for families of local matrices, so that the constants are
uniform on compact sets of spectral parameters and for all fields near a given one.  The chains are in
`StepsNormPassChain.lean`.

* `caps_family`: the constants `AxPass.CapsR` for a family, if the passes are bounded and their residual parts decay exponentially
  (Lemma 3.1).
* `family_bound`: the centred derivative M'_L - L d M_L is at most C√(L+1) in both norms.  The residual parts at the two ends are
  cut off after about √L sites, and the variance of the sum of the translates in between is O(L) by the exponential clustering of
  the Gibbs state.
* `family_rate`: (3.13).
* `der_compact`, `resid_unif`, `rate_sinh`: the hypotheses for the weight sinh from Lemma 3.1 on compact sets.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves)
open AxPass

section Family
variable {ι X : Type} [Fintype ι] [DecidableEq ι] {H : X → Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {b z Δ B K δ : ℝ}

private theorem linear {κ : Type} [Fintype κ] {n : ℕ} {Y : ℝ} (c : κ → ℂ) (T : κ → Physical n) (h : ∀ i, ‖T i‖ ≤ Y) :
    ‖∑ i, c i • T i‖ ≤ (∑ i, ‖c i‖) * Y := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)))

/-- The constants of `CapsR` for a family of local matrices whose passes are bounded and whose residual parts decay
exponentially with common constants. -/
theorem caps_family (hl : ∀ s, Laws (H s) e f) {R S W g : ℝ} (hR : 0 < R) (hn : ∀ s n i j, ‖passR (H s) n false 0 i j‖ ≤ R)
    (hS : ∀ s, ∑ i, ∑ j, ‖derC (H s) 0 1 false i j‖ ≤ S) (hW : 0 < W) (hg : 0 < g)
    (hw : ∀ᶠ w in 𝓝 z, ∀ s n i j, Both (rootAt b w Δ) (resR (H s) e f n i j) (W * Real.exp (-g*n))) :
    ∃ B K δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ᶠ w in 𝓝 z, ∀ s, CapsR (H s) e f b w Δ B K δ := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size (continuous_const (y := b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y := Δ))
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
  filter_upwards [hw, show Z ∈ 𝓝 z from Icc_mem_nhds (by linarith) (by linarith)] with w hw hz s
  refine ⟨hB, cutConstant_pos _, hg, xxz_cut (hJ ⟨w, hz⟩), fun i => ?_, fun n i => ?_, fun n i j => ?_, fun n i j => ?_,
    fun n d i j => ?_, fun n d i => ?_, fun n d => ?_⟩
  · exact (single_le_sum (f := fun j => ‖e j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by simp only [B]; linarith)
  · exact (linear _ _ fun j => hn s n j i).trans (by simp only [B]; linarith)
  · exact (hn s n i j).trans (by simp only [B]; linarith)
  · exact (hw s n i j).le (mul_le_mul_of_nonneg_right (by simp only [B]; linarith) (Real.exp_pos _).le)
  · exact (hv s n d i j).trans (by gcongr; simp only [B]; linarith)
  · exact (hY' s n d i).trans (by gcongr; simp only [B]; linarith)
  · exact (hT' s n d).trans (by gcongr; simp only [B]; linarith)

variable [Nonempty ι]

/-- **The centred derivative of the pass is O(√n)** in both Hilbert-Schmidt norms, with one constant for the family and for all
fields near z.  The means `centreR` are bounded. -/
theorem family_bound (hl : ∀ s, Laws (H s) e f) (hq : ∀ s k, Preserves (respR (H s) e f k)) (hB : 0 < B) (hδ : 0 < δ)
    (hc : ∀ᶠ w in 𝓝 z, ∀ s, CapsR (H s) e f b w Δ B K δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 z, ∀ s, ‖centreR (H s) e f b w Δ‖ ≤ C ∧ ∀ (n : ℕ) (i j : ι),
      Both (rootAt b w Δ) (derC (H s) (centreR (H s) e f b w Δ) n false i j) (C * Real.sqrt (n+1)) := by
  obtain ⟨J, hJ⟩ := field_bound b z Δ
  obtain ⟨C, γ, hC, hg, hu⟩ := clusters b z Δ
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
  filter_upwards [hc, hJ, hu] with w hc hj hu s
  have h0 := hc s
  have hX := diffF_preserves (respR (H s) e f) (hq s)
  have h1 := fun k => (h0.increment (hl s) k).1
  have h2 := fun k => (h0.increment (hl s) k).2
  have ht (n : ℕ) : Both (rootAt b w Δ) (trC (H s) e f (centreR (H s) e f b w Δ) n) (D * Real.sqrt n) := by
    rw [trC_block (hl s)]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [blockDifference_zero]
      exact Both.of_norm (by simp)
    · rw [blockDifference_order]
      have hr := (block_local_returns hX h1 h2).xxz hI hj (translates_inserted false _)
      refine (Both.of_add (length_sum_both hn (free_self b w Δ) hI' hC hg hδ hr (hu.1 _ hX) (hu.2 n))).le ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  have hd : ‖centreR (H s) e f b w Δ‖ ≤ N := by
    have h3 := finiteR_error (hl s) b w Δ (centreR (H s) e f b w Δ) one_pos
    have h4 : freeNorm (rootAt b w Δ) (trC (H s) e f (centreR (H s) e f b w Δ) 1) ≤ D := by
      simpa using (ht 1).fwd
    have h5 : ‖finiteR (H s) e f b w Δ 1‖ ≤ B := by
      unfold finiteR
      rw [Nat.cast_one, div_one]
      refine (mean_le_freeNorm (H := freeExponent b w Δ) (free_self b w Δ 1) _).trans ?_
      refine (Both.of_norm (b := b) (z := w) (Δ := Δ) ?_).fwd
      rw [← trC_zero]
      simpa using h0.tr 1 0
    have h6 := norm_sub_norm_le (centreR (H s) e f b w Δ) (finiteR (H s) e f b w Δ 1)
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
    calc B * (1+‖centreR (H s) e f b w Δ‖) * n ≤ B * (1+N) * (4 * Real.sqrt (n+1)) := by gcongr
      _ = B*(1+N)*4 * Real.sqrt (n+1) := by ring
      _ ≤ _ := by gcongr; linarith [abs_nonneg G]

/-- **(3.13) for a family of local matrices**: ‖L⁻¹M'_L - d M_L‖ ≤ C√((log L)/L) for L ≥ 2 sites, in both orders of the sites and
for the adjoint. -/
theorem family_rate (hl : ∀ s, Laws (H s) e f) (hq : ∀ s k, Preserves (respR (H s) e f k)) (hB : 0 < B) (hδ : 0 < δ)
    (hc : ∀ᶠ w in 𝓝 z, ∀ s, CapsR (H s) e f b w Δ B K δ) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : ι), Both (rootAt b w Δ)
      ((L:ℂ)⁻¹ • derR (H s) L r i j - centreR (H s) e f b w Δ • passR (H s) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨C, hC, h⟩ := family_bound hl hq hB hδ hc
  refine ⟨2*C, h.mono fun w hw s L hL r i j => ?_⟩
  have h1 : Both (rootAt b w Δ) (derC (H s) (centreR (H s) e f b w Δ) L r i j) (C * Real.sqrt (L+1)) := by
    cases r
    · exact (hw s).2 L i j
    · exact reflect_both ((hw s).2 L i j)
  have hL0 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0:ℝ) < L := by linarith
  have h2 : (L:ℂ)⁻¹ • derR (H s) L r i j - centreR (H s) e f b w Δ • passR (H s) L r 0 i j =
      (L:ℂ)⁻¹ • derC (H s) (centreR (H s) e f b w Δ) L r i j := by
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


/-! ### The three weights -/

section Weights
variable {φ : ℂ → ℂ} {M : ℕ} {η : ℂ} {b z Δ : ℝ}

/-- The derivative of one local matrix is bounded for spectral parameters in a compact set. -/
theorem der_compact {W : Set ℂ} (hφ : ∀ v, AnalyticAt ℂ φ v) (hg : ∀ u ∈ W, scalarF φ M η u ≠ 0) (hW : IsOpen W) {v : ℂ → ℂ}
    (hv : Continuous v) {K : Set ℂ} (hK : IsCompact K) (h : ∀ ζ ∈ K, v ζ ∈ W) :
    ∃ S : ℝ, ∀ ζ ∈ K, ∑ i, ∑ j, ‖derC (localF φ M η (v ζ)) 0 1 false i j‖ ≤ S := by
  have h0 : ∀ ζ : ℂ, 0 ≤ ∑ i, ∑ j, ‖derC (localF φ M η (v ζ)) 0 1 false i j‖ :=
    fun ζ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨S, hS⟩ := SplitIX.bound_on_compact
    (F := fun (_ : Σ _ : ℕ, Unit) ζ => ((∑ i, ∑ j, ‖derC (localF φ M η (v ζ)) 0 1 false i j‖ : ℝ) : ℂ)) hK fun ζ₀ hζ => by
      obtain ⟨C, -, hC⟩ := der_bounded hφ hg hW hv.continuousAt (h ζ₀ hζ)
      exact ⟨C, hC.mono fun ζ h1 _ => by rwa [Complex.norm_real, Real.norm_of_nonneg (h0 ζ)]⟩
  refine ⟨S, fun ζ hζ => ?_⟩
  have h1 := hS ⟨0, ()⟩ ζ hζ
  rwa [Complex.norm_real, Real.norm_of_nonneg (h0 ζ)] at h1

/-- The residual part of the pass with the weight sinh in terms of the entries on the quotient by the scalars, with a constant
that does not depend on the spectral parameter. -/
theorem resid_unif (hp : ScalarQuotient.Interior M η) : ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (n : ℕ) (S : Product.State) (c : ℝ), 0 ≤ c →
    (∀ i j, let A := ScalarQuotient.entry M η u (order false n) i j
      freeNorm S A + freeNorm S Aᴴ ≤ c) → ∀ i j, Both S (Opp.resid hp u n i j) (C * c) := by
  obtain ⟨H, hH⟩ := (Set.finite_range fun t : Aux M × Aux M × ScalarQuotient.Coord M × ScalarQuotient.Coord M =>
    ‖Opp.coeff hp t.1 t.2.1 t.2.2.1 t.2.2.2‖).bddAbove
  refine ⟨2 * (Fintype.card (ScalarQuotient.Coord M × ScalarQuotient.Coord M) * |H|) + 1, by positivity,
    fun u n S c hc h i j => ?_⟩
  have e : Opp.resid hp u n i j = ∑ x : ScalarQuotient.Coord M × ScalarQuotient.Coord M, Opp.coeff hp i j x.1 x.2 •
      ScalarQuotient.entry M η u (order false n) x.1 x.2 := by
    rw [Fintype.sum_prod_type]
    exact Opp.rem_eq ..
  rw [e]
  refine Both.of_add ((Terminal.freeNorm_terms (S := S)
    (fun x : ScalarQuotient.Coord M × ScalarQuotient.Coord M => ScalarQuotient.entry M η u (order false n) x.1 x.2)
    (fun x => Opp.coeff hp i j x.1 x.2) hc (abs_nonneg H)
    (fun x => (hH (Set.mem_range_self (i, j, x))).trans (le_abs_self _)) (fun x => h x.1 x.2)).trans ?_)
  rw [add_mul, one_mul]
  simp only [mul_assoc]
  exact le_add_of_nonneg_right hc
/-- (3.13) for the weight sinh and a family of spectral parameters u_s, from bounds of the pass and of the entries on the quotient
by the scalars that hold for all members of the family. -/
theorem rate_sinh (hp : ScalarQuotient.Interior M η) {X : Type} (u : X → ℂ)
    (hg : ∀ s, Step61.Site.Fusion.Spin.scalar M η (u s) ≠ 0) {R S W g : ℝ} (hR : 0 < R)
    (hn : ∀ s n i j, ‖Opp.normal M η (u s) n i j‖ ≤ R)
    (hS : ∀ s, ∑ i, ∑ j, ‖derC (localF Complex.sinh M η (u s)) 0 1 false i j‖ ≤ S) (hW : 0 < W) (hg' : 0 < g)
    (hw : ∀ᶠ w in 𝓝 z, ∀ s n (i j : ScalarQuotient.Coord M), let A := ScalarQuotient.entry M η (u s) (order false n) i j
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ W * Real.exp (-g*n)) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ (s : X) (L : ℕ), 2 ≤ L → ∀ (r : Bool) (i j : Aux M), Both (rootAt b w Δ)
      ((L:ℂ)⁻¹ • derR (localF Complex.sinh M η (u s)) L r i j -
        Opp.centre hp (u s) b Δ w • passR (localF Complex.sinh M η (u s)) L r 0 i j) (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨F, hF, hf⟩ := resid_unif hp
  have hl := fun s => laws_sinh hp (hg s)
  obtain ⟨B, K, δ, hB, hδ, hc⟩ := caps_family (Δ := Δ) (b := b) (z := z) hl hR
    (fun s n i j => by rw [PairAxis.passR_sinh, ← Opp.normal_P]; exact hn s n i j) hS (mul_pos hF hW) hg'
    (hw.mono fun w h s n i j => by
      rw [PairAxis.resR_sinh hp, mul_assoc]
      exact hf (u s) n _ _ (by positivity) (h s n) i j)
  obtain ⟨C, hC⟩ := family_rate hl (fun s => respR_preserves (graded_localF Complex.sinh_zero _)) hB hδ hc
  refine ⟨C, hC.mono fun w h s L hL r i j => ?_⟩
  rw [← centreR_sinh hp]
  exact h s L hL r i j
end Weights

#print axioms caps_family
#print axioms family_bound
#print axioms family_rate
#print axioms rate_sinh
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
