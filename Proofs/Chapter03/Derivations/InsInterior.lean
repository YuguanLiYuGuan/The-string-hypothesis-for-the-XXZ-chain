import AFOInsFamily

/-! The individual estimates at the three bullets of Lemma 3.7, Step 2.
For each translate a zero replaces an omitted term in the sum. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}
    {n k m : ℕ} {b w Δ B K δ : ℝ}

variable [Nonempty ι] {C γ D : ℝ} {L : ℕ}

def retain (m : ℕ) {N : ℕ} (X : Fin N → Physical n) (i : Fin N) :=
  if m ≤ i.val ∧ i.val+m < N then X i else 0

theorem omit_ends (m : ℕ) {N : ℕ} (X : Fin N → Physical n) (hb : 0 ≤ B)
    (h : ∀ i, ‖X i‖ ≤ B) :
    ‖(∑ i, X i) - ∑ i, retain m X i‖ ≤ 2*m*B := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hh (i : Fin N) : ‖X i - retain m X i‖ ≤ B := by
    unfold retain
    split <;> simp [hb,h]
  have ht (i : Fin N) (hl : m ≤ i.val) (hr : i.val+m < N) : ‖X i - retain m X i‖ ≤ 0 := by
    simp [retain,hl,hr]
  simpa using boundary_sum hb le_rfl _ hh ht

theorem omit_derivative (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (L m : ℕ) (i j : ι) :
    ‖derR H L false i j - ∑ x, retain m (siteR H 0 L false i j) x‖ ≤
      2*m*(B * (AxPass.card ι * (AxPass.card ι * B)) * B) := by
  have hb := h.pos
  have hi := AxPass.card_pos (ι:=ι)
  rw [← derC_zero, derC_sum hl.smooth]
  refine omit_ends m _ (by positivity) fun x => (site_raw_bound h.norm L i j x).trans ?_
  unfold siteCost
  have hs : (∑ a, ∑ b, ‖derC H 0 1 false b a‖) ≤ ∑ _ : ι, ∑ _ : ι, B :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => by simpa using h.der 1 0 b a
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hb.le) hb.le

theorem first_projection (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (k t : ℕ) (i j : ι) :
    Both (rootAt b w Δ)
      (passR H (k+t) false 0 i j - e i • join false (rowR H f k j) (1:Physical t))
      (AxPass.card ι * (Real.sqrt K*B*B) * Real.exp (-δ*k)) := by
  rw [project_pass hl]
  refine (Both.sum fun a => (h.res k a j).attach (Both.of_norm (h.norm t i a))
    h.kg.le h.cut).le (le_of_eq ?_)
  unfold AxPass.card
  ring

theorem radius_multiple (hL : 2 ≤ L) (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) :
    (radius C γ δ L:ℝ) ≤ (factor C γ δ * (δ/2)) * width δ L := by
  have hp : 0 < factor C γ δ := by linarith [factor_ge hc hg hd]
  refine (windows hL hc hg hd).2.1.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil ((2/δ)*Real.log L))
    (show 0 ≤ δ/2 by positivity))
  exact le_of_eq (by field_simp)

theorem retained_variance {G : Product.State} {X : Fin (n-k) → Physical n} {u : ℂ}
    (hG : IsSelfAdjoint (G n)) (hc : 1 ≤ C)
    (h₂ : TwoPoint (G n) C γ) (h : Local (G n) k X u B C γ)
    (he : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1) :
    (connected (G n) (∑ i, retain m X i) (∑ i, retain m X i)).re ≤
      n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2) := by
  have hp := Gibbs.Centered.remainder_nonneg (γ:=γ) (R:=k+1) (m:=m) (zero_le_one.trans hc)
  rw [connected_sum]
  simp only [Complex.re_sum]
  refine pair_sum hp (Nat.sub_le _ _) he _ ?_ ?_
  · intro i j
    unfold retain
    split_ifs
    · exact h.short_covariance hG i j
    all_goals simp [connected]; positivity
  · intro i j hs
    unfold retain
    split_ifs
    · exact h.far_covariance (Nat.lt_succ_self k) hc h₂ i j hs
    all_goals simp [connected]; positivity

theorem retained_means (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f)
    (hq : ∀ k, Preserves (respR H e f k)) (hc : 1 ≤ C) (hg : 0 < γ)
    (hu : bulkBounds (freeExponent b w Δ) C γ) (hL : 2 ≤ L)
    (n : ℕ) (i : Fin (n-width δ L))
    (hi : radius C γ δ L ≤ i.val) (hj : i.val + radius C γ δ L < n-width δ L) :
    (L:ℝ) * ‖mean (freeExponent b w Δ n) (translates false (respR H e f) n (width δ L) i)
        - centreR H e f b w Δ‖ ≤ boundO ι B + bulkCost ι B K δ := by
  have hd := h.dg
  have hb := h.pos
  have hi' := AxPass.card_pos (ι:=ι)
  have ha : 0 ≤ boundO ι B := by unfold boundO; positivity
  have hD := bulkCost_nonneg ι hb hd h.kg
  obtain ⟨hloc,herr,_⟩ := window_data h hl hq hc hg hu
  have he := (windows hL hc hg hd).2.2
  have hx := (hloc n (width δ L)).far_mean (Nat.lt_succ_self _) hc i hi hj
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hx (herr (width δ L)))) (Nat.cast_nonneg L)).trans ?_
  rw [mul_add,← mul_assoc,mul_left_comm (L:ℝ) (bulkCost _ _ _ _)]
  exact add_le_add (mul_le_of_le_one_left ha he)
    (mul_le_of_le_one_right hD (width_scaled hL le_rfl hd))

#print axioms omit_derivative
#print axioms first_projection
#print axioms radius_multiple
#print axioms retained_variance
#print axioms retained_means
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

