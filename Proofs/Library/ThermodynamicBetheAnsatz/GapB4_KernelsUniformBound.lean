import AnnalsGibbs.ClaudeTBAGapB3
import AnnalsGibbs.ClaudeTBAGap
import AnnalsGibbs.ClaudeTBAResp

/-!
The inverse of I - 𝒦q on a finite table in every L^p (08_easyplane.tex:122-128, 151-153, 312-318).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {J : ℕ}

/-- The multipliers 0 ≤ q_j ≤ m_j with m_j = 1 in ordinary rows and m_j = 2 in the terminal row. -/
def Filling (α : ℝ) (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) : Prop := ∀ j, 1 ≤ j → j ≤ J → ∀ x, 0 ≤ q j x ∧ q j x ≤ mr α j

/-- u = f + 𝒦(q u) at every point, in L¹ + L^∞. -/
def Solves (α : ℝ) (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) (f u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J → LL (u j) ∧ ∀ x, u j x = f j x + KP α J (fun i y => q i y * u i y) j x

/-- u = f + 𝒦(q u) almost everywhere, in L¹ + L^∞. -/
def SolvesAE (α : ℝ) (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) (f u : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J → LL (u j) ∧ ∀ᵐ x, u j x = f j x + KP α J (fun i y => q i y * u i y) j x

/-- The multiplier extended by zero. -/
def cut (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) (j : ℕ) : ℝ →ᵇ ℝ := if 1 ≤ j ∧ j ≤ J then q j else 0

theorem cut_eq {q : ℕ → ℝ →ᵇ ℝ} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) : cut J q j = q j := ite_eq_left ⟨h1, h2⟩

theorem cut_fill (h : Complete α J) {q : ℕ → ℝ →ᵇ ℝ} (hq : Filling α J q) : (tableSys h.toAdm).Fill (cut J q) := by
  have hm : ∀ j, mr α j ≤ 2 := fun j => by unfold mr; split_ifs <;> norm_num
  refine ⟨fun j x => ?_, fun j hj x => ?_, fun j x => ?_⟩
  · unfold cut
    split_ifs with h1
    · exact (hq j h1.1 h1.2 x).1
    · exact le_rfl
  · unfold cut
    split_ifs with h1
    · have h2 : j < J := by
        rcases hj with h2 | h2
        · exact h2
        · exact absurd h.d_last h2
      have h3 : mr α j = 1 := ite_eq_right (h.d_pos j h1.1 h2).ne'
      rw [← h3]
      exact (hq j h1.1 h1.2 x).2
    · exact zero_le_one
  · unfold cut
    split_ifs with h1
    · exact (hq j h1.1 h1.2 x).2.trans (hm j)
    · exact zero_le_two

theorem KP_cut (q : ℕ → ℝ →ᵇ ℝ) (u : ℕ → ℝ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) (x : ℝ) :
    KP α J (fun i y => cut J q i y * u i y) j x = KP α J (fun i y => q i y * u i y) j x :=
  KP_congr (fun i h3 h4 y => by rw [cut_eq h3 (by exact_mod_cast h4)]) h1 (by exact_mod_cast h2) x

/-- A common bound for the kernels of a table. -/
theorem kernels_uniform_bound (h : Complete α J) : ∃ A : ℝ, 1 ≤ A ∧ ∀ j, 1 ≤ j → j ≤ J → (∀ x, sP (row α j).c x ≤ A) ∧
    ((row α j).sw → ∀ x, dP (row α j).c (row α j).d x ≤ A) := by
  have h1 : ∀ j, ∃ a : ℝ, 1 ≤ j → j ≤ J → (∀ x, sP (row α j).c x ≤ a) ∧
      ((row α j).sw → ∀ x, dP (row α j).c (row α j).d x ≤ a) := fun j => by
    by_cases hj : 1 ≤ j ∧ j ≤ J
    · have hc := (h.toAdm.inv j hj.2).c_pos
      obtain ⟨a, ha⟩ := (den_sP hc).bdd
      by_cases hs : (row α j).sw
      · obtain ⟨a', ha'⟩ := (den_dP hc hs.1).bdd
        exact ⟨max a a', fun _ _ => ⟨fun x => (ha x).trans (le_max_left _ _), fun _ x => (ha' x).trans (le_max_right _ _)⟩⟩
      · exact ⟨a, fun _ _ => ⟨ha, fun h3 => absurd h3 hs⟩⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ hj⟩
  choose a ha using h1
  have h2 : ∀ j, 1 ≤ j → j ≤ J → a j ≤ 1 + ∑ i ∈ Finset.range (J+1), |a i| := fun j _ h3 => by
    have := Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le h3))
    linarith [le_abs_self (a j)]
  refine ⟨1 + ∑ i ∈ Finset.range (J+1), |a i|, ?_, fun j h3 h4 => ⟨fun x => ((ha j h3 h4).1 x).trans (h2 j h3 h4),
    fun hs x => ((ha j h3 h4).2 hs x).trans (h2 j h3 h4)⟩⟩
  have := Finset.sum_nonneg (s := Finset.range (J+1)) (f := fun i => |a i|) fun i _ => abs_nonneg _
  linarith

section Lift
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [NormedSpace ℝ E]
  [CompleteSpace E] {ρ : Rep E} {p : ℝ≥0∞}

/-- 𝒦 maps L^p to E. -/
theorem KP_lift (hρ : LpRep p ρ) (h : Complete α J) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ j, 1 ≤ j → j ≤ J → (∀ x, sP (row α j).c x ≤ A) ∧ ((row α j).sw → ∀ x, dP (row α j).c (row α j).d x ≤ A))
    {F : ℕ → ℝ → ℝ} {M : ℝ≥0∞} (hM : M ≠ ∞) (hF : ∀ j, 1 ≤ j → j ≤ J → eLpNorm (F j) p volume ≤ M) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ J) : ∃ w : E, (∀ x, ρ.fn w x = KP α J F j x) ∧ ‖w‖ ≤ 3 * (A * M.toReal) := by
  have h2' : (j:ℕ∞) ≤ (J:ℕ∞) := by exact_mod_cast h2
  have hAM : 0 ≤ A * M.toReal := mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hs : ∀ i, 1 ≤ i → i ≤ J → ∀ f, eLpNorm f p volume ≤ M →
      ∃ w : E, (∀ x, ρ.fn w x = conv (sP (row α i).c) f x) ∧ ‖w‖ ≤ A * M.toReal := fun i h3 h4 f hf => by
    have hc := (h.toAdm.inv i h4).c_pos
    exact hρ.lift (den_sP hc) (dom_sP hc) (by rw [integral_sP hc]; norm_num) hA1 (hA i h3 h4).1 hM hf
  have e1 : ∃ w : E, (∀ x, ρ.fn w x = if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (F (j-1)) x else 0) ∧ ‖w‖ ≤ A * M.toReal := by
    by_cases h3 : 2 ≤ j
    · obtain ⟨w, hw, hn⟩ := hs j h1 h2 _ (hF (j-1) (by omega) (by omega))
      refine ⟨((row α j).σ * (row α (j-1)).σ) • w, fun x => ?_, ?_⟩
      · rw [ite_eq_left h3, map_smul, ← hw]; rfl
      · have h4 := (tableSys h.toAdm).sg_abs j
        have h5 := (tableSys h.toAdm).sg_abs (j-1)
        change |(row α j).σ| = 1 at h4
        change |(row α (j-1)).σ| = 1 at h5
        rw [norm_smul, Real.norm_eq_abs, abs_mul, h4, h5, one_mul, one_mul]
        exact hn
    · exact ⟨0, fun x => by rw [ite_eq_right h3, map_zero]; rfl, by rw [norm_zero]; exact hAM⟩
  have e2 : ∃ w : E, (∀ x, ρ.fn w x = if (j:ℕ∞) < (J:ℕ∞) then conv (sP (row α (j+1)).c) (F (j+1)) x else 0) ∧
      ‖w‖ ≤ A * M.toReal := by
    by_cases h3 : (j:ℕ∞) < (J:ℕ∞)
    · have h4 : j < J := by exact_mod_cast h3
      obtain ⟨w, hw, hn⟩ := hs (j+1) (by omega) h4 _ (hF (j+1) (by omega) h4)
      exact ⟨w, fun x => by rw [ite_eq_left h3, hw], hn⟩
    · exact ⟨0, fun x => by rw [ite_eq_right h3, map_zero]; rfl, by rw [norm_zero]; exact hAM⟩
  have e3 : ∃ w : E, (∀ x, ρ.fn w x = if (row α j).sw then conv (dP (row α j).c (row α j).d) (F j) x else 0) ∧
      ‖w‖ ≤ A * M.toReal := by
    by_cases h3 : (row α j).sw
    · have hc := (h.toAdm.inv j h2).c_pos
      obtain ⟨w, hw, hn⟩ := hρ.lift (den_dP hc h3.1) (dom_dP hc h3.1) (by rw [integral_dP hc h3.1]; norm_num) hA1
        ((hA j h1 h2).2 h3) hM (hF j h1 h2)
      exact ⟨w, fun x => by rw [ite_eq_left h3, hw], hn⟩
    · exact ⟨0, fun x => by rw [ite_eq_right h3, map_zero]; rfl, by rw [norm_zero]; exact hAM⟩
  obtain ⟨w₁, a1, b1⟩ := e1
  obtain ⟨w₂, a2, b2⟩ := e2
  obtain ⟨w₃, a3, b3⟩ := e3
  refine ⟨w₁ + w₂ + w₃, fun x => ?_, by
    have h5 := norm_add_le (w₁ + w₂) w₃
    have h6 := norm_add_le w₁ w₂
    linarith⟩
  rw [map_add, map_add, add_apply, add_apply, a1, a2, a3]
  rfl

end Lift

/-- The bound in L^p for one space E. -/
theorem solve_bound {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [NormedSpace ℝ E]
    [CompleteSpace E] {ρ : Rep E} {p : ℝ≥0∞} (hρ : LpRep p ρ) (h : Complete α J) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ j, 1 ≤ j → j ≤ J → (∀ x, sP (row α j).c x ≤ A) ∧ ((row α j).sw → ∀ x, dP (row α j).c (row α j).d x ≤ A))
    {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys h.toAdm).Fill q) {f : ℕ → ℝ → ℝ} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hf : ∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p volume ≤ B) {g v : ℕ → ℝ →ᵇ ℝ}
    (hg : ∀ j, 1 ≤ j → j ≤ J → ∀ x, g j x = KP α J (fun i y => q i y * f i y) j x)
    (hv : ∀ j, 1 ≤ j → j ≤ J → ∀ x, v j x = g j x + KP α J (fun i y => q i y * v i y) j x) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) :
    eLpNorm (v j) p volume ≤ ENNReal.ofReal ((1 + 6 * J ^ 2) * (6 * A)) * B := by
  have hF : ∀ i, 1 ≤ i → i ≤ J → eLpNorm (fun y => q i y * f i y) p volume ≤ 2 * B := fun i h3 h4 => by
    have hm : MemLp (f i) p volume := (hf i h3 h4).trans_lt (lt_top_iff_ne_top.2 hB)
    have h5 : ∀ᵐ x, ‖q i x * f i x‖ ≤ 2 * ‖f i x‖ := Eventually.of_forall fun x => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (hq.nonneg i x)]
      exact hq.le_two i x
    have h6 : AEStronglyMeasurable (fun x => q i x * f i x) volume :=
      (map_continuous (q i)).aestronglyMeasurable.mul hm.aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h6 h5 p).trans ?_
    rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (hf i h3 h4) _
  have h2B : 2 * B ≠ ∞ := ENNReal.mul_ne_top (by simp) hB
  have hex : ∀ i, ∃ w : E, 1 ≤ i → i ≤ J → (∀ x, ρ.fn w x = g i x) ∧ ‖w‖ ≤ 3 * (A * (2 * B).toReal) := fun i => by
    by_cases hi : 1 ≤ i ∧ i ≤ J
    · obtain ⟨w, hw, hn⟩ := KP_lift hρ h hA1 hA h2B hF hi.1 hi.2
      exact ⟨w, fun _ _ => ⟨fun x => by rw [hw, hg i hi.1 hi.2], hn⟩⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ hi⟩
  choose w hw using hex
  have h0 : 0 ≤ 3 * (A * (2 * B).toReal) := by have := ENNReal.toReal_nonneg (a := 2 * B); positivity
  obtain ⟨V, hV⟩ := solve_exists ρ h hq w h0 fun i h3 h4 => (hw i h3 h4).2
  have e : v j = ρ.fn (V j) := solve_unique h hq (g := fun i x => g i x) (v := v) (v' := fun i => ρ.fn (V i)) hv
    (fun i h3 h4 x => by rw [(hV i h3 h4).1 x, (hw i h3 h4).1 x]) h1 h2
  rw [e]
  refine (hρ.norm (V j)).trans ((ENNReal.ofReal_le_ofReal (hV j h1 h2).2).trans (le_of_eq ?_))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have e2 : (1 + 6 * (J:ℝ) ^ 2) * (3 * (A * (2 * B.toReal))) = (1 + 6 * J ^ 2) * (6 * A) * B.toReal := by ring
  rw [e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]

/-- **Inverse of I - 𝒦q** (08_easyplane.tex:122-125, 151-152): on a finite table there is one constant C such that for every
multiplier 0 ≤ q_j ≤ m_j and every f in L¹ + L^∞ the equation u = f + 𝒦(q u) has exactly one solution in L¹ + L^∞, up to null
sets, and ‖u_j‖_p ≤ C sup_i ‖f_i‖_p for every 1 ≤ p ≤ ∞. -/
theorem resolvent (h : Complete α J) : ∃ C : ℝ≥0, ∀ q : ℕ → ℝ →ᵇ ℝ, Filling α J q → ∀ f : ℕ → ℝ → ℝ,
    (∀ j, 1 ≤ j → j ≤ J → LL (f j)) → ∃ u : ℕ → ℝ → ℝ, Solves α J q f u ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → ∀ B : ℝ≥0∞, (∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p volume ≤ B) →
        ∀ j, 1 ≤ j → j ≤ J → eLpNorm (u j) p volume ≤ C * B) ∧
      ∀ u' : ℕ → ℝ → ℝ, SolvesAE α J q f u' → ∀ j, 1 ≤ j → j ≤ J → u' j =ᵐ[volume] u j := by
  obtain ⟨A, hA1, hA⟩ := kernels_uniform_bound h
  have hc0 : 0 ≤ (1 + 6 * (J:ℝ) ^ 2) * (6 * A) := by positivity
  refine ⟨1 + Real.toNNReal ((1 + 6 * J ^ 2) * (6 * A)), fun q hq f hf => ?_⟩
  have hF := cut_fill h hq
  have cast : ∀ {i : ℕ}, i ≤ J → (i:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  -- the source g = 𝒦(q f)
  have hgex : ∀ j, ∃ g : ℝ →ᵇ ℝ, 1 ≤ j → j ≤ J → ∀ x, g x = KP α J (fun i y => cut J q i y * f i y) j x := fun j => by
    by_cases hj : 1 ≤ j ∧ j ≤ J
    · obtain ⟨g, hg⟩ := KP_bdd h.isLen (f := fun i y => cut J q i y * f i y)
        (fun i h1 h2 => (hf i h1 (by exact_mod_cast h2)).bmul _) hj.1 (cast hj.2)
      exact ⟨g, fun _ _ x => (hg x).symm⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose g hg using hgex
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ j, 1 ≤ j → j ≤ J → ‖g j‖ ≤ G := by
    refine ⟨∑ i ∈ Finset.range (J+1), ‖g i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun j _ h2 => ?_⟩
    exact Finset.single_le_sum (f := fun i => ‖g i‖) (fun i _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
  obtain ⟨v, hv⟩ := solve_exists repB h hF g hG0 hG
  have hv1 : ∀ j, 1 ≤ j → j ≤ J → ∀ x, v j x = g j x + KP α J (fun i y => cut J q i y * v i y) j x := fun j h1 h2 =>
    (hv j h1 h2).1
  -- splitting of 𝒦(q (f + w))
  have hsplit : ∀ w : ℕ → ℝ →ᵇ ℝ, ∀ j, 1 ≤ j → j ≤ J → ∀ x, KP α J (fun i y => cut J q i y * (f i y + w i y)) j x =
      g j x + KP α J (fun i y => cut J q i y * w i y) j x := fun w j h1 h2 x => by
    rw [hg j h1 h2 x, ← KP_add h.isLen (f := fun i y => cut J q i y * f i y) (g := fun i y => cut J q i y * w i y)
      (fun i h3 h4 => (hf i h3 (by exact_mod_cast h4)).bmul _) (fun i _ _ => (LL.of_bdd (w i)).bmul _) h1 (cast h2) x]
    exact KP_congr (fun i _ _ y => mul_add _ _ _) h1 (cast h2) x
  have hLL : ∀ j, 1 ≤ j → j ≤ J → LL fun x => f j x + v j x := fun j h1 h2 => (hf j h1 h2).add (LL.of_bdd (v j))
  refine ⟨fun j x => f j x + v j x, fun j h1 h2 => ⟨hLL j h1 h2, fun x => ?_⟩, fun p hp B hB j h1 h2 => ?_,
    fun u' hu' j h1 h2 => ?_⟩
  · change f j x + v j x = f j x + KP α J (fun i y => q i y * (f i y + v i y)) j x
    rw [← KP_cut q _ h1 h2, hsplit v j h1 h2 x, ← hv1 j h1 h2 x]
  · by_cases hBt : B = ∞
    · subst hBt
      have hC : ((1 + Real.toNNReal ((1 + 6 * J ^ 2) * (6 * A)) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        rw [ENNReal.coe_ne_zero]; positivity
      rw [ENNReal.mul_top hC]
      exact le_top
    · have key : eLpNorm (v j) p volume ≤ ENNReal.ofReal ((1 + 6 * J ^ 2) * (6 * A)) * B := by
        by_cases ht : p = ∞
        · subst ht
          exact solve_bound lpRep_top h hA1 hA hF hBt hB hg hv1 h1 h2
        · have : Fact (1 ≤ p) := ⟨hp⟩
          exact solve_bound (lpRep_lt ht) h hA1 hA hF hBt hB hg hv1 h1 h2
      refine (eLpNorm_add_le (f := f j) (g := v j) hp).trans ?_
      refine (add_le_add (hB j h1 h2) key).trans (le_of_eq ?_)
      have e3 : ((1 + Real.toNNReal ((1 + 6 * J ^ 2) * (6 * A)) : ℝ≥0) : ℝ≥0∞) =
          1 + ENNReal.ofReal ((1 + 6 * J ^ 2) * (6 * A)) := by rw [ENNReal.coe_add, ENNReal.coe_one]; rfl
      rw [e3]
      exact (one_add_mul _ _).symm
  · -- uniqueness
    have hLu : ∀ i, 1 ≤ i → i ≤ J → LL (fun y => cut J q i y * u' i y) := fun i h3 h4 => (hu' i h3 h4).1.bmul _
    have hwex : ∀ j, ∃ w : ℝ →ᵇ ℝ, 1 ≤ j → j ≤ J → ∀ x, w x = KP α J (fun i y => cut J q i y * u' i y) j x := fun j => by
      by_cases hj : 1 ≤ j ∧ j ≤ J
      · obtain ⟨w, hw⟩ := KP_bdd h.isLen (f := fun i y => cut J q i y * u' i y)
          (fun i h3 h4 => hLu i h3 (by exact_mod_cast h4)) hj.1 (cast hj.2)
        exact ⟨w, fun _ _ x => (hw x).symm⟩
      · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ hj⟩
    choose w hw using hwex
    have h3 : ∀ i, 1 ≤ i → i ≤ J → u' i =ᵐ[volume] fun x => f i x + w i x := fun i a b => by
      filter_upwards [(hu' i a b).2] with x hx
      rw [hx, hw i a b x, KP_cut q _ a b]
    have h4 : ∀ i, 1 ≤ i → i ≤ J → ∀ x, w i x = g i x + KP α J (fun k y => cut J q k y * w k y) i x := fun i a b x => by
      rw [hw i a b x, ← hsplit w i a b x]
      refine KP_congr_ae (f := fun i y => cut J q i y * u' i y) (f' := fun i y => cut J q i y * (f i y + w i y))
        (fun k h5 h6 => ?_) a (cast b) x
      filter_upwards [h3 k h5 (by exact_mod_cast h6)] with y hy
      rw [hy]
    have h5 : w j = v j := solve_unique h hF (g := fun i x => g i x) h4 hv1 h1 h2
    filter_upwards [h3 j h1 h2] with x hx
    rw [hx, h5]

/-! ### The equation of the densities -/

/-- T = f + 𝒦ᵀ(q T) at every point, in L¹ + L^∞. -/
def SolvesT (α : ℝ) (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) (f T : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J → LL (T j) ∧ ∀ x, T j x = f j x + KPt α J (fun i y => q i y * T i y) j x

/-- T = f + 𝒦ᵀ(q T) almost everywhere, in L¹ + L^∞. -/
def SolvesTAE (α : ℝ) (J : ℕ) (q : ℕ → ℝ →ᵇ ℝ) (f T : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J → LL (T j) ∧ ∀ᵐ x, T j x = f j x + KPt α J (fun i y => q i y * T i y) j x

theorem sgsg (α : ℝ) (j : ℕ) (a : ℝ) : (row α j).σ * ((row α j).σ * a) = a := by
  rw [← mul_assoc, sg_sq, one_mul]

theorem KP_sg (q : ℕ → ℝ →ᵇ ℝ) (T : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :
    KP α J (fun i y => q i y * ((row α i).σ * T i y)) j x = (row α j).σ * KPt α J (fun i y => q i y * T i y) j x := by
  unfold KPt
  rw [sgsg]
  congr 1
  funext i y
  ring

theorem eLpNorm_sg (α : ℝ) (j : ℕ) (f : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (row α j).σ * f x) p volume = eLpNorm f p volume := by
  have h1 : (row α j).σ = 1 ∨ (row α j).σ = -1 := mul_self_eq_one_iff.1 (sg_sq α j)
  rcases h1 with h1 | h1
  · simp only [h1, one_mul]
  · simp only [h1, neg_one_mul]
    exact eLpNorm_neg f p volume

/-- **Inverse of I - 𝒦ᵀq** (08_easyplane.tex:123, 151-152): the statement of `resolvent` for the equation T = f + 𝒦ᵀ(q T) of the
densities, with the same constant.  For p = 1 this is the bounded inverse on L¹ and for p = 2 the invertibility in L². -/
theorem resolvent_both (h : Complete α J) : ∃ C : ℝ≥0, ∀ q : ℕ → ℝ →ᵇ ℝ, Filling α J q → ∀ f : ℕ → ℝ → ℝ,
    (∀ j, 1 ≤ j → j ≤ J → LL (f j)) →
    (∃ u : ℕ → ℝ → ℝ, Solves α J q f u ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → ∀ B : ℝ≥0∞, (∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p volume ≤ B) →
        ∀ j, 1 ≤ j → j ≤ J → eLpNorm (u j) p volume ≤ C * B) ∧
      ∀ u' : ℕ → ℝ → ℝ, SolvesAE α J q f u' → ∀ j, 1 ≤ j → j ≤ J → u' j =ᵐ[volume] u j) ∧
    ∃ T : ℕ → ℝ → ℝ, SolvesT α J q f T ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → ∀ B : ℝ≥0∞, (∀ j, 1 ≤ j → j ≤ J → eLpNorm (f j) p volume ≤ B) →
        ∀ j, 1 ≤ j → j ≤ J → eLpNorm (T j) p volume ≤ C * B) ∧
      ∀ T' : ℕ → ℝ → ℝ, SolvesTAE α J q f T' → ∀ j, 1 ≤ j → j ≤ J → T' j =ᵐ[volume] T j := by
  obtain ⟨C, hC⟩ := resolvent h
  refine ⟨C, fun q hq f hf => ⟨hC q hq f hf, ?_⟩⟩
  obtain ⟨u, hu, hb, hun⟩ := hC q hq (fun j x => (row α j).σ * f j x) fun j h1 h2 => (hf j h1 h2).sg α j
  refine ⟨fun j x => (row α j).σ * u j x, fun j h1 h2 => ⟨(hu j h1 h2).1.sg α j, fun x => ?_⟩, fun p hp B hB j h1 h2 => ?_,
    fun T' hT j h1 h2 => ?_⟩
  · have e := KP_sg (α := α) (J := J) q (fun i y => (row α i).σ * u i y) j x
    simp only [sgsg] at e
    change (row α j).σ * u j x = f j x + KPt α J (fun i y => q i y * ((row α i).σ * u i y)) j x
    rw [(hu j h1 h2).2 x, mul_add, sgsg, e, sgsg]
  · rw [eLpNorm_sg]
    exact hb p hp B (fun i a b => by rw [eLpNorm_sg]; exact hB i a b) j h1 h2
  · have h3 := hun (fun j x => (row α j).σ * T' j x) (fun i a b => ⟨(hT i a b).1.sg α i, by
      filter_upwards [(hT i a b).2] with x hx
      rw [KP_sg, hx, mul_add]⟩) j h1 h2
    filter_upwards [h3] with x hx
    rw [← hx, sgsg]

/-- The equilibrium fillings are admissible. -/
theorem equilibrium_filling (α b z : ℝ) (J : ℕ) : Filling α J (qE α b z) := fun j h1 _ x => by
  rw [qE_apply α b z h1]
  exact ⟨(qP_mem α z j _).1.le, (qP_mem α z j _).2.le⟩

#print axioms resolvent
#print axioms resolvent_both
end XXZ.AnnalsGibbs.TBA.Plane
end
