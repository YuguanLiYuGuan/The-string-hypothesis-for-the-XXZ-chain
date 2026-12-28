import XXZ.PhaseFourGAngleRoucheCounts

/-! 117B, Lemma C.1. The compact set can have holes. The two end
edges of the extended arc tie. No analytic extension of the entire
sum, and no injectivity of the height in the interior, are used. -/
noncomputable section
open Set Filter
open scoped Topology
namespace XXZ.Paper117B.LocalCount
open Step70.Angles Step70.Angles.Contour

structure Arcs (H : ℕ → ℝ) (L b e R : ℕ) : Prop where
  whole : Endpoints H L R
  inner : Endpoints H b e
  left : Endpoints H L b
  right : Endpoints H e R
  tie : H L = H R
  higher : H e < H R

structure Data (K : Set ℂ) (L R : ℕ) where
  Q : ℕ → ℂ → ℂ
  h : ℕ → ℂ → ℂ
  T : ℕ → ℕ → ℂ → ℂ
  compact : IsCompact K
  vertex : ∀ i, L ≤ i → i ≤ R+1 → AnalyticOnNhd ℂ (Q i) K
  vertex_ne : ∀ i, L ≤ i → i ≤ R+1 → ∀ z ∈ frontier K, Q i z ≠ 0
  site : ∀ i, L ≤ i → i ≤ R → AnalyticOnNhd ℂ (h i) K
  site_ne : ∀ i, L ≤ i → i ≤ R → ∀ z ∈ K, h i z ≠ 0
  analytic : ∀ b d, L ≤ b → b < d → d ≤ R+1 → (L < b ∨ d < R+1) →
    AnalyticOnNhd ℂ (T b d) K
  formula : ∀ b d, L ≤ b → b < d → d ≤ R+1 → (L < b ∨ d < R+1) →
    ∀ z ∈ frontier K, T b d z =
      Q b z * Q d z * ∑ i ∈ Finset.Ico b d, h i z / (Q i z * Q (i+1) z)

variable {K : Set ℂ} {L R b e : ℕ} {H : ℕ → ℝ} {ε δ : ℝ}
namespace Data
variable (D : Data K L R)

def q (i : ℕ) := (Rouche.count (D.Q i) K).toNat
def Y (i : ℕ) (z : ℂ) := D.h i z / (D.Q i z * D.Q (i+1) z)

def restrict (l r : ℕ) (hl : L ≤ l) (hr : r ≤ R) (hs : L < l ∨ r < R) :
    Contour.Segment K l r where
  Q := D.Q
  h := D.h
  T := D.T
  compact := D.compact
  vertex i h1 h2 := D.vertex i (by omega) (by omega)
  vertex_ne i h1 h2 := D.vertex_ne i (by omega) (by omega)
  site i h1 h2 := D.site i (by omega) (by omega)
  site_ne i h1 h2 := D.site_ne i (by omega) (by omega)
  analytic i j h1 h2 h3 := D.analytic i j (by omega) h2 (by omega) (by omega)
  formula i j h1 h2 h3 := D.formula i j (by omega) h2 (by omega) (by omega)

def Dominates (H : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ l r (hl : L ≤ l) (hr : r ≤ R) (hs : L < l ∨ r < R),
    (D.restrict l r hl hr hs).Dominates H ε

theorem inequality (g : Arcs H L b e R) (hu : D.Dominates H ε)
    (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1) : CountInequality D.q H L (R+1) := by
  intro i k j hi hk hj hj' hmax
  have hp : L < i ∨ k-1 < R := by
    by_contra hn
    have hlo := g.whole.ordered
    by_cases hjL : j = L
    · exact (ne_of_lt (hmax R (by omega) (by omega) (by omega))) (hjL ▸ g.tie.symm)
    have hlt : H j < H L := by
      by_cases hjR : j = R
      · have h := hmax L (by omega) (by omega) (by omega)
        rw [hjR, g.tie] at h
        exact (lt_irrefl _ h).elim
      exact (g.whole.dominates j (by omega) (by omega)).1
    exact (not_lt_of_ge hlt.le) (hmax L (by omega) (by omega) (by omega))
  have hr : k-1 ≤ R := by omega
  have hc : (((k-1 : ℕ):ℝ)+1)*ε < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hr 1) he) hs
  exact (D.restrict i (k-1) hi hr hp).countInequality
    (hu _ _ hi hr hp) he hc i k j le_rfl (by omega) hj hj' hmax

theorem counts (g : Arcs H L b e R) (hu : D.Dominates H ε)
    (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1) :
    D.q b = D.q (e+1) ∧ D.q (b+1) = D.q e ∧ D.q (e+1) ≤ D.q e ∧
    ∀ i, b < i → i ≤ e → D.q e ≤ D.q i := by
  have hq := D.inequality g hu he hs
  have h1 := g.left.ordered
  have h2 := g.inner.ordered
  have h3 := g.right.ordered
  have hz := g.whole.neighbors hq le_rfl (Nat.lt_succ_self _)
  have hl := g.left.neighbors hq le_rfl (by omega)
  have hr := g.right.neighbors hq (by omega) (by omega)
  have hd := g.right.larger_right hq (by omega) (by omega) g.higher
  exact ⟨hl.symm.trans (hz.trans hr.symm), g.inner.neighbors hq (by omega) (by omega),
    hr.trans_le hd, fun _ hi hi' => (g.inner.lower hq (by omega) (by omega) hi hi').2⟩

theorem zeros (g : Arcs H L b e R) (hu : D.Dominates H ε)
    (he : 0 ≤ ε) (hs : ((R:ℝ)+1)*ε < 1) (hd : δ ≤ 1/2)
    {P : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P K)
    (hp : ∀ z ∈ frontier K, ‖P z - D.Y b z/D.Y e z‖ ≤ δ * ‖D.Y b z/D.Y e z‖)
    (hb : ∀ z ∈ frontier K, (((R:ℝ)+1)*ε + 2*δ)*max 1 ‖P z‖ < ‖1+P z‖) :
    let m := D.q e - D.q (e+1)
    Rouche.count (D.T b (e+1)) K + (m : ℤ) = Rouche.count (fun z => 1+P z) K ∧
      (m : ℤ) ≤ Rouche.count (fun z => 1+P z) K := by
  have h1 := g.left.ordered
  have h2 := g.inner.ordered
  have h3 := g.right.ordered
  obtain ⟨h0,_,hle,_⟩ := D.counts g hu he hs
  let S := D.restrict b e h1.le h3.le (.inl h1)
  have ha : AnalyticOnNhd ℂ (fun z => 1+P z) K := fun z hz => analyticAt_const.add (hP z hz)
  have hc := S.count_formula le_rfl le_rfl h2.le (Nat.lt_succ_self e) ha (fun z hz => by
    have hn : ‖S.ratio b (e+1) e z - 1 - D.Y b z/D.Y e z‖ ≤ ((R:ℝ)+1)*ε :=
      (S.double_bound (hu _ _ _ _ _) he le_rfl le_rfl g.inner hz).trans
        (mul_le_mul_of_nonneg_right (by gcongr) he)
    let A := D.Y b z/D.Y e z
    have err : ‖A - P z‖ ≤ δ * ‖A‖ := by rw [norm_sub_rev]; exact hp z hz
    have hbound : ‖A‖ ≤ 2*max 1 ‖P z‖ := by
      linarith [norm_sub_norm_le A (P z), mul_le_mul_of_nonneg_right hd (norm_nonneg A),
        le_max_right (1:ℝ) ‖P z‖]
    have e2 : ‖A - P z‖ ≤ 2*δ * max 1 ‖P z‖ := by
      by_cases hδ : 0 ≤ δ
      · linarith [mul_le_mul_of_nonneg_left hbound hδ]
      have hz0 : A ≠ 0 := div_ne_zero (S.Y_ne le_rfl h2.le hz) (S.Y_ne h2.le le_rfl hz)
      exact ((mul_neg_of_neg_of_pos (lt_of_not_ge hδ) (norm_pos_iff.mpr hz0)).not_ge
        ((norm_nonneg _).trans err)).elim
    have et := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖P z‖)
      (show 0 ≤ ((R:ℝ)+1)*ε by positivity)
    rw [show S.ratio b (e+1) e z - (1+P z) =
        (S.ratio b (e+1) e z - 1 - A) + (A-P z) by ring]
    apply lt_of_le_of_lt (norm_add_le _ _)
    apply lt_of_le_of_lt _ (hb z hz)
    rw [add_mul]
    exact add_le_add (hn.trans (by simpa using et)) e2)
  change Rouche.count (D.T b (e+1)) K + (D.q e:ℤ) + D.q (e+1) =
      (D.q b:ℤ) + D.q (e+1) + Rouche.count (fun z => 1+P z) K at hc
  have hnon := Rouche.count_nonneg (D.analytic b (e+1) h1.le (by omega) (by omega) (.inl h1))
  dsimp only
  omega

end Data
end XXZ.Paper117B.LocalCount
