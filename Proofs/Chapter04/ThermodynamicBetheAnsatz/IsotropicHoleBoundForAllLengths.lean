import AnnalsGibbs.ClaudeTBALemma42

/-!
Lemma 4.2 (06_hyperbolic.tex:68-89) without the choice of m, and for every row.

The text first takes m with l_{m+1} ≥ log 3.  This is not needed.  Row m + 1 ≥ 2 has no source and h_m ≥ 0, so
log 3 - l_{m+1} = s*(log 9 - h_m - h_{m+2}) ≤ s*(log 8 - l_{m+2})₊.  The walk inequality therefore holds in row k = 1 as well, and
l_{m+k} ≥ log(k(k+2)), q_{m+k} ≥ 1 - (k+1)^{-2} and H_{m+k} ≥ B_k * H_m hold for all m, k ≥ 1 and all real b, z.
The bounds of the lemma hold for every j ≥ 1, since H_1 is continuous and positive.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

/-- l_{m+k} ≥ log(k(k+2)) for all m, k ≥ 1 and all real b, z. -/
theorem l_lower_all (z b : ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) (x : X) : lref 0 k ≤ M.l z b (m+k) x := by
  obtain ⟨N, hN⟩ := M.a_bdd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlow : ∀ n x, lref 0 (n+1) - M.l z b (p+1+(n+1)) x ≤ 4 * π * |b| * M.g * N := by
    intro n x
    have h := M.abs_l_sub_le z b (p+1+n) x
    have h2 : 4 * π * |b| * M.g * M.a (p+1+n+1) x ≤ 4 * π * |b| * M.g * N := by
      have := M.g_pos
      exact mul_le_mul_of_nonneg_left (hN _ x) (by positivity)
    have h4 := lref_le z (i := n+1) (j := p+1+n+1) (by omega) (by omega)
    have h5 := (abs_le.1 (h.trans h2)).1
    rw [show p+1+(n+1) = p+1+n+1 by ring]
    linarith
  have key : ∀ i j : ℕ, ∀ x, soft (lref 0 i) / 2 - M.S.cv (M.h z b j) x ≤
      M.S.cv (fun y => max (lref 0 i - M.l z b j y) 0) x := by
    intro i j x
    have i1 := M.S.cv_mono ((BM.const (soft (lref 0 i))).sub (M.h_bm z b j))
      (((BM.const (lref 0 i)).sub (M.l_bm z b j)).max_zero) (fun y => soft_sub_le_max _ _) x
    rwa [M.S.cv_sub (BM.const _) (M.h_bm z b _), M.S.cv_const] at i1
  refine sub_nonpos.1 (M.compare (v := fun k y => lref 0 k - M.l z b (p+1+k) y)
    (fun n => measurable_const.sub (M.l_bm z b _).meas) hlow (fun x => ?_) (fun n x => ?_) n x)
  · have h0 : 0 ≤ M.S.cv (M.h z b (p+1)) x := M.S.cv_nonneg (fun y => (soft_pos _).le) x
    have h2 := key 2 (p+1+2) x
    have e : M.l z b (p+1+1) x = _ := M.l_step z b p x
    simp only [e, lref_one]
    rw [show p + 3 = p+1+2 by ring]
    linarith
  · have e := M.l_step z b (p+1+n) x
    have k1 := key (n+1) (p+1+(n+1)) x
    have k3 := key (n+3) (p+1+(n+3)) x
    rw [show p+1+(n+2) = p+1+n+2 by ring, e, lref_succ]
    rw [show p+1+(n+1) = p+1+n+1 by ring] at *
    rw [show p+1+(n+3) = p+1+n+3 by ring] at *
    linarith

/-- q_{m+k} ≥ 1 - (k+1)^{-2} for all m, k ≥ 1. -/
theorem q_lower_all (z b : ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) (x : X) :
    1 - (((k:ℝ)+1) ^ 2)⁻¹ ≤ M.q z b (m+k) x := by
  rw [← fill_ref k hk]
  exact fill_mono.monotone (M.l_lower_all z b hm k hk x)

/-- H_{m+k} ≥ B_k * H_m for all m, k ≥ 1. -/
theorem H_lower_all (z b : ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) (x : X) :
    cnv μ (M.B k) (M.H z b m) x ≤ M.H z b (m+k) x :=
  M.H_lower hm (fun x => lref_field_zero_one ▸ M.l_lower_all z b hm 1 le_rfl x) k hk x

/-- Every later row is bounded below by the first one: H_{k+1} ≥ B_k * H_1. -/
theorem H_lower_first (z b : ℝ) (k : ℕ) (hk : 1 ≤ k) (x : X) : cnv μ (M.B k) (M.H z b 1) x ≤ M.H z b (k+1) x := by
  rw [add_comm]; exact M.H_lower_all z b le_rfl k hk x

/-- A bound for all large rows, with a weight at most one, extends to all rows. -/
theorem all_rows (z b : ℝ) {K : Set X} (hK : IsCompact K) {w : ℕ → ℝ} (hw : ∀ j, 1 ≤ j → 0 < w j)
    (h : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c * w j ≤ M.H z b j x) :
    ∃ c > 0, ∀ j, 1 ≤ j → ∀ x ∈ K, c * w j ≤ M.H z b j x := by
  obtain ⟨c, hc, j₀, h⟩ := h
  have fin : ∀ N : ℕ, ∃ c > 0, ∀ j, 1 ≤ j → j ≤ N → ∀ x ∈ K, c * w j ≤ M.H z b j x := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun j h1 h2 => by omega⟩
    | succ N ih =>
      obtain ⟨d, hd, hd2⟩ := ih
      obtain ⟨e, he, he2⟩ : ∃ e > 0, ∀ x ∈ K, e ≤ M.H z b (N+1) x := by
        rcases K.eq_empty_or_nonempty with rfl | hne
        · exact ⟨1, one_pos, fun x hx => hx.elim⟩
        · obtain ⟨y, -, hy⟩ := hK.exists_isMinOn hne (M.H_cont z b (N+1)).continuousOn
          exact ⟨_, M.H_pos z b N y, fun x hx => hy hx⟩
      have hwN := hw (N+1) (by omega)
      refine ⟨min d (e / w (N+1)), lt_min hd (div_pos he hwN), fun j h1 h2 x hx => ?_⟩
      rcases Nat.lt_or_ge N j with h3 | h3
      · obtain rfl : j = N+1 := by omega
        refine le_trans ?_ (he2 x hx)
        calc min d (e / w (N+1)) * w (N+1) ≤ e / w (N+1) * w (N+1) := by gcongr; exact min_le_right _ _
          _ = e := div_mul_cancel₀ _ hwN.ne'
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hw j h1).le).trans (hd2 j h1 h3 x hx)
  obtain ⟨d, hd, hd2⟩ := fin j₀
  refine ⟨min c d, lt_min hc hd, fun j h1 x hx => ?_⟩
  rcases le_total j₀ j with h2 | h2
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hw j h1).le).trans (h j h2 x hx)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hw j h1).le).trans (hd2 j h1 h2 x hx)

end Model

/-- **Lemma 4.2 at Δ = 1 for every row**: for a compact set K of rapidities there is c > 0 with H_j(x) ≥ c/j² for all j ≥ 1 and
x ∈ K. -/
theorem lemma_4_2_isotropic_all {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {K : Set ℝ} (hK : IsCompact K) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ K, c / (j:ℝ) ^ 2 ≤ fill (l j x) * T j x := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  obtain ⟨c, hc, h⟩ := lineModel.all_rows z b hK (w := fun j => ((j:ℝ) ^ 2)⁻¹) (fun j hj => by
    have : (0:ℝ) < j := by exact_mod_cast hj
    positivity) (by simpa only [div_eq_mul_inv] using line_lower z b hK)
  refine ⟨c, hc, fun j hj x hx => ?_⟩
  obtain ⟨e1, e2⟩ := lineModel.solution_eq hl hT hj x
  rw [e1, e2, div_eq_mul_inv]
  exact h j hj x hx

/-- **Lemma 4.2 at Δ > 1 for every row**, with t = arcosh Δ: there is c > 0 with H_j(x) ≥ c/j for all j ≥ 1 and all x on the
circle. -/
theorem lemma_4_2_easyAxis_all {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → ∀ x, c / (j:ℝ) ≤ fill (l j x) * T j x := by
  obtain ⟨c, hc, h⟩ := (circleModel Δ hΔ).all_rows z b isCompact_univ (w := fun j => ((j:ℝ))⁻¹) (fun j hj => by
    have : (0:ℝ) < j := by exact_mod_cast hj
    positivity) (by
      obtain ⟨c, hc, j₀, h⟩ := circle_lower hΔ z b
      exact ⟨c, hc, j₀, fun j hj x _ => by rw [← div_eq_mul_inv]; exact h j hj x⟩)
  refine ⟨c, hc, fun j hj x => ?_⟩
  obtain ⟨e1, e2⟩ := (circleModel Δ hΔ).solution_eq hl hT hj x
  rw [e1, e2, div_eq_mul_inv]
  exact h j hj x (mem_univ x)

end XXZ.AnnalsGibbs.TBA
end

#print axioms XXZ.AnnalsGibbs.TBA.Model.H_lower_all
#print axioms XXZ.AnnalsGibbs.TBA.lemma_4_2_isotropic_all
#print axioms XXZ.AnnalsGibbs.TBA.lemma_4_2_easyAxis_all
