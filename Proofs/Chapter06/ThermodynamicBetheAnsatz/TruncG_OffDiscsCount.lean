import AnnalsGibbs.ClaudeTBATrunc9

/-!
The function Ψ_U and the sum with two leading terms on the common contours (13b_precision.tex:28-43, 268-286 and 345-347;
appendices/fus_roots.tex:36-42 and 66-71).

On the contours both end edges of the arcs of a row dominate the edges between them.  The leading terms of the four sums in
Ψ_U = L_U L_Z W₊/(h_u h_{u+v} W₋) cancel up to the quotient Y_0/Y_u, and for the terminal pair Ψ_U = ω_* L_U/L_V has the same
leading term.  Hence F_{0,u+1} = Q_0 Q_{u+1} Y_u (1 + Ψ_U + O(ε) max(1,|Ψ_U|)) with ε = e^{-cL}.  Since e^{-cL} = o(δ_L), the
lower bound (6.2) of |1 + Ψ_U| at the distance δ_L from its zeros makes the error small in comparison with |1 + Ψ_U|.
Together with the comparisons of the edges these are the premises of Lemma B.1 on the boundary, `LocalO` for an ordinary
row and `LocalT` for a type of the terminal pair.  The bound (6.2) is a hypothesis; the zeros are not counted here.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim
open Har (PsiO PsiT EdgeReg c₀_good)

/-! ### Relative errors -/

theorem exists_fac {a b : ℂ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ‖a - b‖ ≤ κ * ‖b‖) : ∃ x : ℂ, ‖x‖ ≤ κ ∧ a = b * (1 + x) := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, by simpa using hκ, by simpa using h⟩
  · refine ⟨(a - b) / b, ?_, by field_simp; ring⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hb)]
    exact h

theorem quot_fac {x₁ x₂ x₃ x₄ : ℂ} {κ : ℝ} (h1 : κ ≤ 1/8) (a1 : ‖x₁‖ ≤ κ) (a2 : ‖x₂‖ ≤ κ) (a3 : ‖x₃‖ ≤ κ) (a4 : ‖x₄‖ ≤ κ) :
    1 + x₄ ≠ 0 ∧ ‖(1 + x₁) * (1 + x₂) * (1 + x₃) / (1 + x₄) - 1‖ ≤ 8 * κ := by
  have h0 : 0 ≤ κ := (norm_nonneg _).trans a1
  have h2 : 7/8 ≤ ‖1 + x₄‖ := by
    have := norm_sub_norm_le (1:ℂ) (-x₄)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h3 : 1 + x₄ ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨h3, ?_⟩
  have e : (1 + x₁) * (1 + x₂) * (1 + x₃) / (1 + x₄) - 1 =
      (x₁ + x₂ + x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ + x₁ * x₂ * x₃ - x₄) / (1 + x₄) := by
    field_simp; ring
  have b12 : ‖x₁ * x₂‖ ≤ κ * κ := by rw [norm_mul]; exact mul_le_mul a1 a2 (norm_nonneg _) h0
  have b13 : ‖x₁ * x₃‖ ≤ κ * κ := by rw [norm_mul]; exact mul_le_mul a1 a3 (norm_nonneg _) h0
  have b23 : ‖x₂ * x₃‖ ≤ κ * κ := by rw [norm_mul]; exact mul_le_mul a2 a3 (norm_nonneg _) h0
  have b123 : ‖x₁ * x₂ * x₃‖ ≤ κ * κ * κ := by rw [norm_mul]; exact mul_le_mul b12 a3 (norm_nonneg _) (mul_nonneg h0 h0)
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have h4 : ‖x₁ + x₂ + x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ + x₁ * x₂ * x₃ - x₄‖ ≤
      κ + κ + κ + κ * κ + κ * κ + κ * κ + κ * κ * κ + κ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ a4)
    refine (norm_add_le _ _).trans (add_le_add ?_ b123)
    refine (norm_add_le _ _).trans (add_le_add ?_ b23)
    refine (norm_add_le _ _).trans (add_le_add ?_ b13)
    refine (norm_add_le _ _).trans (add_le_add ?_ b12)
    refine (norm_add_le _ _).trans (add_le_add ?_ a3)
    exact (norm_add_le _ _).trans (add_le_add a1 a2)
  have h5 : κ * κ ≤ κ * (1/8) := mul_le_mul_of_nonneg_left h1 h0
  have h6 : κ * κ * κ ≤ κ * (1/8) := by nlinarith [mul_nonneg h0 h0]
  nlinarith

/-- Two leading terms Y, Y' of a sum R and a function Ψ in place of their quotient: Y' ≠ 0, Ψ = (Y/Y')(1+O(κ)) and
R = Y + Y' + O(κ)|Y'|. -/
structure Lead (Y Y' Ψ R : ℂ) (κ : ℝ) : Prop where
  ne : Y' ≠ 0
  psi : ‖Ψ - Y / Y'‖ ≤ κ * ‖Y / Y'‖
  sum : ‖R - (Y + Y')‖ ≤ κ * ‖Y'‖

/-- The premises of Lemma B.1 about Ψ at a point, and its consequence for R = F_{0,u+1}/(Q_0 Q_{u+1})
(appendices/fus_roots.tex:36-42 and 66-71): Ψ = (Y/Y')(1+O(ε)), 1 + Ψ ≠ 0, ε max(1,|Ψ|) ≤ η|1+Ψ| and R = Y'(1+Ψ)(1+O(η)). -/
structure Count (Y Y' Ψ R : ℂ) (ε η : ℝ) : Prop where
  ne : Y' ≠ 0
  psi : ‖Ψ - Y / Y'‖ ≤ ε * ‖Y / Y'‖
  one : 1 + Ψ ≠ 0
  sep : ε * max 1 ‖Ψ‖ ≤ η * ‖1 + Ψ‖
  sum : ‖R - Y' * (1 + Ψ)‖ ≤ η * ‖Y' * (1 + Ψ)‖

/-- **The sum with two leading terms** (appendices/fus_roots.tex:66-70): R/Y' = 1 + Ψ + O(κ) max(1,|Ψ|). -/
theorem Lead.sum_le {Y Y' Ψ R : ℂ} {κ : ℝ} (H : Lead Y Y' Ψ R κ) (h0 : 0 ≤ κ) (hκ : κ ≤ 1/2) :
    ‖R - Y' * (1 + Ψ)‖ ≤ 3 * κ * max 1 ‖Ψ‖ * ‖Y'‖ := by
  have h1 : ‖Y / Y'‖ ≤ 2 * ‖Ψ‖ := by
    have h2 := norm_sub_norm_le (Y / Y') Ψ
    rw [norm_sub_rev] at h2
    have h3 := H.psi
    have h4 := mul_le_mul_of_nonneg_right hκ (norm_nonneg (Y / Y'))
    linarith
  have e : R - Y' * (1 + Ψ) = (R - (Y + Y')) - Y' * (Ψ - Y / Y') := by
    have := H.ne
    field_simp; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h2 : ‖Ψ - Y / Y'‖ ≤ κ * (2 * max 1 ‖Ψ‖) :=
    H.psi.trans (mul_le_mul_of_nonneg_left (h1.trans (by linarith [le_max_right 1 ‖Ψ‖])) h0)
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg Y')
  have h4 : κ * ‖Y'‖ ≤ κ * max 1 ‖Ψ‖ * ‖Y'‖ := by
    have := mul_le_mul_of_nonneg_left (le_max_left 1 ‖Ψ‖) h0
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  linarith [H.sum]

/-- If |1+Ψ| ≥ σ max(1,|Ψ|) and the relative error is small in comparison with σ, the premises hold. -/
theorem Lead.count {Y Y' Ψ R : ℂ} {κ σ ε η : ℝ} (H : Lead Y Y' Ψ R κ) (h0 : 0 ≤ κ) (hκ : κ ≤ ε) (hε : ε ≤ 1/2) (hσ : 0 < σ)
    (hs : σ * max 1 ‖Ψ‖ ≤ ‖1 + Ψ‖) (h3 : 3 * ε ≤ η * σ) : Count Y Y' Ψ R ε η := by
  have hm : 1 ≤ max 1 ‖Ψ‖ := le_max_left _ _
  have hε0 : 0 ≤ ε := h0.trans hκ
  have hη : 0 ≤ η := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hσ
    linarith
  have key : 3 * ε * max 1 ‖Ψ‖ ≤ η * ‖1 + Ψ‖ := by
    calc _ ≤ η * σ * max 1 ‖Ψ‖ := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = η * (σ * max 1 ‖Ψ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hη
  refine ⟨H.ne, H.psi.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _)), ?_, ?_, ?_⟩
  · refine norm_pos_iff.1 (lt_of_lt_of_le ?_ hs)
    exact mul_pos hσ (by linarith)
  · have := mul_nonneg hε0 (by linarith : 0 ≤ max 1 ‖Ψ‖)
    linarith
  · refine (H.sum_le h0 (hκ.trans hε)).trans ?_
    rw [norm_mul]
    have h5 : 3 * κ * max 1 ‖Ψ‖ ≤ η * ‖1 + Ψ‖ := le_trans (by gcongr) key
    calc _ ≤ η * ‖1 + Ψ‖ * ‖Y'‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = _ := by ring

/-! ### The rows -/

section Row
variable {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t ε : ℝ} {w : ℂ} {u v i k l : ℕ}

/-- An arc without edges between its end edges. -/
theorem ArcSums.succ (hε : 0 ≤ ε) (i : ℕ) : ArcSums h Q t ε w i (i+1) :=
  arc_sums (Nat.lt_succ_self i) hε fun l h1 h2 => absurd h2 (by omega)

theorem ArcSums.fst (H : ArcSums h Q t ε w i k) (h1 : i < l) (h2 : l ≤ k) (hi : Q (w + sh t i) ≠ 0) (hl : Q (w + sh t l) ≠ 0) :
    ‖∑ m ∈ Finset.Ico i l, term h Q t m w - term h Q t i w‖ ≤ ((l - i : ℕ) : ℝ) * ε * ‖term h Q t i w‖ := by
  have h3 := H.1 l h1 h2
  have h4 : 0 < ‖Q (w + sh t i) * Q (w + sh t l)‖ := norm_pos_iff.2 (mul_ne_zero hi hl)
  rw [fused_eq, ← mul_sub, norm_mul, norm_mul _ (term h Q t i w), mul_left_comm] at h3
  exact le_of_mul_le_mul_left h3 h4

theorem ArcSums.two (H : ArcSums h Q t ε w i k) (hi : Q (w + sh t i) ≠ 0) (hk : Q (w + sh t (k+1)) ≠ 0) :
    ‖∑ m ∈ Finset.Ico i (k+1), term h Q t m w - (term h Q t i w + term h Q t k w)‖ ≤
      ((k - i : ℕ) : ℝ) * ε * min ‖term h Q t i w‖ ‖term h Q t k w‖ := by
  have h3 := H.2.2
  have h4 : 0 < ‖Q (w + sh t i) * Q (w + sh t (k+1))‖ := norm_pos_iff.2 (mul_ne_zero hi hk)
  rw [fused_eq, ← mul_sub, norm_mul, mul_left_comm] at h3
  exact le_of_mul_le_mul_left h3 h4

theorem fused_div {j : ℕ} (hi : Q (w + sh t i) ≠ 0) (hj : Q (w + sh t j) ≠ 0) :
    fused h Q t i j w / (Q (w + sh t i) * Q (w + sh t j)) = ∑ m ∈ Finset.Ico i j, term h Q t m w := by
  rw [fused_eq, mul_div_cancel_left₀ _ (mul_ne_zero hi hj)]

/-- The comparisons of the edges follow from the sums: the end edges i, k of the arc dominate the edges between them. -/
theorem ArcSums.dom (H : ArcSums h Q t ε w i k) (hε : 0 ≤ ε) (hQ : ∀ l, i ≤ l → l ≤ k+1 → Q (w + sh t l) ≠ 0) (h1 : i < l)
    (h2 : l < k) : ‖term h Q t l w‖ ≤ 2 * ((k - i : ℕ) : ℝ) * ε * ‖term h Q t i w‖ ∧
      ‖term h Q t l w‖ ≤ 2 * ((k - i : ℕ) : ℝ) * ε * ‖term h Q t k w‖ := by
  have mono : ∀ m : ℕ, m ≤ k - i → ∀ x : ℝ, 0 ≤ x → (m:ℝ) * ε * x ≤ ((k - i : ℕ) : ℝ) * ε * x := fun m hm x hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hε) hx
  constructor
  · have a1 := (H.fst h1 h2.le (hQ i le_rfl (by omega)) (hQ l h1.le (by omega))).trans (mono _ (by omega) _ (norm_nonneg _))
    have a2 := (H.fst (l := l+1) (by omega) h2 (hQ i le_rfl (by omega)) (hQ (l+1) (by omega) (by omega))).trans
      (mono _ (by omega) _ (norm_nonneg _))
    have e : term h Q t l w = (∑ m ∈ Finset.Ico i (l+1), term h Q t m w - term h Q t i w) -
        (∑ m ∈ Finset.Ico i l, term h Q t m w - term h Q t i w) := by
      rw [Finset.sum_Ico_succ_top h1.le]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · have key : ∀ l, i < l → l ≤ k → ‖∑ m ∈ Finset.Ico l (k+1), term h Q t m w - term h Q t k w‖ ≤
        ((k - i : ℕ) : ℝ) * ε * ‖term h Q t k w‖ := fun l h3 h4 => by
      have h5 := H.2.1 l h3 h4
      have h6 : 0 < ‖Q (w + sh t l) * Q (w + sh t (k+1))‖ :=
        norm_pos_iff.2 (mul_ne_zero (hQ l h3.le (by omega)) (hQ (k+1) (by omega) le_rfl))
      rw [fused_eq, ← mul_sub, norm_mul, norm_mul _ (term h Q t k w), mul_left_comm] at h5
      exact (le_of_mul_le_mul_left h5 h6).trans (mono _ (by omega) _ (norm_nonneg _))
    have a1 := key l h1 h2.le
    have a2 := key (l+1) (by omega) h2
    have e : term h Q t l w = (∑ m ∈ Finset.Ico l (k+1), term h Q t m w - term h Q t k w) -
        (∑ m ∈ Finset.Ico (l+1) (k+1), term h Q t m w - term h Q t k w) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (show l < k+1 by omega)]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- **Ψ_U of an ordinary row** (13b_precision.tex:268-276), also of the rows for Δ ≥ 1, where v = 1.  If both end edges dominate
the edges between them in the four arcs [0,u], [-v,0], [-v,u+v], [u,u+v], then Ψ_U = (Y_0/Y_u)(1+O(ε)) and
F_{0,u+1} = Q_0 Q_{u+1} (Y_0 + Y_u + O(ε)|Y_u|).  The indices are shifted by v. -/
theorem lead_ordinary (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε) (h8 : 8 * ((u + 2*v + 1 : ℕ) : ℝ) * ε ≤ 1)
    (H1 : ArcSums h Q t ε w v (u+v)) (H2 : ArcSums h Q t ε w 0 v) (H3 : ArcSums h Q t ε w 0 (u+2*v))
    (H4 : ArcSums h Q t ε w (u+v) (u+2*v)) (hQ : ∀ l ≤ u+2*v+1, Q (w + sh t l) ≠ 0) (hh : ∀ l ≤ u+2*v, h l w ≠ 0) :
    Lead (term h Q t v w) (term h Q t (u+v) w) (PsiO h (fused h Q t) u v w)
      (fused h Q t v (u+v+1) w / (Q (w + sh t v) * Q (w + sh t (u+v+1)))) (8 * ((u + 2*v + 1 : ℕ) : ℝ) * ε) := by
  set κ := ((u + 2*v + 1 : ℕ) : ℝ) * ε with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hk8 : κ ≤ 1/8 := by linarith
  have mono : ∀ m : ℕ, m ≤ u + 2*v + 1 → (m:ℝ) * ε ≤ κ := fun m hm =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hε
  have hY : ∀ l, term h Q t l w = h l w / (Q (w + sh t l) * Q (w + sh t (l+1))) := fun l => rfl
  have hY0 : ∀ l ≤ u+2*v, term h Q t l w ≠ 0 := fun l hl =>
    div_ne_zero (hh l hl) (mul_ne_zero (hQ l (by omega)) (hQ (l+1) (by omega)))
  have hhY : ∀ l ≤ u+2*v, h l w = term h Q t l w * (Q (w + sh t l) * Q (w + sh t (l+1))) := fun l hl => by
    rw [hY, div_mul_cancel₀ _ (mul_ne_zero (hQ l (by omega)) (hQ (l+1) (by omega)))]
  obtain ⟨x₁, a1, e1⟩ := exists_fac hκ0 ((H1.1 (u+v) (by omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  obtain ⟨x₂, a2, e2⟩ := exists_fac hκ0 ((H3.1 (u+2*v) (by omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  obtain ⟨x₃, a3, e3⟩ := exists_fac hκ0 ((H4.2.1 (u+v+1) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  obtain ⟨x₄, a4, e4⟩ := exists_fac hκ0 ((H2.1 v (by omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  obtain ⟨g1, g2⟩ := quot_fac hk8 a1 a2 a3 a4
  have e : PsiO h (fused h Q t) u v w =
      term h Q t v w / term h Q t (u+v) w * ((1 + x₁) * (1 + x₂) * (1 + x₃) / (1 + x₄)) := by
    unfold PsiO
    rw [e1, e2, e3, e4, hhY (u+v) (by omega), hhY (u+2*v) le_rfl]
    have b1 := hY0 0 (by omega)
    have b2 := hY0 (u+v) (by omega)
    have b3 := hY0 (u+2*v) le_rfl
    have c1 := hQ 0 (by omega)
    have c2 := hQ v (by omega)
    have c3 := hQ (u+v) (by omega)
    have c4 := hQ (u+v+1) (by omega)
    have c5 := hQ (u+2*v) (by omega)
    have c6 := hQ (u+2*v+1) le_rfl
    generalize term h Q t 0 w = Y₀ at b1 ⊢
    generalize term h Q t (u+v) w = Y₁ at b2 ⊢
    generalize term h Q t (u+2*v) w = Y₂ at b3 ⊢
    generalize Q (w + sh t 0) = q₀ at c1 ⊢
    generalize Q (w + sh t v) = q₁ at c2 ⊢
    generalize Q (w + sh t (u+v)) = q₂ at c3 ⊢
    generalize Q (w + sh t (u+v+1)) = q₃ at c4 ⊢
    generalize Q (w + sh t (u+2*v)) = q₄ at c5 ⊢
    generalize Q (w + sh t (u+2*v+1)) = q₅ at c6 ⊢
    field_simp
  refine ⟨hY0 _ (by omega), ?_, ?_⟩
  · rw [e, ← mul_sub_one, norm_mul, mul_comm, mul_assoc 8]
    exact mul_le_mul_of_nonneg_right g2 (norm_nonneg _)
  · rw [fused_div (hQ v (by omega)) (hQ (u+v+1) (by omega))]
    refine (H1.two (hQ v (by omega)) (hQ (u+v+1) (by omega))).trans ?_
    have h5 := mono (u+v-v) (by omega)
    have h6 : 0 ≤ ((u + v - v : ℕ) : ℝ) * ε := by positivity
    calc _ ≤ ((u + v - v : ℕ) : ℝ) * ε * ‖term h Q t (u+v) w‖ := mul_le_mul_of_nonneg_left (min_le_right _ _) h6
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [mul_assoc]; linarith) (norm_nonneg _)

/-- **Ψ_U of the terminal pair** (13b_precision.tex:282-285).  If both end edges dominate the edges between them in the two
complementary arcs [0,u] and [u,s], s = u+v, and Q_s = ω_* Q_0, then Ψ_U = ω_* F_{0,u}/F_{u,s} = (Y_0/Y_u)(1+O(ε)) and
F_{0,s} = Q_0 Q_s (Y_0 + Y_u + O(ε)|Y_u|). -/
theorem lead_terminal (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε) (h8 : 8 * ((u + v + 1 : ℕ) : ℝ) * ε ≤ 1)
    (H1 : ArcSums h Q t ε w 0 u) (H2 : ArcSums h Q t ε w u (u+v)) {ς : ℂ} (hς : Q (w + sh t (u+v)) = ς * Q (w + sh t 0))
    (hQ : ∀ l ≤ u+v, Q (w + sh t l) ≠ 0) (hh : ∀ l ≤ u, h l w ≠ 0) :
    Lead (term h Q t 0 w) (term h Q t u w) (PsiT ς (fused h Q t) u v w)
      (fused h Q t 0 (u+v) w / (Q (w + sh t 0) * Q (w + sh t (u+v)))) (8 * ((u + v + 1 : ℕ) : ℝ) * ε) := by
  set κ := ((u + v + 1 : ℕ) : ℝ) * ε with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hk8 : κ ≤ 1/8 := by linarith
  have mono : ∀ m : ℕ, m ≤ u + v + 1 → (m:ℝ) * ε ≤ κ := fun m hm =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hε
  have hY0 : ∀ l ≤ u, term h Q t l w ≠ 0 := fun l hl =>
    div_ne_zero (hh l hl) (mul_ne_zero (hQ l (by omega)) (hQ (l+1) (by omega)))
  obtain ⟨x₁, a1, e1⟩ := exists_fac hκ0 ((H1.1 u (by omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  obtain ⟨x₄, a4, e4⟩ := exists_fac hκ0 ((H2.1 (u+v) (by omega) le_rfl).trans
    (mul_le_mul_of_nonneg_right (mono _ (by omega)) (norm_nonneg _)))
  have a0 : ‖(0:ℂ)‖ ≤ κ := by rw [norm_zero]; exact hκ0
  obtain ⟨g1, g2⟩ := quot_fac hk8 a1 a0 a0 a4
  rw [add_zero, mul_one, mul_one] at g2
  have e : PsiT ς (fused h Q t) u v w = term h Q t 0 w / term h Q t u w * ((1 + x₁) / (1 + x₄)) := by
    unfold PsiT
    rw [e1, e4]
    have b2 := hY0 u le_rfl
    have c1 := hQ 0 (by omega)
    have c2 := hQ u (by omega)
    have c3 := hQ (u+v) le_rfl
    rw [hς] at c3 ⊢
    have c4 := left_ne_zero_of_mul c3
    generalize term h Q t u w = Y₁ at b2 ⊢
    generalize Q (w + sh t 0) = q₀ at c1 ⊢
    generalize Q (w + sh t u) = q₁ at c2 ⊢
    field_simp
  refine ⟨hY0 _ le_rfl, ?_, ?_⟩
  · rw [e, ← mul_sub_one, norm_mul, mul_comm, mul_assoc 8]
    exact mul_le_mul_of_nonneg_right g2 (norm_nonneg _)
  · rw [fused_div (hQ 0 (by omega)) (hQ (u+v) le_rfl)]
    have s1 := H1.two (hQ 0 (by omega)) (hQ (u+1) (by omega))
    have s2 := H2.fst (l := u+v) (by omega) le_rfl (hQ u (by omega)) (hQ (u+v) le_rfl)
    have s3 : ∑ m ∈ Finset.Ico 0 (u+v), term h Q t m w - (term h Q t 0 w + term h Q t u w) =
        (∑ m ∈ Finset.Ico 0 (u+1), term h Q t m w - (term h Q t 0 w + term h Q t u w)) +
          (∑ m ∈ Finset.Ico u (u+v), term h Q t m w - term h Q t u w) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le u) (show u ≤ u + v by omega), Finset.sum_Ico_succ_top (Nat.zero_le u)]
      ring
    rw [s3]
    refine (norm_add_le _ _).trans ?_
    have h5 := mul_le_mul_of_nonneg_right (mono (u-0) (by omega)) (norm_nonneg (term h Q t u w))
    have h6 := mul_le_mul_of_nonneg_right (mono (u+v-u) (by omega)) (norm_nonneg (term h Q t u w))
    have h7 : 0 ≤ ((u - 0 : ℕ) : ℝ) * ε := by positivity
    have h8 := mul_le_mul_of_nonneg_left (min_le_right ‖term h Q t 0 w‖ ‖term h Q t u w‖) h7
    have h9 : 0 ≤ κ * ‖term h Q t u w‖ := by positivity
    rw [mul_assoc 8, mul_assoc 8]
    linarith

end Row

/-! ### On the contours -/

section Contours
variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {h₀ : Λ → ℝ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ}
  {K : Set ℂ} {γ : ℝ}

theorem ev_exp (hn : Tendsto n F atTop) {x M : ℝ} (hx : 0 < x) (hM : 0 < M) : ∀ᶠ a in F, Real.exp (-(x * n a)) ≤ M := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 : Tendsto (fun a => Real.exp (-(x * n a))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn'.const_mul_atTop hx))
  exact h2.eventually_le_const hM

/-- e^{-xL} < L^{-2} for large L. -/
theorem ev_sq (hn : Tendsto n F atTop) {x : ℝ} (hx : 0 < x) : ∀ᶠ a in F, Real.exp (-(x * n a)) < ((n a : ℝ) ^ 2)⁻¹ := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (hn'.const_mul_atTop hx)
  filter_upwards [h2.eventually_lt_const (show (0:ℝ) < x ^ 2 by positivity), hn'.eventually_gt_atTop 0] with a h3 h4
  have h5 : (x * n a) ^ 2 * Real.exp (-(x * n a)) < x ^ 2 := h3
  rw [mul_pow, mul_assoc] at h5
  have h6 : (n a : ℝ) ^ 2 * Real.exp (-(x * n a)) < 1 := by
    by_contra h7
    have := mul_le_mul_of_nonneg_left (not_lt.1 h7) (show 0 ≤ x ^ 2 by positivity)
    linarith
  rw [lt_inv_comm₀ (Real.exp_pos _) (by positivity), lt_inv_comm₀ (by positivity) (by positivity)]
  rw [← one_div, lt_div_iff₀ (by positivity)]
  linarith

section Scale
variable (hn : Tendsto n F atTop) (hh : Tendsto h₀ F atTop) (hh' : Tendsto (fun a => h₀ a / n a) F (𝓝 0))
include hn hh

/-- δ_L < L^{-2} for large L, as required in (6.2). -/
theorem delta_sq : ∀ᶠ a in F, Real.exp (-2 * bL (h₀ a) (n a)) < ((n a : ℝ) ^ 2)⁻¹ := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 hn')).eventually_ge_atTop (3/2)
  filter_upwards [h1, hh.eventually_ge_atTop 0, hn'.eventually_gt_atTop 0] with a h2 h3 h4
  have h2 : 3/2 ≤ Real.log ((n a : ℝ) + 1) := h2
  have h5 : (0:ℝ) < (n a : ℝ) + 1 := by linarith
  have h6 : Real.exp (-2 * bL (h₀ a) (n a)) ≤ Real.exp (-(3 * Real.log ((n a : ℝ) + 1))) :=
    Real.exp_le_exp.2 (by unfold bL; nlinarith)
  refine h6.trans_lt ?_
  rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity), mul_comm, Real.exp_mul, Real.exp_log h5]
  have h7 : ((n a : ℝ) + 1) ^ (3:ℝ) = ((n a : ℝ) + 1) ^ 3 := by exact_mod_cast Real.rpow_natCast ((n a : ℝ) + 1) 3
  rw [h7]
  nlinarith [sq_nonneg (n a : ℝ), mul_pos h4 h4]

include hh'

end Scale

/-- **The common contours of both scales**, L = n(a), with b_L = h_L + log²(L+1), δ_L = e^{-2b_L}: there are O(L) points p, and
for 0 < c < γ and ε > 0, for all small r₀, the following holds along F for every η > 0 and every C.

First scale: there are discs with generic radii such that G(e^{-cL},η,w) holds at every w in K outside the interior of their
union E.  There are at most εL marked components, of total diameter at most ε; every interval of length ε contains the real part
of a vertical line and the height of a horizontal line that avoid E; the diameter of each other component plus Ce^{-cL} is at
most e^{-h_L}.

Second scale: let (2s+1)c₂ < c, c₂ > 0.  In every component without dilations and with at most s of the points p there are discs
about these points, with generic radii in [e^{-c₂L}, 2e^{-c₂L}), such that G(e^{-(c-2sc₂)L},η,w) holds at every w in K that lies
in the old component outside the interior of the new discs.  The new components have diameters at most 4s e^{-c₂L}. -/
def Contours (F : Filter Λ) (n : Λ → ℕ) (h₀ : Λ → ℝ) (p : ∀ a, ι a → ℂ) (K : Set ℂ) (γ : ℝ) (G : Λ → ℝ → ℝ → ℂ → Prop) : Prop :=
  (∃ C₀ : ℝ, ∀ᶠ a in F, (Fintype.card (ι a) : ℝ) ≤ C₀ * n a) ∧
  ∀ c, 0 < c → c < γ → ∀ ε, 0 < ε → ∀ᶠ r₀ in 𝓝[>] (0:ℝ), ∀ η, 0 < η →
    (∀ C : ℝ, ∀ᶠ a in F, ∃ S : Discs (p a) (n a) (√(n a / bL (h₀ a) (n a))) (Real.exp (-2 * bL (h₀ a) (n a))) r₀, S.Generic ∧
      (∀ w ∈ K, w ∉ interior S.E → G a (Real.exp (-(c * n a))) η w) ∧
      (S.marked.card : ℝ) ≤ ε * n a ∧ ∑ D ∈ S.marked, diam D ≤ ε ∧
      (∀ x₀, (∃ x ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.re ≠ x) ∧ ∃ y ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.im ≠ y) ∧
      ∀ z, Disjoint (connectedComponentIn S.E z) S.dil →
        diam (connectedComponentIn S.E z) + C * Real.exp (-(c * n a)) ≤ Real.exp (-h₀ a)) ∧
    ∀ (s : ℕ) (c₂ : ℝ), 0 < c₂ → (2 * s + 1) * c₂ < c → ∀ᶠ a in F,
      ∀ (S : Discs (p a) (n a) (√(n a / bL (h₀ a) (n a))) (Real.exp (-2 * bL (h₀ a) (n a))) r₀) (z₀ : ℂ),
        Disjoint (connectedComponentIn S.E z₀) S.dil → (S.inC z₀).card ≤ s →
        ∃ ρ' : ι a → ℝ, (∀ i, ρ' i ∈ Ico (Real.exp (-(c₂ * n a))) (2 * Real.exp (-(c₂ * n a)))) ∧
          (∀ i j, p a i = p a j → ρ' i = ρ' j) ∧ Gen (S.inC z₀) (p a) ρ' ∧ S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ ∧
          (∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ 4 * s * Real.exp (-(c₂ * n a))) ∧
          ∀ w ∈ K, w ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') → G a (Real.exp (-((c - 2 * s * c₂) * n a))) η w

theorem Contours.mono {G G' : Λ → ℝ → ℝ → ℂ → Prop} (H : Contours F n h₀ p K γ G)
    (h : ∀ a ε η w, G a ε η w → G' a ε η w) : Contours F n h₀ p K γ G' := ⟨H.1, fun c h1 h2 ε h4 =>
  (H.2 c h1 h2 ε h4).mono fun _ h0 η h3 => ⟨fun C => ((h0 η h3).1 C).mono fun _ ⟨S, a1, a2, a3⟩ =>
    ⟨S, a1, fun w hw hwE => h _ _ _ _ (a2 w hw hwE), a3⟩,
      fun s c₂ h7 h8 => ((h0 η h3).2 s c₂ h7 h8).mono fun _ h9 S z₀ hz hs => by
        obtain ⟨ρ', b1, b2, b3, b4, b5, b6⟩ := h9 S z₀ hz hs
        exact ⟨ρ', b1, b2, b3, b4, b5, fun w hw hwE => h _ _ _ _ (b6 w hw hwE)⟩⟩⟩

/-- **The premises of Lemma B.1 about Ψ_U on the contours** (13b_precision.tex:268-278 and 345-347).  On the contours of
`OffDiscs.contours`, for every j of a set T of types, let Ψ = (Y/Y')(1+O(ε)) and R = Y + Y' + O(ε)|Y'|, as in `lead_ordinary` and
`lead_terminal`, and let D be a further estimate with the relative size ε.  Let the points p contain the zeros of 1 + Ψ in a set
U₀, and let (6.2) hold: |1+Ψ(w)| ≥ c₃ δ max(1,|Ψ(w)|) at every w in K at distance at least δ from these zeros,
0 < δ < L^{-2}.  Then 1 + Ψ ≠ 0, ε max(1,|Ψ|) ≤ η|1+Ψ| and R = Y'(1+Ψ)(1+O(η)) on the common contours of both scales, for all
types at the same time. -/
theorem OffDiscs.count (hn : Tendsto n F atTop) (hh : Tendsto h₀ F atTop) (hh' : Tendsto (fun a => h₀ a / n a) F (𝓝 0))
    {κ : Type*} {T : Set κ} {D : κ → Λ → ℝ → ℂ → Prop} (hD : ∀ j a ε ε' w, ε ≤ ε' → D j a ε w → D j a ε' w)
    {Y Y' Ψ R : κ → Λ → ℂ → ℂ} {P : Λ → ℝ → ℂ → Prop} (H : OffDiscs F n (fun a => bL (h₀ a) (n a)) p K γ P)
    {C₄ : ℝ} (hC₄ : 0 < C₄) (hP : ∀ᶠ a in F, ∀ ε, 0 ≤ ε → C₄ * ε ≤ 1 → ∀ w ∈ K, (∀ i, p a i ≠ w) → P a ε w → ∀ j ∈ T,
      D j a (C₄ * ε) w ∧ Lead (Y j a w) (Y' j a w) (Ψ j a w) (R j a w) (C₄ * ε))
    {C₀ : ℝ} (hN : ∀ᶠ a in F, (Fintype.card (ι a) : ℝ) ≤ C₀ * n a) {U₀ : Set ℂ}
    (hz : ∀ᶠ a in F, ∀ j ∈ T, ∀ z ∈ U₀, 1 + Ψ j a z = 0 → ∃ i, p a i = z) {c₃ : ℝ} (hc₃ : 0 < c₃)
    (hsep : ∀ᶠ a in F, ∀ j ∈ T, ∀ δ, 0 < δ → δ < ((n a : ℝ) ^ 2)⁻¹ → ∀ w ∈ K, (∀ z ∈ U₀, 1 + Ψ j a z = 0 → δ ≤ dist w z) →
      c₃ * δ * max 1 ‖Ψ j a w‖ ≤ ‖1 + Ψ j a w‖) :
    Contours F n h₀ p K γ fun a ε η w => ∀ j ∈ T, D j a ε w ∧ Count (Y j a w) (Y' j a w) (Ψ j a w) (R j a w) ε η := by
  refine ⟨⟨C₀, hN⟩, fun c hc hcγ ε hε => ?_⟩
  obtain ⟨c', hc', hc'γ⟩ := exists_between hcγ
  -- the common step: from the leading terms and the distances to the points
  have key : ∀ᶠ a in F, ∀ η, ∀ δ, 0 < δ → δ < ((n a : ℝ) ^ 2)⁻¹ → ∀ w ∈ K, (∀ i, δ ≤ dist w (p a i)) → ∀ ε' ε₁, 0 ≤ ε' →
      C₄ * ε' ≤ ε₁ → ε₁ ≤ 1/2 → 3 * ε₁ ≤ η * (c₃ * δ) → P a ε' w → ∀ j ∈ T,
        D j a ε₁ w ∧ Count (Y j a w) (Y' j a w) (Ψ j a w) (R j a w) ε₁ η := by
    filter_upwards [hz, hsep, hP] with a h1 h2 h3 η δ d0 d1 w hw hd ε' ε₁ k0 k1 k2 k3 hw' j hj
    obtain ⟨h4, h5⟩ := h3 ε' k0 (by linarith) w hw (fun i hi => by
      have := hd i
      rw [hi, dist_self] at this
      linarith) hw' j hj
    refine ⟨hD _ _ _ _ _ k1 h4, h5.count (by positivity) k1 k2 (mul_pos hc₃ d0) (h2 j hj δ d0 d1 w hw fun z hz hz0 => ?_) k3⟩
    obtain ⟨i, hi⟩ := h1 j hj z hz hz0
    rw [← hi]
    exact hd i
  -- the constant C₄ is absorbed in the exponent
  have hC : ∀ᶠ a in F, ∀ x : ℝ, C₄ * Real.exp (-((c' - x) * n a)) ≤ Real.exp (-((c - x) * n a)) := by
    filter_upwards [ev_exp hn (sub_pos.2 hc') (inv_pos.2 hC₄)] with a h1 x
    have e : Real.exp (-((c' - x) * n a)) = Real.exp (-((c' - c) * n a)) * Real.exp (-((c - x) * n a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    have h2 := mul_le_mul_of_nonneg_left h1 hC₄.le
    rw [mul_inv_cancel₀ hC₄.ne'] at h2
    calc _ ≤ 1 * Real.exp (-((c - x) * n a)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := one_mul _
  filter_upwards [H.contours hn hh hh' hN hc hcγ hε, H c' hc'γ] with r₀ ⟨g1, g2⟩ ⟨k1, k2⟩ η hη
  refine ⟨fun C => ?_, fun s c₂ hc₂ hsc => ?_⟩
  · filter_upwards [g1 C, k1, key, hC, ev_exp hn hc (show (0:ℝ) < 1/2 by norm_num), delta_sq hn hh,
      (exp_div_delta hn hh hh' hc).eventually_le_const (show (0:ℝ) < η * c₃ / 3 by positivity)] with a ⟨S, hS, _, b2, b3, b4, b5⟩
        a1 a2 a3 a4 a5 a6
    refine ⟨S, hS, fun w hw hwE => ?_, b2, b3, b4, b5⟩
    rw [div_le_iff₀ (Real.exp_pos _)] at a6
    have a7 := a3 0
    rw [sub_zero, sub_zero] at a7
    exact a2 _ _ (Real.exp_pos _) a5 w hw (S.off (Real.exp_pos _) hwE).1 _ _ (Real.exp_pos _).le a7 a4 (by linarith)
      (a1 S w hw hwE)
  · have hx : 0 < c - 2 * s * c₂ - c₂ := by linarith
    filter_upwards [g2 s c₂ hc₂, k2 s c₂ hc₂, key, hC,
      ev_exp hn (show 0 < c - 2 * s * c₂ by linarith) (show (0:ℝ) < 1/2 by norm_num), ev_sq hn hc₂,
      ev_exp hn hx (show (0:ℝ) < η * c₃ / 3 by positivity),
      (exp_div_delta hn hh hh' hc₂).eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with a a0 a1 a2 a3 a4 a5 a6 a8 S z₀ hz₀ hs
    obtain ⟨ρ', b1, b2, b3, b4, b5, _⟩ := a0 S z₀ hz₀ hs
    refine ⟨ρ', b1, b2, b3, b4, b5, fun w hw hwE => ?_⟩
    rw [div_le_iff₀ (Real.exp_pos _)] at a8
    have a9 : Real.exp (-((c - 2 * s * c₂) * n a)) ≤ η * c₃ / 3 * Real.exp (-(c₂ * n a)) := by
      rw [show -((c - 2 * s * c₂) * (n a : ℝ)) = -((c - 2 * s * c₂ - c₂) * n a) + -(c₂ * n a) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right a6 (Real.exp_pos _).le
    have d := ((S.second (Real.exp_pos _) hz₀ (Real.exp_pos (-(c₂ * n a))) (by linarith) b1).2.2.1 w hwE).1
    exact a2 _ _ (Real.exp_pos _) a5 w hw d _ _ (Real.exp_pos _).le (a3 (2 * s * c₂)) a4 (by linarith)
      (a1 S z₀ hz₀ hs ρ' b1 w hw hwE)

end Contours

/-! ### The premises of the local count for one type -/

section Local
variable {t ε ε' κ η : ℝ} {w : ℂ} {u v : ℕ}

/-- The vertices 0, …, m carry no zeros of Q at w, and in each arc of A both end edges dominate every edge between them:
|Y_l/Y_i| ≤ ε and |Y_l/Y_k| ≤ ε for i < l < k (appendices/fus_roots.tex:15-28). -/
def Doms (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t : ℝ) (A : Finset (ℕ × ℕ)) (m : ℕ) (ε : ℝ) (w : ℂ) : Prop :=
  (∀ l ≤ m, Q (w + sh t l) ≠ 0) ∧ ∀ q ∈ A, ∀ l, q.1 < l → l < q.2 →
    ‖term h Q t l w‖ ≤ ε * ‖term h Q t q.1 w‖ ∧ ‖term h Q t l w‖ ≤ ε * ‖term h Q t q.2 w‖

theorem Doms.mono {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {A : Finset (ℕ × ℕ)} {m : ℕ} (hε : ε ≤ ε') (H : Doms h Q t A m ε w) :
    Doms h Q t A m ε' w := ⟨H.1, fun q hq l h1 h2 => ⟨(H.2 q hq l h1 h2).1.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _)),
      (H.2 q hq l h1 h2).2.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩⟩

/-- The four arcs [0,u], [-v,0], [-v,u+v], [u,u+v] of an ordinary row, with the indices shifted by v. -/
def fourArcs (u v : ℕ) : Finset (ℕ × ℕ) := {(v, u+v), (0, v), (0, u+2*v), (u+v, u+2*v)}

/-- The two complementary arcs [0,u], [u,u+v] of the terminal pair. -/
def twoArcs (u v : ℕ) : Finset (ℕ × ℕ) := {(0, u), (u, u+v)}

/-- **The premises of Lemma B.1 on the boundary for an ordinary row** (appendices/fus_roots.tex:22-42, 66-71), at the point w,
with the indices shifted by v: the vertices -v, …, u+v+1 carry no zeros of Q, both end edges dominate the edges between them in
the four arcs with the relative size ε, Ψ_U = (Y_0/Y_u)(1+O(ε)), 1 + Ψ_U ≠ 0 and ε max(1,|Ψ_U|) ≤ η|1+Ψ_U|; and the consequence
F_{0,u+1} = Q_0 Q_{u+1} Y_u (1+Ψ_U)(1+O(η)).  Here F_ij are the fused eigenvalues as holomorphic functions. -/
def LocalO (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t : ℝ) (u v : ℕ) (ε η : ℝ) (w : ℂ) : Prop :=
  Doms h Q t (fourArcs u v) (u+2*v+1) ε w ∧ Count (term h Q t v w) (term h Q t (u+v) w) (PsiO h F u v w)
    (F v (u+v+1) w / (Q (w + sh t v) * Q (w + sh t (u+v+1)))) ε η

/-- The same for a type of the terminal pair (13b_precision.tex:282-286), s = u+v, Q_s = ω_* Q_0: the end edges dominate in the
two complementary arcs, Ψ_U = ω_* F_{0,u}/F_{u,s} = (Y_0/Y_u)(1+O(ε)), and F_{0,s} = Q_0 Q_s Y_u (1+Ψ_U)(1+O(η)). -/
def LocalT (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t : ℝ) (ς : ℂ) (u v : ℕ) (ε η : ℝ) (w : ℂ) : Prop :=
  Doms h Q t (twoArcs u v) (u+v) ε w ∧ Count (term h Q t 0 w) (term h Q t u w) (PsiT ς F u v w)
    (F 0 (u+v) w / (Q (w + sh t 0) * Q (w + sh t (u+v)))) ε η

theorem Lead.mono {Y Y' Ψ R : ℂ} (H : Lead Y Y' Ψ R κ) (hε : κ ≤ ε) : Lead Y Y' Ψ R ε :=
  ⟨H.ne, H.psi.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _)), H.sum.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩

/-- The leading terms and the comparisons of an ordinary row from the sums over its four arcs, with a common constant C.  At the
point w the functions F_ij are the sums of (2.8). -/
theorem local_ordinary {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε) {C : ℝ}
    (hC : 8 * ((u + 2*v + 1 : ℕ) : ℝ) ≤ C) (h1 : C * ε ≤ 1) (H1 : ArcSums h Q t ε w v (u+v)) (H2 : ArcSums h Q t ε w 0 v)
    (H3 : ArcSums h Q t ε w 0 (u+2*v)) (H4 : ArcSums h Q t ε w (u+v) (u+2*v)) (hQ : ∀ l ≤ u+2*v+1, Q (w + sh t l) ≠ 0)
    (hh : ∀ l ≤ u+2*v, h l w ≠ 0) (hF : ∀ i j, i < j → j ≤ u+2*v+1 → F i j w = fused h Q t i j w) :
    Doms h Q t (fourArcs u v) (u+2*v+1) (C * ε) w ∧ Lead (term h Q t v w) (term h Q t (u+v) w) (PsiO h F u v w)
      (F v (u+v+1) w / (Q (w + sh t v) * Q (w + sh t (u+v+1)))) (C * ε) := by
  have h2 := mul_le_mul_of_nonneg_right hC hε
  have e : PsiO h F u v w = PsiO h (fused h Q t) u v w := by
    unfold PsiO
    rw [hF v (u+v) (by omega) (by omega), hF 0 (u+2*v) (by omega) (by omega), hF (u+v+1) (u+2*v+1) (by omega) le_rfl,
      hF 0 v hv (by omega)]
  rw [e, hF v (u+v+1) (by omega) (by omega)]
  refine ⟨⟨hQ, fun q hq l h3 h4 => ?_⟩, (lead_ordinary hu hv hε (h2.trans h1) H1 H2 H3 H4 hQ hh).mono h2⟩
  have h5 : ArcSums h Q t ε w q.1 q.2 ∧ q.2 ≤ u+2*v := by
    simp only [fourArcs, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨H1, by simp only; omega⟩
    · exact ⟨H2, by simp only; omega⟩
    · exact ⟨H3, le_rfl⟩
    · exact ⟨H4, le_rfl⟩
  have h6 := h5.1.dom hε (fun l _ h7 => hQ l (by omega)) h3 h4
  have h8 : 2 * ((q.2 - q.1 : ℕ) : ℝ) * ε ≤ C * ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) h2
    have : ((q.2 - q.1 : ℕ) : ℝ) ≤ ((u + 2*v + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans (by omega)
    have h9 : (0:ℝ) ≤ ((u + 2*v + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨h6.1.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _)), h6.2.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))⟩

/-- The leading terms and the comparisons of a type of the terminal pair from the sums over the two arcs. -/
theorem local_terminal {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε) {C : ℝ}
    (hC : 8 * ((u + v + 1 : ℕ) : ℝ) ≤ C) (h1 : C * ε ≤ 1) (H1 : ArcSums h Q t ε w 0 u) (H2 : ArcSums h Q t ε w u (u+v)) {ς : ℂ}
    (hς : Q (w + sh t (u+v)) = ς * Q (w + sh t 0)) (hQ : ∀ l ≤ u+v+1, Q (w + sh t l) ≠ 0) (hh : ∀ l ≤ u, h l w ≠ 0)
    (hF : ∀ i j, i < j → j ≤ u+v → F i j w = fused h Q t i j w) :
    Doms h Q t (twoArcs u v) (u+v) (C * ε) w ∧ Lead (term h Q t 0 w) (term h Q t u w) (PsiT ς F u v w)
      (F 0 (u+v) w / (Q (w + sh t 0) * Q (w + sh t (u+v)))) (C * ε) := by
  have h2 := mul_le_mul_of_nonneg_right hC hε
  have e : PsiT ς F u v w = PsiT ς (fused h Q t) u v w := by
    unfold PsiT
    rw [hF 0 u (by omega) (by omega), hF u (u+v) (by omega) le_rfl]
  rw [e, hF 0 (u+v) (by omega) le_rfl]
  refine ⟨⟨fun l hl => hQ l (by omega), fun q hq l h3 h4 => ?_⟩,
    (lead_terminal hu hv hε (h2.trans h1) H1 H2 hς (fun l hl => hQ l (by omega)) hh).mono h2⟩
  have h5 : ArcSums h Q t ε w q.1 q.2 ∧ q.2 ≤ u+v := by
    simp only [twoArcs, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨H1, by simp only; omega⟩
    · exact ⟨H2, le_rfl⟩
  have h6 := h5.1.dom hε (fun l _ h7 => hQ l (by omega)) h3 h4
  have h8 : 2 * ((q.2 - q.1 : ℕ) : ℝ) * ε ≤ C * ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) h2
    have : ((q.2 - q.1 : ℕ) : ℝ) ≤ ((u + v + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans (by omega)
    have h9 : (0:ℝ) ≤ ((u + v + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨h6.1.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _)), h6.2.trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg _))⟩

theorem h_ne (e : Ends) {s c : ℂ → ℂ} {η : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η).re = 0) {w : ℂ}
    (hw : EdgeReg s c η w) (L l : ℕ) : e.h s c η L l w ≠ 0 := by
  rw [e.h_eq]
  exact mul_ne_zero ((c₀_good e hs hc hη (U := {w}) (by rintro _ rfl; exact hw) l).1 w rfl) (pow_ne_zero _ (hw.s_ne l))

/-- The translates of Q at the vertices do not vanish at the points that are none of the points p₀. -/
theorem ne_of_points {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {V : Finset ℂ} {k : ℕ} {p₀ : Fin k → ℂ} {w : ℂ}
    (hm : (mul p₀ w : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Q (z + σ)) w) (hp : ∀ i, p₀ i ≠ w) {σ : ℂ} (hσ : σ ∈ V) :
    Q (w + σ) ≠ 0 :=
  ne_zero_of_mul (f := fun z => Q (z + σ)) ((hQ.comp (by fun_prop : Differentiable ℂ fun z => z + σ)).analyticAt w)
    (order_le hm hσ) hp

end Local

#print axioms lead_ordinary
#print axioms lead_terminal
#print axioms ArcSums.dom
#print axioms Contours.mono
#print axioms OffDiscs.count
#print axioms local_ordinary
#print axioms local_terminal
#print axioms h_ne
#print axioms ne_of_points
end XXZ.AnnalsGibbs.TBA.Trunc
end
