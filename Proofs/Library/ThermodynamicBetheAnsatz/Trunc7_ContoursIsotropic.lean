import AnnalsGibbs.ClaudeTBATrunc6
import AnnalsGibbs.ClaudeTBAThmA

/-!
The common contours at the equilibrium for Δ ≥ 1 (13b_precision.tex:205-250, 259-263 and 335-347).

For the row j, u = j and v = 1, the count of the zeros (Lemma B.1) requires that in each of the arcs [0,u], [-1,0],
[u,u+1], [-1,u+1] both end edges dominate every edge between them.  For Δ ≥ 1 the exponent 𝓛_β(x) increases strictly with |β| on
the heights of one row, by `Axis.tie_isotropic` and `Axis.tie_easyAxis`, where V is the potential of the measure (1.6) at the
solution of (4.2)-(4.4).  By compactness there is a common margin γ > 0 for finitely many rows and for all w = x + iy in a compact
set with |y| < t, x ≠ 0, and x not in πℤ for Δ > 1.  Together with the weak convergence of the measures of the roots, the
conclusion of Theorem A(i), this gives the estimate of the subordinate terms on the common contours without a further hypothesis.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis
open scoped LogQuad

/-! ### The sums over an arc -/

/-- The sums over an arc whose end edges i < k dominate the edges between them with relative size ε
(appendices/fus_roots.tex:49-64): F_{i,l} = Q_i Q_l Y_i (1+O(ε)) and F_{l,k+1} = Q_l Q_{k+1} Y_k (1+O(ε)) for the subarcs with
only one of the two end edges, and F_{i,k+1} = Q_i Q_{k+1} (Y_i + Y_k + O(ε) min(|Y_i|,|Y_k|)). -/
def ArcSums (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (t ε : ℝ) (w : ℂ) (i k : ℕ) : Prop :=
  (∀ l, i < l → l ≤ k → ‖fused h Q t i l w - Q (w + sh t i) * Q (w + sh t l) * term h Q t i w‖ ≤
    ((l - i : ℕ) : ℝ) * ε * ‖Q (w + sh t i) * Q (w + sh t l) * term h Q t i w‖) ∧
  (∀ l, i < l → l ≤ k → ‖fused h Q t l (k+1) w - Q (w + sh t l) * Q (w + sh t (k+1)) * term h Q t k w‖ ≤
    ((k + 1 - l : ℕ) : ℝ) * ε * ‖Q (w + sh t l) * Q (w + sh t (k+1)) * term h Q t k w‖) ∧
  ‖fused h Q t i (k+1) w - Q (w + sh t i) * Q (w + sh t (k+1)) * (term h Q t i w + term h Q t k w)‖ ≤
    ((k - i : ℕ) : ℝ) * ε * (‖Q (w + sh t i) * Q (w + sh t (k+1))‖ * min ‖term h Q t i w‖ ‖term h Q t k w‖)

/-- If both end edges dominate every edge between them, the sums over the arc have the form `ArcSums`. -/
theorem arc_sums {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {t ε : ℝ} {w : ℂ} {i k : ℕ} (hik : i < k) (hε : 0 ≤ ε)
    (H : ∀ l, i < l → l < k → ‖term h Q t l w‖ ≤ ε * ‖term h Q t i w‖ ∧ ‖term h Q t l w‖ ≤ ε * ‖term h Q t k w‖) :
    ArcSums h Q t ε w i k := by
  refine ⟨fun l h1 h2 => fused_rel (Finset.mem_Ico.2 ⟨le_rfl, h1⟩) hε fun m hm hne => ?_,
    fun l h1 h2 => fused_rel (Finset.mem_Ico.2 ⟨h2, Nat.lt_succ_self k⟩) hε fun m hm hne => ?_, ?_⟩
  · have h3 := Finset.mem_Ico.1 hm
    exact (H m (by omega) (by omega)).1
  · have h3 := Finset.mem_Ico.1 hm
    exact (H m (by omega) (by omega)).2
  · have h1 : Finset.Ico i (k+1) = insert i (insert k (Finset.Ioo i k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have h2 : k ∉ Finset.Ioo i k := by simp
    have h3 : i ∉ insert k (Finset.Ioo i k) := by simp [hik.ne]
    rw [fused_eq, h1, Finset.sum_insert h3, Finset.sum_insert h2, ← add_assoc, mul_add _ (_ + _), add_sub_cancel_left, norm_mul]
    have h4 : ‖∑ l ∈ Finset.Ioo i k, term h Q t l w‖ ≤ ((k - i : ℕ) : ℝ) * (ε * min ‖term h Q t i w‖ ‖term h Q t k w‖) := by
      have h5 : ∀ l ∈ Finset.Ioo i k, ‖term h Q t l w‖ ≤ ε * min ‖term h Q t i w‖ ‖term h Q t k w‖ := fun l hl => by
        obtain ⟨h5, h6⟩ := H l (Finset.mem_Ioo.1 hl).1 (Finset.mem_Ioo.1 hl).2
        rw [mul_min_of_nonneg _ _ hε]
        exact le_min h5 h6
      refine (norm_sum_le_of_le _ h5).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
      have h7 : ((k - i - 1 : ℕ) : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact mul_le_mul_of_nonneg_right h7 (mul_nonneg hε (le_min (norm_nonneg _) (norm_nonneg _)))
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans (le_of_eq ?_)
    ring

/-! ### The comparisons of one row -/

/-- The comparisons (k,l), the edge k dominates the edge l, of Lemma B.1 for the row j with u = j, v = 1.  The indices are
shifted by one, so that the arc [-1,u+1] consists of the edges 0, …, j+2 and the arc [0,u] of the edges 1, …, j+1.  There are no
edges strictly inside the arcs [-1,0] and [u,u+1]. -/
def dom (j : ℕ) : Finset (ℕ × ℕ) := ({1, j+1} ×ˢ Finset.Icc 2 j) ∪ ({0, j+2} ×ˢ Finset.Icc 1 (j+1))

/-- The shift of the row j: at w + `rowSh t j`, w = x + iy, the edge l has the height y - (j+2)t + 2lt. -/
def rowSh (t : ℝ) (j : ℕ) : ℂ := ((-(((j:ℝ) + 2) * t) : ℝ) : ℂ) * Complex.I

theorem rowSh_re (t : ℝ) (j : ℕ) (w : ℂ) : (w + rowSh t j).re = w.re := by simp [rowSh]

theorem rowSh_im (t : ℝ) (j : ℕ) (w : ℂ) : (w + rowSh t j).im = w.im - ((j:ℝ) + 2) * t := by simp [rowSh]; ring

theorem dom_le {j : ℕ} {q : ℕ × ℕ} (h : q ∈ dom j) : q.1 ≤ j + 2 ∧ q.2 ≤ j + 1 := by
  obtain ⟨k, l⟩ := q
  simp only [dom, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h
  omega

/-- The heights 2l - (j+2) of the edges: the dominant edge is farther from zero by at least 2. -/
theorem dom_abs {j : ℕ} {q : ℕ × ℕ} (h : q ∈ dom j) : |2 * (q.2:ℝ) - ((j:ℝ) + 2)| + 2 ≤ |2 * (q.1:ℝ) - ((j:ℝ) + 2)| := by
  obtain ⟨k, l⟩ := q
  simp only [dom, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h
  have key : ∀ m : ℝ, 0 ≤ m → |2 * (l:ℝ) - ((j:ℝ) + 2)| ≤ m → m + 2 ≤ |2 * (k:ℝ) - ((j:ℝ) + 2)| →
      |2 * (l:ℝ) - ((j:ℝ) + 2)| + 2 ≤ |2 * (k:ℝ) - ((j:ℝ) + 2)| := fun m _ h1 h2 => by linarith
  rcases h with ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩
  · have a1 : (2:ℝ) ≤ l := by exact_mod_cast h1
    have a2 : (l:ℝ) ≤ j := by exact_mod_cast h2
    refine key (j - 2) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    rcases hk with rfl | rfl
    · refine le_abs.2 (Or.inr ?_); push_cast; linarith
    · refine le_abs.2 (Or.inl ?_); push_cast; linarith
  · have a1 : (1:ℝ) ≤ l := by exact_mod_cast h1
    have a2 : (l:ℝ) ≤ j + 1 := by exact_mod_cast h2
    refine key j (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    rcases hk with rfl | rfl
    · refine le_abs.2 (Or.inr ?_); push_cast; linarith
    · refine le_abs.2 (Or.inl ?_); push_cast; linarith

/-- For both arcs of the row the end edges are compared with every edge between them. -/
theorem dom_arc {j : ℕ} {P : ℕ → ℕ → Prop} (H : ∀ q ∈ dom j, P q.1 q.2) {i k : ℕ} (hik : (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2))
    {l : ℕ} (h1 : i < l) (h2 : l < k) : P i l ∧ P k l := by
  constructor
  · refine H (i, l) ?_
    simp only [dom, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  · refine H (k, l) ?_
    simp only [dom, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega

/-- For |y| < t the dominant edge has the larger absolute height. -/
theorem dom_height {j : ℕ} {q : ℕ × ℕ} (h : q ∈ dom j) {t y : ℝ} (hy : |y| < t) :
    |y - ((j:ℝ) + 2) * t + 2 * q.2 * t| < |y - ((j:ℝ) + 2) * t + 2 * q.1 * t| := by
  have ht : 0 < t := (abs_nonneg y).trans_lt hy
  have h1 := dom_abs h
  have e : ∀ m : ℝ, y - ((j:ℝ) + 2) * t + 2 * m * t = y + (2 * m - ((j:ℝ) + 2)) * t := fun m => by ring
  rw [e, e]
  have h2 := abs_add_le y ((2 * (q.2:ℝ) - ((j:ℝ) + 2)) * t)
  have h3 := abs_sub_abs_le_abs_sub ((2 * (q.1:ℝ) - ((j:ℝ) + 2)) * t) (-y)
  rw [abs_neg, sub_neg_eq_add, add_comm _ y] at h3
  rw [abs_mul, abs_of_pos ht] at h2 h3
  nlinarith

/-- **The common margin.**  Let E(x,β) be continuous for x in the open set G and strictly increasing with |β| on the classes
β + 2tℤ.  Then the comparisons of the rows 1, …, N have a common margin γ > 0 on a neighbourhood of the compact set K. -/
theorem row_margin {E : ℝ → ℝ → ℝ} {t : ℝ} {G : Set ℝ} (hG : IsOpen G)
    (hE : ContinuousOn (fun q : ℝ × ℝ => E q.1 q.2) (G ×ˢ univ))
    (hlt : ∀ x ∈ G, ∀ β β' : ℝ, |β| < |β'| → (∃ k : ℤ, β' = β + 2 * k * t) → E x β < E x β') {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hK0 : ∀ w ∈ K, w.re ∈ G ∧ |w.im| < t) (N : ℕ) :
    ∃ U' : Set ℂ, IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧ (∀ w ∈ U', w.re ∈ G) ∧ ∃ γ > 0, ∀ j ≤ N, ∀ q ∈ dom j, ∀ w ∈ U',
      γ ≤ E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.1 * t) - E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.2 * t) := by
  let U₀ : Set ℂ := U ∩ {w | w.re ∈ G ∧ |w.im| < t}
  have hU₀ : IsOpen U₀ := hU.inter ((hG.preimage Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK hU₀ fun w hw => ⟨hKU hw, hK0 w hw⟩
  have key : ∀ j : ℕ, ∀ q ∈ dom j, ∃ γ > 0, ∀ w ∈ C, γ ≤ E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.1 * t) -
      E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.2 * t) := fun j q hq => by
    have hc : ∀ m : ℝ, ContinuousOn (fun w : ℂ => E (w + rowSh t j).re ((w + rowSh t j).im + 2 * m * t)) C := fun m => by
      refine hE.comp (f := fun w : ℂ => ((w + rowSh t j).re, (w + rowSh t j).im + 2 * m * t)) (by fun_prop)
        fun w hw => ⟨?_, mem_univ _⟩
      change (w + rowSh t j).re ∈ G
      rw [rowSh_re]
      exact (hCU hw).2.1
    refine hC.exists_forall_le' ((hc q.1).sub (hc q.2)) fun w hw => sub_pos.2 ?_
    refine hlt _ (by rw [rowSh_re]; exact (hCU hw).2.1) _ _ ?_ ⟨(q.1 : ℤ) - q.2, by push_cast; ring⟩
    rw [rowSh_im]
    exact dom_height hq (hCU hw).2.2
  have h1 : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range (N+1), ∀ q ∈ dom j, ∀ w ∈ C,
      γ ≤ E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.1 * t) - E (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.2 * t) := by
    refine (eventually_all_finset _).2 fun j _ => (eventually_all_finset _).2 fun q hq => ?_
    obtain ⟨γ, hγ, h⟩ := key j q hq
    filter_upwards [Ioc_mem_nhdsGT hγ] with γ' hγ' w hw
    exact hγ'.2.trans (h w hw)
  obtain ⟨γ, h2, hγ⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨interior C, isOpen_interior, hKC, fun w hw => (hCU (interior_subset hw)).1, fun w hw => (hCU (interior_subset hw)).2.1,
    γ, hγ, fun j hj q hq w hw => h2 j (Finset.mem_range.2 (by omega)) q hq w (interior_subset hw)⟩

theorem edgeLine_cont {V : ℝ → ℝ → ℝ} (h1 : Continuous fun q : ℝ × ℝ => V q.1 q.2) :
    ContinuousOn (fun q : ℝ × ℝ => edgeLine V q.1 q.2) ({x | x ≠ 0} ×ˢ univ) := by
  unfold edgeLine
  have c1 : Continuous fun q : ℝ × ℝ => ((q.1:ℂ) + q.2 * Complex.I) / 2 := by fun_prop
  have c2 : Continuous fun q : ℝ × ℝ => V q.1 (q.2 - 1) :=
    h1.comp (g := fun q : ℝ × ℝ => V q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, q.2 - 1)) (by fun_prop)
  have c3 : Continuous fun q : ℝ × ℝ => V q.1 (q.2 + 1) :=
    h1.comp (g := fun q : ℝ × ℝ => V q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, q.2 + 1)) (by fun_prop)
  refine ((c1.norm.continuousOn.log fun q hq => ?_).sub c2.continuousOn).sub c3.continuousOn
  refine norm_ne_zero_iff.2 (div_ne_zero (fun h => hq.1 ?_) two_ne_zero)
  have := congrArg Complex.re h
  simpa using this

theorem sin_half_ne {x : ℝ} (hx : Real.sin x ≠ 0) (β : ℝ) : Complex.sin (((x:ℂ) + β * Complex.I) / 2) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have h3 := congrArg Complex.re hk
  have h4 : (((x:ℂ) + β * Complex.I) / 2).re = x / 2 := by simp
  have h5 : ((k:ℂ) * (π:ℂ)).re = k * π := by simp
  rw [h4, h5] at h3
  refine hx ?_
  rw [show x = ((2 * k : ℤ) : ℝ) * π by push_cast; linarith]
  exact Real.sin_int_mul_pi _

theorem edgeCirc_cont {V : Circ → ℝ → ℝ} (h1 : Continuous fun q : Circ × ℝ => V q.1 q.2) (t : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => edgeCirc t V q.1 q.2) ({x | Real.sin x ≠ 0} ×ˢ univ) := by
  unfold edgeCirc
  have c0 : Continuous fun q : ℝ × ℝ => (q.1 : Circ) := coe_circ_cont.comp continuous_fst
  have c1 : Continuous fun q : ℝ × ℝ => Complex.sin (((q.1:ℂ) + q.2 * Complex.I) / 2) := by fun_prop
  have c2 : Continuous fun q : ℝ × ℝ => V q.1 (q.2 - t) :=
    h1.comp (g := fun q : Circ × ℝ => V q.1 q.2) (f := fun q : ℝ × ℝ => ((q.1 : Circ), q.2 - t)) (c0.prodMk (by fun_prop))
  have c3 : Continuous fun q : ℝ × ℝ => V q.1 (q.2 + t) :=
    h1.comp (g := fun q : Circ × ℝ => V q.1 q.2) (f := fun q : ℝ × ℝ => ((q.1 : Circ), q.2 + t)) (c0.prodMk (by fun_prop))
  refine ((c1.norm.continuousOn.log fun q hq => ?_).sub c2.continuousOn).sub c3.continuousOn
  exact norm_ne_zero_iff.2 (sin_half_ne hq.1 _)

theorem sin_of_circ {x : ℝ} (hx : (x : Circ) = 0) : Real.sin x = 0 := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).1 hx
  rw [← hm, zsmul_eq_mul, show (m:ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring]
  exact Real.sin_int_mul_pi _

/-- The common margin on the line, from the continuity of V and the strict comparison. -/
theorem margin_line {V : ℝ → ℝ → ℝ} (h1 : Continuous fun q : ℝ × ℝ => V q.1 q.2)
    (h2 : ∀ x β β' : ℝ, |β| < |β'| → (∃ k : ℤ, β' = β + 2 * k ∨ β' = -β + 2 * k) → ¬ (β = 0 ∧ x = 0) →
      edgeLine V x β < edgeLine V x β') {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (N : ℕ) :
    ∃ U' : Set ℂ, IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧ (∀ w ∈ U', w.re ≠ 0) ∧ ∃ γ > 0, ∀ j ≤ N, ∀ q ∈ dom j, ∀ w ∈ U',
      γ ≤ edgeLine V (w + rowSh 1 j).re ((w + rowSh 1 j).im + 2 * q.1) -
        edgeLine V (w + rowSh 1 j).re ((w + rowSh 1 j).im + 2 * q.2) := by
  obtain ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩ := row_margin (E := edgeLine V) (t := 1) isOpen_ne (edgeLine_cont h1)
    (fun x hx β β' h ⟨k, hk⟩ => h2 x β β' h ⟨k, Or.inl (by linarith)⟩ fun h0 => hx h0.2) hK hU hKU hK0 N
  simp only [mul_one] at g5
  exact ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩

/-- The common margin on the circle, from the continuity of V and the strict comparison. -/
theorem margin_circ {t : ℝ} {V : Circ → ℝ → ℝ} (h1 : Continuous fun q : Circ × ℝ => V q.1 q.2)
    (h2 : ∀ x β β' : ℝ, |β| < |β'| → (∃ k : ℤ, β' = β + 2 * k * t ∨ β' = -β + 2 * k * t) → ¬ (β = 0 ∧ (x : Circ) = 0) →
      edgeCirc t V x β < edgeCirc t V x β') {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < t) (N : ℕ) :
    ∃ U' : Set ℂ, IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧ (∀ w ∈ U', Real.sin w.re ≠ 0) ∧ ∃ γ > 0, ∀ j ≤ N, ∀ q ∈ dom j, ∀ w ∈ U',
      γ ≤ edgeCirc t V (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.1 * t) -
        edgeCirc t V (w + rowSh t j).re ((w + rowSh t j).im + 2 * q.2 * t) :=
  row_margin (E := edgeCirc t V) (t := t) (isOpen_ne_fun Real.continuous_sin continuous_const) (edgeCirc_cont h1 t)
    (fun x hx β β' h ⟨k, hk⟩ => h2 x β β' h ⟨k, Or.inl hk⟩ fun h0 => hx (sin_of_circ h0.2)) hK hU hKU hK0 N

open Classical in
/-- The list of the comparisons of the rows 1, …, N. -/
def rowList (t : ℝ) (N : ℕ) : Finset (ℂ × ℕ × ℕ) := (Finset.Icc 1 N).biUnion fun j => (dom j).image fun q => (rowSh t j, q.1, q.2)

theorem mem_rowList {t : ℝ} {N : ℕ} {q : ℂ × ℕ × ℕ} :
    q ∈ rowList t N ↔ ∃ j, (1 ≤ j ∧ j ≤ N) ∧ ∃ q' ∈ dom j, (rowSh t j, q'.1, q'.2) = q := by
  classical
  simp only [rowList, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]

/-! ### The theorems -/

variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {K U : Set ℂ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ} {b : Λ → ℝ}

/-- **The sums of the rows on the contours.**  If the comparisons of the rows 1, …, N hold outside the discs, then there the sums
over the arcs [0,u] and [-1,u+1] of each row have the form `ArcSums`. -/
theorem OffDiscs.rows {γ t : ℝ} {N : ℕ} {h : Λ → ℕ → ℂ → ℂ} {Q : Λ → ℂ → ℂ}
    (H : OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ q ∈ dom j,
      ‖term (h a) (Q a) t q.2 (w + rowSh t j)‖ ≤ ε * ‖term (h a) (Q a) t q.1 (w + rowSh t j)‖) :
    OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
      ArcSums (h a) (Q a) t ε (w + rowSh t j) i k := by
  refine H.mono fun a ε w hε h1 j hj hj' i k hik => arc_sums (by omega) hε fun l hl hl' => ?_
  exact dom_arc (P := fun k l => ‖term (h a) (Q a) t l (w + rowSh t j)‖ ≤ ε * ‖term (h a) (Q a) t k (w + rowSh t j)‖)
    (h1 j hj hj') hik hl hl'

/-- The string measure at the equilibrium is finite. -/
theorem fin_target {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {H T : ℕ → X → ℝ}
    {Y : Type*} [MeasurableSpace Y] (C : Competitor μ M.S.s H T) (t : ℝ) {pt : X → ℝ → Y}
    (hp : Measurable fun p : X × ℝ => pt p.1 p.2) : IsFiniteMeasure (target μ t (fun j x => T j x - H j x) pt) := by
  have D := Densities.of_competitor C
  haveI := strM_finite (t := t) D.intρ D.nonneg D.summ
  rw [← strM_map t _ hp]
  infer_instance

/-- **The common contours at Δ = 1** (13b_precision.tex:205-250, 335-347).  Let l, T be the solution of (4.2)-(4.4) and let the
measures of the roots converge weakly to the measure (1.6).  Let K be a compact set in Re w ≠ 0, |Im w| < 1, and let the points p
contain the zeros in a neighbourhood U of K of all translates of Q in the rows 1, …, N, with multiplicity.  Let b_L → ∞,
b_L/L → 0.  Then there is γ > 0 such that outside the discs, in the sense of `OffDiscs`, the term of each edge inside the arcs
[0,j] and [-1,j+1] of every row j ≤ N is at most e^{-cL} times the terms of both end edges, for every c < γ. -/
theorem contours_isotropic {b₀ z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b₀ z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends)
    (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → OnePoint ℂ)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f y ∂(rootM (e.r * n a) (r a))) F (𝓝 (∫ y, f y
      ∂(target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (hU : IsOpen U) (hKU : K ⊆ U) (N : ℕ)
    (hp : ∀ᶠ a in F, ∀ j, 1 ≤ j → j ≤ N → ∀ v ≤ j + 3, ∀ u ∈ U,
      analyticOrderAt (fun z => Qline (r a) (z + rowSh 1 j + sh 1 v)) u ≤ mul (p a) u)
    (hb : Tendsto b F atTop) (hb' : Tendsto (fun a => b a / n a) F (𝓝 0)) :
    ∃ γ > 0, OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ q ∈ dom j,
      ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.2 (w + rowSh 1 j)‖ ≤
        ε * ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.1 (w + rowSh 1 j)‖ := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes l T) T :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl) (by rw [hs]; exact hT)
  have hm : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  haveI := fin_target (M := lineModel) C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hm
  obtain ⟨h1, h2, -⟩ := tie_isotropic hl hT rfl
  obtain ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩ := margin_line h1 h2 hK hU hKU hK0 N
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  refine ⟨e.r * γ, mul_pos hr hγ, ?_⟩
  have H := contours_line (p := p) (b := b) (A := rowList 1 N) (γ := γ) e hn r hμ hK g1 g2 (fun q hq w hw => ?_)
    (fun q hq => ae_of_all _ fun w hw => ?_) (hp.mono fun a ha q hq v hv u hu => ?_) hb hb'
  · refine H.mono fun a ε w _ h j hj hj' q hq => ?_
    exact h (rowSh 1 j, q.1, q.2) (mem_rowList.2 ⟨j, ⟨hj, hj'⟩, q, hq, rfl⟩)
  · obtain ⟨j, _, q', hq', rfl⟩ := mem_rowList.1 hq
    change (w + rowSh 1 j).re ≠ 0
    rw [rowSh_re]
    exact g4 w hw
  · obtain ⟨j, hj, q', hq', rfl⟩ := mem_rowList.1 hq
    exact g5 j hj.2 q' hq' w hw
  · obtain ⟨j, hj, q', hq', rfl⟩ := mem_rowList.1 hq
    refine ha j hj.1 hj.2 v ?_ u (g3 hu)
    have h3 := dom_le hq'
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    omega

/-- **The common contours for Δ > 1** (13b_precision.tex:205-250, 335-347), t = arcosh Δ, as in `contours_isotropic`, for a
compact set K in Re w ∉ πℤ, |Im w| < t. -/
theorem contours_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b₀ z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b₀ z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {t : ℝ} (ht : t = Real.arcosh Δ) (e : Ends)
    (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → ℂ ⊕ Bool)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cyl ∘ r a))) F (𝓝 (∫ y, f (zeta y)
      ∂(target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < t) (hU : IsOpen U) (hKU : K ⊆ U) (N : ℕ)
    (hp : ∀ᶠ a in F, ∀ j, 1 ≤ j → j ≤ N → ∀ v ≤ j + 3, ∀ u ∈ U,
      analyticOrderAt (fun z => Qcirc (r a) (z + rowSh t j + sh t v)) u ≤ mul (p a) u)
    (hb : Tendsto b F atTop) (hb' : Tendsto (fun a => b a / n a) F (𝓝 0)) :
    ∃ γ > 0, OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ q ∈ dom j,
      ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.2 (w + rowSh t j)‖ ≤
        ε * ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.1 (w + rowSh t j)‖ := by
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T := equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hm : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  haveI := fin_target (M := circleModel Δ hΔ) C t (pt := fun x v => (Sum.inl (x, v) : Cyl)) hm
  obtain ⟨h1, h2, -⟩ := tie_easyAxis hΔ hl hT ht rfl
  obtain ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩ := margin_circ h1 h2 hK hU hKU hK0 N
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  refine ⟨e.r * γ, mul_pos hr hγ, ?_⟩
  have H := contours_circ (p := p) (b := b) (A := rowList t N) (γ := γ) e t hn r hμ hK g1 g2 (fun q hq w hw => ?_)
    (fun q hq => ae_of_all _ fun w hw => ?_) (hp.mono fun a ha q hq v hv u hu => ?_) hb hb'
  · refine H.mono fun a ε w _ h j hj hj' q hq => ?_
    exact h (rowSh t j, q.1, q.2) (mem_rowList.2 ⟨j, ⟨hj, hj'⟩, q, hq, rfl⟩)
  · obtain ⟨j, _, q', hq', rfl⟩ := mem_rowList.1 hq
    change Real.sin (w + rowSh t j).re ≠ 0
    rw [rowSh_re]
    exact g4 w hw
  · obtain ⟨j, hj, q', hq', rfl⟩ := mem_rowList.1 hq
    exact g5 j hj.2 q' hq' w hw
  · obtain ⟨j, hj, q', hq', rfl⟩ := mem_rowList.1 hq
    refine ha j hj.1 hj.2 v ?_ u (g3 hu)
    have h3 := dom_le hq'
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    omega

#print axioms OffDiscs.rows
#print axioms contours_isotropic
#print axioms contours_easyAxis

end XXZ.AnnalsGibbs.TBA.Trunc
end
