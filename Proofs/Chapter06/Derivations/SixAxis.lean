import Original56.Super
import AnnalsGibbs.ClaudeTBATrunc7

/-! Sections 6.2–6.3, Δ ≥ 1. The argument at integral heights uses the
superharmonic minimum principle. The off-disc estimates are adapted from
Bridge.StepsContourAxis, with these comparisons in place of Axis.tie_*. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Trunc.AF
open Seg Lim Axis Raw Ang Plane Smooth

/-- Iterating the successive comparisons gives the strict inequality in
one orbit. The integer height and the sign of the height are independent. -/
theorem order {E : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hoff : ∀ x y : ℝ, (∀ n : ℤ, x ≠ n * t) → |x| < |y| → (∃ k : ℤ, y = x + 2*k*t) → E x < E y)
    (hon : ∀ i : ℕ, max (E (i*t)) (E (-(i*t))) < min (E ((i+2)*t)) (E (-((i+2)*t))))
    (x y : ℝ) (h : |x| < |y|) (hs : ∃ k : ℤ, y = x + 2*k*t) : E x < E y := by
  by_cases hx : ∀ n : ℤ, x ≠ n * t
  · exact hoff x y hx h hs
  push Not at hx
  obtain ⟨n, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hs
  let m := n + 2*k
  have hm : (n:ℝ) * t + 2 * k * t = (m:ℝ)*t := by dsimp [m]; push_cast; ring
  rw [hm] at h ⊢
  rw [abs_mul, abs_mul, abs_of_pos ht, mul_lt_mul_iff_left₀ ht, ← Int.cast_abs, ← Int.cast_abs] at h
  have h' : |n| < |m| := by exact_mod_cast h
  have step : ∀ i j : ℕ, i < j → i % 2 = j % 2 →
      max (E (i*t)) (E (-(i*t))) < min (E (j*t)) (E (-(j*t))) := by
    intro i j hij hp
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 2 * (d + 1) := ⟨(j - i) / 2 - 1, by omega⟩
    clear hij hp
    induction d with
    | zero => simpa using hon i
    | succ d ih =>
      have hnext := hon (i + 2 * (d + 1))
      rw [show i + 2 * (d + 1 + 1) = i + 2 * (d + 1) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
      exact ih.trans (min_le_max.trans_lt hnext)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h'
  have h₁ := step n.natAbs m.natAbs (by omega) (by dsimp [m]; omega)
  have signs (a : ℤ) : (a:ℝ) * t = a.natAbs * t ∨ (a:ℝ) * t = -(a.natAbs * t) := by
    rcases show a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) by omega with ha | ha
    · exact .inl (by simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℝ) * t) ha)
    · have ha' : (a:ℝ) = -(a.natAbs : ℝ) := by simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℝ)) ha
      exact .inr (by rw [ha', neg_mul])
  refine lt_of_le_of_lt ?_ (h₁.trans_le ?_)
  · rcases signs n with h₂ | h₂ <;> rw [h₂]
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases signs m with h₂ | h₂ <;> rw [h₂]
    · exact min_le_left _ _
    · exact min_le_right _ _

section Filt
open scoped LogQuad
variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {K U : Set ℂ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ}

/-- The estimates off the discs at Δ = 1 for the rows j ≤ N, with one margin γ for all scales b. -/
theorem line_unif {b₀ z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b₀ z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends)
    (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → OnePoint ℂ)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f y ∂(rootM (e.r * n a) (r a))) F (𝓝 (∫ y, f y
      ∂(Axis.target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (hU : IsOpen U) (hKU : K ⊆ U) (N : ℕ)
    (hp : ∀ᶠ a in F, ∀ j, 1 ≤ j → j ≤ N → ∀ v ≤ j + 3, ∀ u ∈ U,
      analyticOrderAt (fun z => Qline (r a) (z + rowSh 1 j + sh 1 v)) u ≤ mul (p a) u) :
    ∃ γ > 0, ∀ b : Λ → ℝ, Tendsto b F atTop → Tendsto (fun a => b a / n a) F (𝓝 0) →
      OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ q ∈ dom j,
        ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.2 (w + rowSh 1 j)‖ ≤
          ε * ‖term (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 q.1 (w + rowSh 1 j)‖ := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume lineModel.S.s (holes l T) T :=
    equilibrium_competitor lineModel (by rw [hs]; exact hl) (by rw [hs]; exact hT)
  have hm : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  have := fin_target (M := lineModel) C 1 (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hm
  have hc := (Original.tieData_line hl hT rfl).pot.cont
  obtain ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩ := row_margin (t := 1) isOpen_ne (edgeLine_cont hc)
    (fun x hx => order one_pos (fun β β' hβ hlt ⟨k, hk⟩ => Original.offtie_isotropic hl hT rfl x
      (by simpa only [mul_one] using hβ) hlt ⟨k, Or.inl (by simpa only [mul_one] using hk)⟩)
      (fun j => by simpa only [Original.tieL, Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_one, sub_pos]
        using Original.tieL_pos hl hT rfl j (fun _ => hx))) hK hU hKU hK0 N
  simp only [mul_one] at g5
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  refine ⟨e.r * γ, mul_pos hr hγ, fun b hb hb' => ?_⟩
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

/-- The estimates off the discs at Δ > 1 for the rows j ≤ N, with one margin γ for all scales b. -/
theorem circ_unif {Δ : ℝ} (hΔ : 1 < Δ) {b₀ z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b₀ z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {t : ℝ} (ht : t = Real.arcosh Δ) (e : Ends)
    (hn : Tendsto n F atTop) {M : Λ → ℕ} (r : ∀ a, Fin (M a) → ℂ ⊕ Bool)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cyl ∘ r a))) F (𝓝 (∫ y, f (zeta y)
      ∂(Axis.target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < t) (hU : IsOpen U) (hKU : K ⊆ U) (N : ℕ)
    (hp : ∀ᶠ a in F, ∀ j, 1 ≤ j → j ≤ N → ∀ v ≤ j + 3, ∀ u ∈ U,
      analyticOrderAt (fun z => Qcirc (r a) (z + rowSh t j + sh t v)) u ≤ mul (p a) u) :
    ∃ γ > 0, ∀ b : Λ → ℝ, Tendsto b F atTop → Tendsto (fun a => b a / n a) F (𝓝 0) →
      OffDiscs F n b p K γ fun a ε w => ∀ j, 1 ≤ j → j ≤ N → ∀ q ∈ dom j,
        ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.2 (w + rowSh t j)‖ ≤
          ε * ‖term (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t q.1 (w + rowSh t j)‖ := by
  have C : Competitor volume (circleModel Δ hΔ).S.s (holes l T) T := equilibrium_competitor (circleModel Δ hΔ) hl hT
  have hm : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  have := fin_target (M := circleModel Δ hΔ) C t (pt := fun x v => (Sum.inl (x, v) : Cyl)) hm
  have hc := (Original.tieData_circ hΔ hl hT ht rfl).pot.cont
  obtain ⟨U', g1, g2, g3, g4, γ, hγ, g5⟩ := row_margin (t := t)
    (isOpen_ne_fun Real.continuous_sin continuous_const) (edgeCirc_cont hc t)
    (fun x hx => order (ht.symm ▸ Real.arcosh_pos hΔ)
      (fun β β' hβ hlt ⟨k, hk⟩ => Original.offtie_easyAxis hΔ hl hT ht rfl x hβ hlt ⟨k, .inl hk⟩)
      (fun j => by simpa only [Original.tieC, Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_pos]
        using Original.tieC_pos hΔ hl hT ht rfl j (fun _ he => hx (sin_of_circ he)))) hK hU hKU hK0 N
  have hr : (0:ℝ) < e.r := by exact_mod_cast e.r_pos
  refine ⟨e.r * γ, mul_pos hr hγ, fun b hb hb' => ?_⟩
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


end Filt
#print axioms AF.order
#print axioms AF.line_unif
#print axioms AF.circ_unif
end XXZ.AnnalsGibbs.TBA.Trunc.AF
