import Original56.TieAxis
import AnnalsGibbs.ClaudeTBATieP

/-!
The comparison at a tie for Δ ≥ 1 by the minimum principle (13b_precision.tex:121-166, 187-188).

`tieL`, `tieC`: the function B(x,y) = min(𝓛_{g'+y},𝓛_{-g'+y}) - max(𝓛_{t'+y},𝓛_{-t'+y}) for t' = jt, g' = (j+2)t.
`tie_jump_isotropic`, `tie_jump_easyAxis`: B is continuous near (x₀,0), harmonic for y ≠ 0, and [B_y]/2π is (ρ_j - T_j) +
(ρ_{j+2} - T_{j+2}), without the first bracket at length two, j = 0.  `tie_isotropic_hopf`, `tie_easyAxis_hopf`: this is
negative, so B > 0 for small y ≠ 0 gives B(x₀,0) > 0.  `arc_isotropic`, `arc_easyAxis`: the comparison of the edges i < j of the
same parity at the tie.  `margin_isotropic`, `margin_easyAxis`: a uniform positive margin on compact sets for finitely many
edges. The premise `hoff` is the strict comparison for y ≠ 0.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Axis LogQuad
open scoped LogQuad

/-- B(x,y) of 13b_precision.tex:131-134 at the tie of the heights ±j and ±(j+2), Δ = 1. -/
def tieL (V : ℝ → ℝ → ℝ) (j : ℕ) (w : ℂ) : ℝ :=
  min (edgeLine V w.re (((j:ℝ) + 2) + w.im)) (edgeLine V w.re (-((j:ℝ) + 2) + w.im)) -
    max (edgeLine V w.re ((j:ℝ) + w.im)) (edgeLine V w.re (-(j:ℝ) + w.im))

/-- B(x,y) at the tie of the heights ±jt and ±(j+2)t, Δ > 1. -/
def tieC (t : ℝ) (V : Circ → ℝ → ℝ) (j : ℕ) (w : ℂ) : ℝ :=
  min (edgeCirc t V w.re (((j:ℝ) + 2) * t + w.im)) (edgeCirc t V w.re (-(((j:ℝ) + 2) * t) + w.im)) -
    max (edgeCirc t V w.re (j * t + w.im)) (edgeCirc t V w.re (-(j * t) + w.im))

section General
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {𝓜 : Model X μ} {Γ : Chars X μ} {h : Heights 𝓜 Γ} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {c : ℝ → X}

/-- B(x,y) for both regimes. -/
def tieB (h : Heights 𝓜 Γ) (V : X → ℝ → ℝ) (c : ℝ → X) (j : ℕ) (w : ℂ) : ℝ :=
  min (h.edgeL V (c w.re) (((j:ℝ) + 2) * h.t + w.im)) (h.edgeL V (c w.re) (-(((j:ℝ) + 2) * h.t) + w.im)) -
    max (h.edgeL V (c w.re) (j * h.t + w.im)) (h.edgeL V (c w.re) (-(j * h.t) + w.im))

namespace TieData
variable (D : TieData h H T V c)
include D

/-- V((j-1)t+y) - V((j+1)t+y) for all j ≥ 0; at height zero it is -I_2 and has no jump (13b_precision.tex:98-99). -/
theorem vertex_corner₀ (j : ℕ) (x₀ : ℝ) :
    ∃ p m : ℝ, Corner (fun w => V (c w.re) (((j:ℝ) - 1) * h.t + w.im) - V (c w.re) (((j:ℝ) + 1) * h.t + w.im)) x₀ p m ∧
      p - m = 2 * π * (if j = 0 then 0 else T j (c x₀) - H j (c x₀)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨e, he⟩ := Corner.of_harmonic (D.harm_IM 1 x₀).neg
    refine ⟨e, e, he.congr ?_, by simp⟩
    have ho : IsOpen {w : ℂ | |w.im| < h.t} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have h0 : {w : ℂ | |w.im| < h.t} ∈ 𝓝 (x₀ : ℂ) := ho.mem_nhds (by simpa using h.t_pos)
    filter_upwards [h0] with w hw
    have h1 := vertex_zero D.pot D.bm (c w.re) hw
    rw [show ((0:ℕ):ℝ) = 0 from Nat.cast_zero, show ((0:ℝ) - 1) * h.t + w.im = w.im - h.t by ring,
      show ((0:ℝ) + 1) * h.t + w.im = w.im + h.t by ring]
    exact h1
  · obtain ⟨p, m, h1, h2⟩ := D.vertex_corner hj x₀
    exact ⟨p, m, h1, by rw [h2, ite_eq_right hj.ne']⟩

/-- 𝓛_{(j+2)t+y} - 𝓛_{jt+y}: because of t'+a = g'-a the potentials enter through the vertex differences of the edges j and j+2. -/
theorem rise_corner (j : ℕ) {x₀ : ℝ} (hx : j = 0 → c x₀ ≠ 0) :
    ∃ p m : ℝ, Corner (fun w => h.edgeL V (c w.re) (((j:ℝ) + 2) * h.t + w.im) - h.edgeL V (c w.re) (j * h.t + w.im)) x₀ p m ∧
      p - m = 2 * π * ((if j = 0 then 0 else T j (c x₀) - H j (c x₀)) + (T (j+2) (c x₀) - H (j+2) (c x₀))) := by
  have k1 : ((j:ℝ) + 2) * h.t ≠ 0 := mul_ne_zero (by positivity) h.t_pos.ne'
  have k2 : (j:ℝ) * h.t ≠ 0 ∨ c x₀ ≠ 0 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inr (hx h0)
    · exact Or.inl (mul_ne_zero (Nat.cast_ne_zero.2 h0.ne') h.t_pos.ne')
  obtain ⟨e, h1⟩ := Corner.of_harmonic ((D.log x₀ _ (Or.inl k1)).sub (D.log x₀ _ k2))
  obtain ⟨p, m, h2, h3⟩ := D.vertex_corner₀ j x₀
  obtain ⟨p', m', h4, h5⟩ := D.vertex_corner (j := j+2) (by omega) x₀
  refine ⟨_, _, ((h1.add h2).add h4).congr (Eventually.of_forall fun w => ?_), by linear_combination h3 + h5⟩
  show _ = (h.U (c w.re) (((j:ℝ) + 2) * h.t + w.im) - h.U (c w.re) ((j:ℝ) * h.t + w.im)) +
    (V (c w.re) (((j:ℝ) - 1) * h.t + w.im) - V (c w.re) (((j:ℝ) + 1) * h.t + w.im)) +
    (V (c w.re) ((((j+2:ℕ):ℝ) - 1) * h.t + w.im) - V (c w.re) ((((j+2:ℕ):ℝ) + 1) * h.t + w.im))
  unfold Heights.edgeL
  beta_reduce
  rw [show ((j:ℝ) + 2) * h.t + w.im - h.t = ((j:ℝ) + 1) * h.t + w.im by ring,
    show ((j:ℝ) + 2) * h.t + w.im + h.t = ((j:ℝ) + 3) * h.t + w.im by ring,
    show (j:ℝ) * h.t + w.im - h.t = ((j:ℝ) - 1) * h.t + w.im by ring,
    show (j:ℝ) * h.t + w.im + h.t = ((j:ℝ) + 1) * h.t + w.im by ring,
    show (((j+2:ℕ):ℝ) - 1) * h.t + w.im = ((j:ℝ) + 1) * h.t + w.im by push_cast; ring,
    show (((j+2:ℕ):ℝ) + 1) * h.t + w.im = ((j:ℝ) + 3) * h.t + w.im by push_cast; ring]
  ring

/-- 13b_precision.tex:148-159: the jump of B_y at the tie. -/
theorem tie_jump (j : ℕ) {x₀ : ℝ} (hx : j = 0 → c x₀ ≠ 0) :
    ∃ p m : ℝ, Corner (tieB h V c j) x₀ p m ∧ (p - m) / (2*π) =
      (if j = 0 then 0 else (T j (c x₀) - H j (c x₀)) - T j (c x₀)) +
        ((T (j+2) (c x₀) - H (j+2) (c x₀)) - T (j+2) (c x₀)) := by
  obtain ⟨p, m, h1, h2⟩ := D.rise_corner j hx
  have hπ : 2 * π ≠ 0 := by positivity
  have hZ := D.flat (j := j+2) (by omega) x₀
  rw [show ((j+2:ℕ):ℝ) = (j:ℝ) + 2 by push_cast; ring] at hZ
  have aZ : |2 * π * T (j+2) (c x₀)| = 2 * π * T (j+2) (c x₀) := abs_of_pos (mul_pos (by positivity) (D.T_pos (j+1) _))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hU : Flat (fun w => h.edgeL V (c w.re) (((0:ℕ):ℝ) * h.t + w.im) -
        h.edgeL V (c w.re) (-(((0:ℕ):ℝ) * h.t) + w.im)) x₀ 0 := by
      have e : (fun w : ℂ => h.edgeL V (c w.re) (((0:ℕ):ℝ) * h.t + w.im) -
          h.edgeL V (c w.re) (-(((0:ℕ):ℝ) * h.t) + w.im)) = fun _ => 0 := funext fun w => by
        rw [Nat.cast_zero, zero_mul, neg_zero, sub_self]
      rw [e]
      exact ⟨harmonicAt_const 0, Eventually.of_forall fun _ => rfl, hasDerivAt_const _ _, Or.inr EventuallyEq.rfl⟩
    obtain ⟨p', m', h3, h4⟩ := tie_corner h1 hZ hU
    refine ⟨p', m', h3, ?_⟩
    rw [h4, h2, aZ, abs_zero, ite_eq_left rfl, ite_eq_left rfl]
    field_simp
    ring
  · have hU := D.flat hj x₀
    have aU : |2 * π * T j (c x₀)| = 2 * π * T j (c x₀) := by
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      exact abs_of_pos (mul_pos (by positivity) (D.T_pos n _))
    obtain ⟨p', m', h3, h4⟩ := tie_corner h1 hZ hU
    refine ⟨p', m', h3, ?_⟩
    rw [h4, h2, aZ, aU, ite_eq_right hj.ne', ite_eq_right hj.ne']
    field_simp
    ring

/-- 13b_precision.tex:160-166: strictness at the tie. -/
theorem tie_hopf (j : ℕ) {x₀ : ℝ} (hx : j = 0 → c x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieB h V c j w) : 0 < tieB h V c j x₀ := by
  obtain ⟨p, m, h1, h2⟩ := D.tie_jump j hx
  refine h1.pos ?_ hoff
  have h3 := D.H_pos (j+1) (c x₀)
  have h4 : (p - m) / (2*π) ≤ 0 := by
    rw [h2]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [ite_eq_left rfl]; linarith
    · rw [ite_eq_right hj.ne']
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have h5 := D.H_pos n (c x₀)
      linarith
  have h5 := (div_nonpos_iff.1 h4).resolve_left fun h6 => absurd h6.2 (not_le.2 (by positivity))
  linarith [h5.1]

theorem tie_step (j : ℕ) {x₀ : ℝ} (hx : j = 0 → c x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieB h V c j w) :
    h.edgeL V (c x₀) (j * h.t) < h.edgeL V (c x₀) (((j+2:ℕ):ℝ) * h.t) := by
  have h1 := D.tie_hopf j hx hoff
  unfold tieB at h1
  simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero] at h1
  rw [show ((j+2:ℕ):ℝ) = (j:ℝ) + 2 by push_cast; ring]
  exact (le_max_left _ _).trans_lt ((sub_pos.1 h1).trans_le (min_le_left _ _))

/-- 13b_precision.tex:185-187 for Δ ≥ 1: repeating the comparison on the inner subarcs orders all edges of one class at the tie.
-/
theorem arc {x₀ : ℝ} (hoff : ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieB h V c i w) {i j : ℕ} (hij : i < j)
    (hp : i % 2 = j % 2) (hx : i = 0 → c x₀ ≠ 0) : h.edgeL V (c x₀) (i * h.t) < h.edgeL V (c x₀) (j * h.t) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 * (k + 1) := ⟨(j - i) / 2 - 1, by omega⟩
  clear hij hp
  induction k with
  | zero => exact D.tie_step i hx (hoff i)
  | succ k ih => exact ih.trans (D.tie_step (i + 2 * (k + 1)) (fun h0 => by omega) (hoff _))

/-- (x,y) ↦ 𝓛_{β+y}(x) is continuous at (x₀,0) if x₀+iβ is not a zero of φ. -/
theorem edge_cont {x₀ β : ℝ} (hβ : β ≠ 0 ∨ c x₀ ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => h.edgeL V (c q.2) (β + q.1)) (0, x₀) := by
  have h1 := (_root_.HarmonicAt.analyticAt (D.log x₀ β hβ)).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ => pt q.2 q.1) (0, x₀) := by unfold pt; fun_prop
  have h3 : ContinuousAt (fun q : ℝ × ℝ => h.U (c (pt q.2 q.1).re) (β + (pt q.2 q.1).im)) (0, x₀) :=
    ContinuousAt.comp (g := fun w : ℂ => h.U (c w.re) (β + w.im)) (f := fun q : ℝ × ℝ => pt q.2 q.1) (x := (0, x₀))
      (by simpa only [pt_zero] using h1) h2
  simp only [pt_re, pt_im] at h3
  have h4 : ∀ s : ℝ, Continuous fun q : ℝ × ℝ => V (c q.2) (β + q.1 + s) := fun s =>
    D.pot.cont.comp ((D.cover.comp continuous_snd).prodMk ((continuous_const.add continuous_fst).add continuous_const))
  have h5 := (h3.sub (h4 (-h.t)).continuousAt).sub (h4 h.t).continuousAt
  exact h5

/-- 13b_precision.tex:187-188: compactness gives a uniform positive margin for finitely many edges. -/
theorem margin {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ x ∈ K, c x ≠ 0)
    (hoff : ∀ x₀ ∈ K, ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieB h V c i w) (N : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (h.edgeL V (c x) (j * h.t + y)) (h.edgeL V (c x) (-(j * h.t) + y)) -
        max (h.edgeL V (c x) (i * h.t + y)) (h.edgeL V (c x) (-(i * h.t) + y)) := by
  classical
  set g : ℕ × ℕ → ℝ × ℝ → ℝ := fun p q =>
    min (h.edgeL V (c q.2) (p.2 * h.t + q.1)) (h.edgeL V (c q.2) (-(p.2 * h.t) + q.1)) -
      max (h.edgeL V (c q.2) (p.1 * h.t + q.1)) (h.edgeL V (c q.2) (-(p.1 * h.t) + q.1)) with hg
  set S : Finset (ℕ × ℕ) := (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter fun p => p.1 < p.2 ∧ p.1 % 2 = p.2 % 2 with hS
  obtain ⟨ε, h1, h2⟩ := Ang.Tie.fin_unif S (P := fun p ε => ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ g p (y, x))
    (fun p ε ε' h1 h2 x hx y hy => h1.trans (h2 x hx y (hy.trans h1))) fun p hp => by
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hp
      have hc : ∀ x ∈ K, ∀ β : ℝ, ContinuousAt (fun q : ℝ × ℝ => h.edgeL V (c q.2) (β + q.1)) (0, x) := fun x hx β =>
        D.edge_cont (Or.inr (h0 x hx))
      obtain ⟨ε, h5, h6⟩ := Ang.Tie.unif (g := g p) (p := 0) hK
        (fun x hx => ((hc x hx _).min (hc x hx _)).sub ((hc x hx _).max (hc x hx _))) fun x hx => by
          have h7 := D.arc (hoff x hx) h3 h4 fun _ => h0 x hx
          simp only [hg, add_zero, Heights.edgeL_even D.pot D.even, min_self, max_self]
          exact sub_pos.2 h7
      exact ⟨ε, h5, fun x hx y hy => by simpa only [zero_add] using h6 x hx y hy⟩
  refine ⟨ε, h1, fun j hj i hi hp x hx y hy => h2 (i, j) ?_ x hx y hy⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, hi, hp⟩

end TieData
end General

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
  (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {V : ℝ → ℝ → ℝ}
  (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))

/-- The function of both regimes for t = 1. -/
theorem tieB_line (V : ℝ → ℝ → ℝ) (j : ℕ) : tieB lineHeights V (fun x : ℝ => x) j = tieL V j := by
  funext w
  have e : ∀ x β, lineHeights.edgeL V x β = edgeLine V x β := fun x β => rfl
  simp only [tieB, tieL, e, show lineHeights.t = 1 from rfl, mul_one]

include hl hT hV

/-- 13b_precision.tex:148-159 at Δ = 1: B is harmonic off the tie, and its normal derivative has the jump
2π((ρ_j - T_j) + (ρ_{j+2} - T_{j+2})), without the first bracket at length two. -/
theorem tie_jump_isotropic (j : ℕ) {x₀ : ℝ} (hx : j = 0 → x₀ ≠ 0) :
    ∃ P M : ℝ, Corner (tieL V j) x₀ P M ∧ (P - M) / (2*π) =
      (if j = 0 then 0 else (T j x₀ - holes l T j x₀) - T j x₀) + ((T (j+2) x₀ - holes l T (j+2) x₀) - T (j+2) x₀) := by
  rw [← tieB_line]
  exact (tieData_line hl hT hV).tie_jump j hx

/-- 13b_precision.tex:160-166 at Δ = 1: if B > 0 for small y ≠ 0, then B > 0 at the tie. -/
theorem tie_isotropic_hopf (j : ℕ) {x₀ : ℝ} (hx : j = 0 → x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieL V j w) : 0 < tieL V j x₀ := by
  rw [← tieB_line] at hoff ⊢
  exact (tieData_line hl hT hV).tie_hopf j hx hoff

/-- 13b_precision.tex:185-187 at Δ = 1: the edges of one class of heights are ordered at the tie. -/
theorem arc_isotropic {x₀ : ℝ} (hoff : ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieL V i w) {i j : ℕ} (hij : i < j)
    (hp : i % 2 = j % 2) (hx : i = 0 → x₀ ≠ 0) : edgeLine V x₀ i < edgeLine V x₀ j := by
  simp only [← tieB_line] at hoff
  have h1 : edgeLine V x₀ (i * 1) < edgeLine V x₀ (j * 1) := (tieData_line hl hT hV).arc hoff hij hp hx
  rwa [mul_one, mul_one] at h1

/-- 13b_precision.tex:187-188 at Δ = 1: the uniform positive margin on a compact set without 0. -/
theorem margin_isotropic {K : Set ℝ} (hK : IsCompact K) (h0 : (0:ℝ) ∉ K)
    (hoff : ∀ x₀ ∈ K, ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieL V i w) (N : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (edgeLine V x (j + y)) (edgeLine V x (-j + y)) - max (edgeLine V x (i + y)) (edgeLine V x (-i + y)) := by
  simp only [← tieB_line] at hoff
  obtain ⟨ε, h1, h2⟩ := (tieData_line hl hT hV).margin hK (fun x hx h3 => h0 (by rwa [← h3])) hoff N
  refine ⟨ε, h1, fun j hj i hi hp x hx y hy => ?_⟩
  have h3 : ε ≤ min (edgeLine V x (j * 1 + y)) (edgeLine V x (-(j * 1) + y)) -
      max (edgeLine V x (i * 1 + y)) (edgeLine V x (-(i * 1) + y)) := h2 j hj i hi hp x hx y hy
  simpa only [mul_one] using h3

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
  (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
  (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {V : Circ → ℝ → ℝ} {t : ℝ}
  (ht : t = Real.arcosh Δ) (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))
include hΔ hl hT ht hV

/-- 13b_precision.tex:148-159 for Δ > 1: B is harmonic off the tie, and its normal derivative has the jump
2π((ρ_j - T_j) + (ρ_{j+2} - T_{j+2})), without the first bracket at length two. -/
theorem tie_jump_easyAxis (j : ℕ) {x₀ : ℝ} (hx : j = 0 → (x₀ : Circ) ≠ 0) :
    ∃ P M : ℝ, Corner (tieC t V j) x₀ P M ∧ (P - M) / (2*π) =
      (if j = 0 then 0 else (T j (x₀ : Circ) - holes l T j (x₀ : Circ)) - T j (x₀ : Circ)) +
        ((T (j+2) (x₀ : Circ) - holes l T (j+2) (x₀ : Circ)) - T (j+2) (x₀ : Circ)) := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.tie_jump j hx

/-- 13b_precision.tex:160-166 for Δ > 1: if B > 0 for small y ≠ 0, then B > 0 at the tie. -/
theorem tie_easyAxis_hopf (j : ℕ) {x₀ : ℝ} (hx : j = 0 → (x₀ : Circ) ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieC t V j w) : 0 < tieC t V j x₀ := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.tie_hopf j hx hoff

/-- 13b_precision.tex:185-187 for Δ > 1: the edges of one class of heights are ordered at the tie. -/
theorem arc_easyAxis {x₀ : ℝ} (hoff : ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieC t V i w) {i j : ℕ} (hij : i < j)
    (hp : i % 2 = j % 2) (hx : i = 0 → (x₀ : Circ) ≠ 0) : edgeCirc t V x₀ (i * t) < edgeCirc t V x₀ (j * t) := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.arc hoff hij hp hx

/-- 13b_precision.tex:187-188 for Δ > 1: the uniform positive margin on a compact set without zeros of φ. -/
theorem margin_easyAxis {K : Set ℝ} (hK : IsCompact K) (h0 : ∀ x ∈ K, (x : Circ) ≠ 0)
    (hoff : ∀ x₀ ∈ K, ∀ i : ℕ, ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 → 0 < tieC t V i w) (N : ℕ) :
    ∃ ε, 0 < ε ∧ ∀ j ≤ N, ∀ i < j, i % 2 = j % 2 → ∀ x ∈ K, ∀ y : ℝ, |y| ≤ ε →
      ε ≤ min (edgeCirc t V x (j * t + y)) (edgeCirc t V x (-(j * t) + y)) -
        max (edgeCirc t V x (i * t + y)) (edgeCirc t V x (-(i * t) + y)) := by
  have D := tieData_circ hΔ hl hT ht hV
  subst ht
  exact D.margin hK h0 hoff N

end EasyAxis

#print axioms tie_jump_isotropic
#print axioms tie_isotropic_hopf
#print axioms arc_isotropic
#print axioms margin_isotropic
#print axioms tie_jump_easyAxis
#print axioms tie_easyAxis_hopf
#print axioms arc_easyAxis
#print axioms margin_easyAxis

end XXZ.AnnalsGibbs.TBA.Original
