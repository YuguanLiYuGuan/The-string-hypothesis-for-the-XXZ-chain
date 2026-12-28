import Original56.DiffPath
import Original56.OrbitsRat

/-!
(5.28) at almost every edge and the table of the closest edges at an exit (13_matching.tex:5-28), Δ = cos πα, 0 < α ≤ 1/2.

`dpi ϑ` is the distance of the height ϑ from π modulo 2π; the neighbours of the edge ϑ are the edges ϑ ± 2a, a = πα.

* `exit_table`: the table of l. 17-25 at ϑ = t_u + y, t_u = π(1-σA), for every type with a successor.  The first closer edges lie
  u steps back and v steps forward if σy < 0, and D = u+v steps back and v steps forward if σy > 0.  Modulo 2π these are the
  edges -t_u+y and t'+y, resp. -t'+y and t'+y, with t' = t_u + 2va.
* `edgejump_path`: (5.28) for the weak limits of the root measures of the chains at almost every edge π + s and π - s with
  0 < s < π; at a rational angle πA_J < s < π, since the edges with |s| < πA_J = π/s have no closer edge on their orbit.  (5.3)
  comes from Lemma 5.1 by the path from b = z = 0 (`rows_path`).  The second arguments at π + s are the
  midpoint offsets from the prescribed phases (`Bridge.Steps.first_edges`); the edge π - s is the complex conjugate of π + s
  (`dpi_conj`, `diff_conj`), its arcs have the opposite directions and offsets.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Bridge Bridge.Steps
open Lim Seg Plane Ang
open Axis (Cyl VC)
open Smooth (mulS)
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)

/-- Reflection at π: the edges near π - σs are those near π + s in the opposite order for σ = 1. -/
theorem dpi_turn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s x : ℝ) : dpi (π - σ * s + x) = dpi (π + s - σ * x) := by
  rcases hσ with rfl | rfl
  · rw [← dpi_neg, ← dpi_shift (π + s - 1 * x) (-1)]
    congr 1; push_cast; ring
  · congr 1; ring

/-- Complex conjugation exchanges the edges π - s + x and π + s - x. -/
theorem dpi_conj (s x : ℝ) : dpi (π - s + x) = dpi (π + s - x) := by simpa using dpi_turn (Or.inl rfl) s x

/-- 𝒟(x,π-s) = -𝒟(x,π+s) for a measure invariant under complex conjugation. -/
theorem diff_conj {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (a s x : ℝ) :
    VC μ ((π - s - a : ℝ) : Circ) x - VC μ ((π - s + a : ℝ) : Circ) x =
      -(VC μ ((π + (s - a) : ℝ) : Circ) x - VC μ ((π + (s + a) : ℝ) : Circ) x) := by
  have e : ∀ u : ℝ, VC μ ((π - u : ℝ) : Circ) x = VC μ ((π + u : ℝ) : Circ) x := fun u => by
    rw [← VC_refl hμ, ← AddCircle.coe_neg, ← AddCircle.coe_add_period (2*π) (-(π - u))]
    congr 2; ring
  rw [show π - s - a = π - (s + a) by ring, show π - s + a = π - (s - a) by ring, e, e]
  ring

/-- A function J(y) = ∫ π sinh(yκ)/κ Φ(κ) e^{-iκx} dκ is odd. -/
theorem odd_of_mulS {J : ℝ → ℝ} {Φ : ℝ → ℂ} {x c : ℝ} (h : ∀ y, |y| < c → (J y : ℂ) = mulS Φ y x) {y : ℝ} (hy : |y| < c) :
    J (-y) = -J y := by
  have h1 := h (-y) (by rwa [abs_neg])
  rw [mulS_odd, ← h y hy] at h1
  exact_mod_cast h1

/-- **The table of the first closer edges at an exit** (13_matching.tex:17-28).  Let the type r have a successor, y ≠ 0,
t_u = π(1-σ_rA_r) and t' = t_u + 2v_ra.  The first two parts: u_r steps back from t_u lies -t_u, and D_r steps back lies -t',
modulo 2π.  Third part, σ_ry < 0: the first edges closer to π than t_u + y are u_r steps back and v_r steps forward.  Fourth part,
σ_ry > 0: they are D_r steps back and v_r steps forward. -/
theorem exit_table {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (hr : ((r+1:ℕ):ℕ∞) ≤ Λ) {y : ℝ} (hy : y ≠ 0) :
    (∃ n : ℤ, tU α r - 2 * (row α r).u * (π*α) = -tU α r + 2 * π * n) ∧
    (∃ n : ℤ, tU α r - 2 * ((row α r).u + (row α r).v) * (π*α) = -(tU α r + 2 * (row α r).v * (π*α)) + 2 * π * n) ∧
    ((row α r).σ * y < 0 → |y| < π * (row α r).c →
      dpi (tU α r + y - 2 * (row α r).u * (π*α)) < dpi (tU α r + y) ∧
      dpi (tU α r + y + 2 * (row α r).v * (π*α)) < dpi (tU α r + y) ∧
      ∀ k : ℤ, -((row α r).u : ℤ) < k → k < (row α r).v → dpi (tU α r + y) ≤ dpi (tU α r + y + 2 * k * (π*α))) ∧
    (0 < (row α r).σ * y → |y| < π * (row α (r+1)).c →
      dpi (tU α r + y - 2 * ((row α r).u + (row α r).v) * (π*α)) < dpi (tU α r + y) ∧
      dpi (tU α r + y + 2 * (row α r).v * (π*α)) < dpi (tU α r + y) ∧
      ∀ k : ℤ, -((row α r).u + (row α r).v : ℤ) < k → k < (row α r).v →
        dpi (tU α r + y) ≤ dpi (tU α r + y + 2 * k * (π*α))) := by
  have hπ := Real.pi_pos
  have hr1 : (r:ℕ∞) ≤ Λ := (Nat.cast_le.2 r.le_succ).trans hr
  have hy1 := abs_pos.2 hy
  obtain ⟨⟨m, hm⟩, -⟩ := Plane.phase_int α r
  have hσ := Plane.sg_cases α r
  have hA := A_pred α h1
  have e0 : ∀ s : ℝ, dpi (π + s) = s → dpi (π - (row α r).σ * s) = s := fun s h => by
    have h2 := dpi_turn hσ s 0
    rw [add_zero, mul_zero, sub_zero] at h2
    rw [h2, h]
  refine ⟨⟨1 - m, ?_⟩, ⟨1 - m, ?_⟩, fun h2 h3 => ?_, fun h2 h3 => ?_⟩
  · unfold tU; push_cast; linear_combination -2 * π * hm
  · unfold tU; push_cast; linear_combination -2 * π * hm
  · have e1 : (row α r).σ * |y| = -y := by
      rcases hσ with h | h <;> rw [h] at h2 ⊢
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith)]; ring
    have e : tU α r + y = π - (row α r).σ * (π * (row α r).A + |y|) := by unfold tU; linear_combination e1
    obtain ⟨⟨b0, b1, b2, b3⟩, -⟩ := first_edges hL h1 hr1 (s := π * (row α r).A + |y|) (by linarith) (by rw [mul_add]; linarith)
    rw [e, e0 _ b0, sub_eq_add_neg _ (2 * ((row α r).u : ℝ) * (π*α))]
    refine ⟨?_, ?_, fun k k1 k2 => ?_⟩ <;> rw [dpi_turn hσ]
    · convert b1 using 2; ring
    · convert b2 using 2; ring
    · have h4 := b3 (-k) (by omega) (by omega)
      push_cast at h4
      convert h4 using 2; ring
  · have e1 : (row α r).σ * |y| = y := by
      rcases hσ with h | h <;> rw [h] at h2 ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have e : tU α r + y = π - (row α r).σ * (π * (row α r).A - |y|) := by unfold tU; linear_combination -e1
    have h4 : π * (row α (r+1)).A + π * (row α (r+1)).c = π * (row α r).A := by rw [← mul_add, hA]
    obtain ⟨⟨b0, b1, b2, b3⟩, -⟩ := first_edges hL (r := r+1) (by omega) hr (s := π * (row α r).A - |y|) (by linarith)
      (by rw [hA]; linarith)
    rw [e, e0 _ b0, sub_eq_add_neg _ (2 * (((row α r).u : ℝ) + (row α r).v) * (π*α))]
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have e5 : row α (n+1+1) = (row α (n+1)).next := rfl
    rw [e5] at b1 b2 b3
    by_cases hs : (row α (n+1)).d < (row α (n+1)).c
    · rw [Step.next_sw _ hs] at b1 b2 b3
      dsimp only at b1 b2 b3
      refine ⟨?_, ?_, fun k k1 k2 => ?_⟩ <;> rw [dpi_turn hσ]
      · convert b2 using 2; push_cast; ring
      · convert b1 using 2; ring
      · have h5 := b3 k (by push_cast; omega) (by omega)
        convert h5 using 2; ring
    · rw [Step.next_not _ hs] at b1 b2 b3
      dsimp only at b1 b2 b3
      refine ⟨?_, ?_, fun k k1 k2 => ?_⟩ <;> rw [dpi_turn hσ]
      · convert b1 using 2; push_cast; ring
      · convert b2 using 2; ring
      · have h5 := b3 (-k) (by omega) (by push_cast; omega)
        push_cast at h5
        convert h5 using 2; ring

section Chain
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (m L))]
  {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, m L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2)
  (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hm hν hν' hn hz

/-- **(5.28) at every edge for the finite chains** (13_matching.tex:5-15), a = πα.  Let I_n be the functions (3.16), I_1 = 0, and
let V be the potential of a weak limit μ of the root measures.  For almost all (x,s), 0 < s < π (s > πA_J if the table has J
rows), there is a row n such that the first edges closer to π than ϑ = π + s are u_n and v_n steps away on the two sides, and
𝒟(x,ϑ) = V(x+i(ϑ-a)) - V(x+i(ϑ+a)) = I_{u_n} + I_{v_n} - I_{u_n+v_n}.  The second arguments s - πA_n, s - πc_n and
s - π(A_n+c_n) are the offsets of the midpoints from the phases (`first_edges`).  At the edge π - s the first closer edges lie
u_n and v_n steps away in the opposite directions, the offsets change their signs, and the same formula holds. -/
theorem edgejump_path {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DataRow α b z j (I ((row α j).u + (row α j).v))) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      ∀ᵐ p : ℝ × ℝ, 0 < p.2 → p.2 < π → (∀ J : ℕ, len α = J → π * (row α J).A < p.2) →
        ∃ n : ℕ, 1 ≤ n ∧ (n:ℕ∞) ≤ len α ∧
          (dpi (π + p.2) = p.2 ∧ dpi (π + p.2 + 2 * (row α n).u * ((row α n).σ * (π*α))) < p.2 ∧
            dpi (π + p.2 - 2 * (row α n).v * ((row α n).σ * (π*α))) < p.2 ∧
            ∀ k : ℤ, -((row α n).v : ℤ) < k → k < (row α n).u → p.2 ≤ dpi (π + p.2 + 2 * k * ((row α n).σ * (π*α)))) ∧
          VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
            I (row α n).u p.1 (p.2 - π * (row α n).A) + I (row α n).v p.1 (p.2 - π * (row α n).c) -
              I ((row α n).u + (row α n).v) p.1 (p.2 - π * ((row α n).A + (row α n).c)) ∧
          (dpi (π - p.2) = p.2 ∧ dpi (π - p.2 - 2 * (row α n).u * ((row α n).σ * (π*α))) < p.2 ∧
            dpi (π - p.2 + 2 * (row α n).v * ((row α n).σ * (π*α))) < p.2 ∧
            ∀ k : ℤ, -((row α n).v : ℤ) < k → k < (row α n).u → p.2 ≤ dpi (π - p.2 - 2 * k * ((row α n).σ * (π*α)))) ∧
          VC μ ((π - p.2 - π*α : ℝ) : Circ) p.1 - VC μ ((π - p.2 + π*α : ℝ) : Circ) p.1 =
            I (row α n).u p.1 (π * (row α n).A - p.2) + I (row α n).v p.1 (π * (row α n).c - p.2) -
              I ((row α n).u + (row α n).v) p.1 (π * ((row α n).A + (row α n).c) - p.2) :=
  rows_path hF hr h0 h1 hm hν hν' hn hz fun μ _ hμ _ hD => by
    have hL := isLen_len h0 h1
    obtain ⟨b1, b2⟩ := mulS_rows h0 h1 b z hI1 hI
    have hne : ∀ᵐ p : ℝ × ℝ, ∀ n : ℕ, p.2 ≠ π * (row α n).A := ae_all_iff.2 fun n =>
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    filter_upwards [off_eq hL hD, hne] with p hp h2 h3 h4 h5
    obtain ⟨n, c1, c2, c3, c4⟩ : ∃ n : ℕ, 1 ≤ n ∧ (n:ℕ∞) ≤ len α ∧ π * (row α n).A < p.2 ∧
        p.2 < π * ((row α n).A + (row α n).c) := by
      by_cases hi : Irrational α
      · have e := (len_eq_top_iff h0 h1).2 hi
        obtain ⟨n, d1, d2⟩ := exists_row (by rw [← e]; exact hL) h3 h4 fun r => h2 (r+1)
        exact ⟨n+1, by omega, by rw [e]; exact le_top, d1, d2⟩
      · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 fun h => hi ((len_eq_top_iff h0 h1).1 h)
        have hL' : IsLen α (J:ℕ∞) := by rw [hJ]; exact hL
        obtain ⟨n, d1, d2, d3, d4⟩ := exists_row_fin hL'.complete (h5 J hJ.symm) h4 fun r _ _ => h2 r
        exact ⟨n, d1, by rw [← hJ]; exact_mod_cast d2, d3, d4⟩
    have hf := (first_edges hL c1 c2 c3 c4).1
    refine ⟨n, c1, c2, hf, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hπ := Real.pi_pos
    have hc := mul_pos hπ (hL.c_pos c1 c2)
    have hcA := mul_le_mul_of_nonneg_left ((hL.adm c1 c2).inv (n+1) le_rfl).c_le hπ.le
    have h6 := hp n c2 c3 c4
    rw [mul_add] at c4
    have y1 : |p.2 - π * (row α (n+1)).A| < π * (row α (n+1)).c := by rw [abs_lt]; constructor <;> linarith
    have y2 : |p.2 - π * (row α (n+1)).c| < π * (row α (n+1)).A := by rw [abs_lt]; constructor <;> linarith
    have y3 : |p.2 - π * ((row α (n+1)).A + (row α (n+1)).c)| < π * (row α (n+1)).c := by
      rw [abs_lt, mul_add]; constructor <;> linarith
    rw [← (b2 n c2 _ _).1 y1, ← (b2 n c2 _ _).2 y2, ← b1 (n+1) c1 c2 _ _ y3] at h6
    have h7 : VC μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 - VC μ ((π + (p.2 + π*α) : ℝ) : Circ) p.1 =
        I (row α (n+1)).u p.1 (p.2 - π * (row α (n+1)).A) + I (row α (n+1)).v p.1 (p.2 - π * (row α (n+1)).c) -
          I ((row α (n+1)).u + (row α (n+1)).v) p.1 (p.2 - π * ((row α (n+1)).A + (row α (n+1)).c)) := by exact_mod_cast h6
    refine ⟨h7, ⟨?_, ?_, ?_, fun k k1 k2 => ?_⟩, ?_⟩
    · have e := dpi_conj p.2 0
      rw [add_zero, sub_zero] at e
      rw [e]; exact hf.1
    · rw [sub_eq_add_neg _ (2 * ((row α (n+1)).u : ℝ) * _), dpi_conj, sub_neg_eq_add]; exact hf.2.1
    · rw [dpi_conj]; exact hf.2.2.1
    · rw [sub_eq_add_neg _ (2 * (k:ℝ) * _), dpi_conj, sub_neg_eq_add]; exact hf.2.2.2 k k1 k2
    · rw [diff_conj hμ, h7, ← neg_sub p.2, ← neg_sub p.2, ← neg_sub p.2, odd_of_mulS (fun y hy => (b2 n c2 _ y).1 hy) y1,
        odd_of_mulS (fun y hy => (b2 n c2 _ y).2 hy) y2, odd_of_mulS (fun y hy => b1 (n+1) c1 c2 _ y hy) y3]
      ring
end Chain

#print axioms dpi_turn
#print axioms dpi_conj
#print axioms diff_conj
#print axioms odd_of_mulS
#print axioms exit_table
#print axioms edgejump_path

end XXZ.AnnalsGibbs.TBA.Original
