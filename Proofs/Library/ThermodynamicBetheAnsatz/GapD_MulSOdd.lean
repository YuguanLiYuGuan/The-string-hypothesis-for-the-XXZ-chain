import AnnalsGibbs.ClaudeTBARel
import AnnalsGibbs.ClaudeTBASegm

/-!
Section 5.1 for Δ < 1 (09_segments.tex): the functions that enter the comparison of a strict segment with its two
children.  Heights are written as π + s.  For a segment of length D_r = u_r + v_r with midpoint offset y the end angles
have the offsets y ± σπd, and its interior maximum splits it into segments of lengths u_r and v_r.

Th is the exponent of the edge factors, JU, JV, JD are the functions I of the three lengths, gaU, gaV, gaD the exponents
of C_ij = F_{i+1,j}, and gU, gV minus the exponents of a_L, a_R for the children of lengths u_r and v_r.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

/-! ### Edge factors -/

/-- log|sinh((x + i(π+s))/2)|. -/
def Th (x s : ℝ) : ℝ := Real.log ((Real.cosh x + Real.cos s) / 2) / 2

/-- The derivative of Th in s, equal to -π K_{s/π}(x). -/
def Th' (x s : ℝ) : ℝ := -(Real.sin s / (2 * (Real.cosh x + Real.cos s)))

theorem Th_eq (x s : ℝ) : UCirc ((π + s : ℝ) : Circ) x = Th x s := by
  rw [UCirc_coe, USin_eq]
  unfold Th
  rw [add_comm π s, Real.cos_add_pi, sub_neg_eq_add]

theorem Th_even (x s : ℝ) : Th x (-s) = Th x s := by unfold Th; rw [Real.cos_neg]

theorem Th_per (x s : ℝ) (m : ℤ) : Th x (s + m * (2*π)) = Th x s := by unfold Th; rw [Real.cos_add_int_mul_two_pi]

/-! ### The functions I -/

/-- (2π)⁻¹ ∫ π sinh(yκ)/κ Φ(κ) e^{-iκx} dκ. -/
def Jf (Φ : ℝ → ℂ) (x y : ℝ) : ℝ := (mulS Φ y x).re

theorem mulS_odd (Φ : ℝ → ℂ) (y x : ℝ) : mulS Φ (-y) x = -mulS Φ y x := by
  unfold mulS
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  have h : shc (-y) κ = -shc y κ := by
    unfold shc
    split_ifs
    · rfl
    · rw [neg_mul, Real.sinh_neg, neg_div]
  beta_reduce
  rw [h]; push_cast; ring

theorem Jf_odd (Φ : ℝ → ℂ) (x y : ℝ) : Jf Φ x (-y) = -Jf Φ x y := by unfold Jf; rw [mulS_odd, Complex.neg_re]

theorem Jf_zero (Φ : ℝ → ℂ) (x : ℝ) : Jf Φ x 0 = 0 := by unfold Jf; rw [mulS_zero, Complex.zero_re]

section Defs
variable (α : ℝ) (H : ℕ → ℝ → ℝ)

/-- I at the length u_r, v_r and D_r = u_r + v_r. -/
def JU (r : ℕ) (x y : ℝ) : ℝ := Jf (XUh α H r) x y
def JV (r : ℕ) (x y : ℝ) : ℝ := Jf (XVh α H r) x y
def JD (r : ℕ) (x y : ℝ) : ℝ := Jf (XDh α H r) x y

/-- The exponent of C_ij for a strict segment of length D_r at the distance s = |y| from the midline. -/
def gaD (r : ℕ) (x s : ℝ) : ℝ := Th x (π * ((row α r).A + (row α r).c) - s) +
  (row α r).σ * (JU α H r x (π * (row α r).c - s) - JV α H r x (π * (row α r).A - s))

/-- The exponents of C_ij at the lengths u_r and v_r, when these exceed one. -/
def gaUV : ℕ → (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)
  | 0 => (fun _ _ => 0, fun _ _ => 0)
  | 1 => (fun _ _ => 0, fun _ _ => 0)
  | n+2 => if (row α (n+1)).d < (row α (n+1)).c then ((gaUV (n+1)).2, gaD α H (n+1))
      else (gaD α H (n+1), (gaUV (n+1)).2)

def gaU (r : ℕ) : ℝ → ℝ → ℝ := (gaUV α H r).1
def gaV (r : ℕ) : ℝ → ℝ → ℝ := (gaUV α H r).2

/-- Minus the exponent of a_L or a_R for the child of length u_r, at t = |y|, 0 < t < πc_r. -/
def gU (r : ℕ) (x t : ℝ) : ℝ := Th x (π * ((row α r).A + (row α r).c) - t) - gaU α H r x (π * (row α r).c - t) -
  (row α r).σ * (JD α H r x t + JV α H r x (π * (row α r).A - t))

/-- Minus the exponent of a_L or a_R for the child of length v_r. -/
def gV (r : ℕ) (x t : ℝ) : ℝ := Th x (π * ((row α r).A + (row α r).c) - t) - gaV α H r x (π * (row α r).A - t) +
  (row α r).σ * (JD α H r x t + JU α H r x (π * (row α r).c - t))

/-- The limits of (rL)⁻¹ log|Z_ij| at the lengths D_r, u_r and v_r, where V(s) is the potential at the height π + s.
(5.3) says that they vanish. -/
def ED (V : ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ := JD α H r x y -
  (V (y - (row α r).σ * π * (row α r).d - π*α) - V (y + (row α r).σ * π * (row α r).d + π*α))
def EU (V : ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ := JU α H r x y -
  (V (y - (row α r).σ * π * (row α r).A - π*α) - V (y + (row α r).σ * π * (row α r).A + π*α))
def EV (V : ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ := JV α H r x y -
  (V (y + (row α r).σ * π * (row α r).c - π*α) - V (y - (row α r).σ * π * (row α r).c + π*α))

/-- The limits (3.15) at the point x + i(π+s), the height of the edge 0, along a sequence of samples:
(rL)⁻¹ log|h_l| → log|sinh|, and for every row r ≤ Λ and every segment (i, i+D_r) with midpoint offset
|y| < πc_r the limits (rL)⁻¹ log|A| → H_i + I_{D_r}(x,y), (rL)⁻¹ log|B| → H_j - I_{D_r}(x,y) with A = F_ij, B = F_{i+1,j+1}. -/
structure PtF (Λ : ℕ∞) (x s : ℝ) (N : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) : Prop where
  hN : Tendsto N atTop atTop
  he : ∀ L l, e L l ≠ 0
  hq : ∀ L l, q L l ≠ 0
  le : ∀ l : ℕ, Tendsto (fun L => lg (N L) (e L l)) atTop (𝓝 (Th x (s + 2 * l * (π*α))))
  lF : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ (i : ℕ) (n : ℤ) (y : ℝ), |y| < π * (row α r).c →
    s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π) →
    ((∀ᶠ L in atTop, Fu (e L) (q L) i (i + ((row α r).u + (row α r).v)) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (Fu (e L) (q L) i (i + ((row α r).u + (row α r).v)))) atTop
        (𝓝 (Th x (y + (row α r).σ * π * (row α r).d) + JD α H r x y))) ∧
    ((∀ᶠ L in atTop, Fu (e L) (q L) (i+1) (i + ((row α r).u + (row α r).v) + 1) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (Fu (e L) (q L) (i+1) (i + ((row α r).u + (row α r).v) + 1))) atTop
        (𝓝 (Th x (y - (row α r).σ * π * (row α r).d) - JD α H r x y)))

/-- The limits (3.15) and in addition (5.2): (rL)⁻¹ log|Q_l| - κ_L → V. -/
structure PtL (Λ : ℕ∞) (V : ℝ → ℝ) (x s : ℝ) (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) : Prop extends PtF α H Λ x s N e q where
  lq : ∀ l : ℕ, Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V (s + (2 * l - 1) * (π*α))))

end Defs

variable {α : ℝ} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ}

/-- The next row at an interchange, d_r < c_r. -/
theorem nxt_sw {r : ℕ} (h1 : 1 ≤ r) (hs : (row α r).d < (row α r).c) :
    ((row α (r+1)).u = (row α r).v ∧ (row α (r+1)).v = (row α r).u + (row α r).v ∧ (row α (r+1)).A = (row α r).c ∧
      (row α (r+1)).c = (row α r).d ∧ (row α (r+1)).σ = -(row α r).σ) ∧
    (JU α H (r+1) = JV α H r ∧ JV α H (r+1) = JD α H r) ∧
    (XUh α H (r+1) = XVh α H r ∧ XVh α H (r+1) = XDh α H r) ∧
    (gaU α H (r+1) = gaV α H r ∧ gaV α H (r+1) = gaD α H r) ∧
    (EU α H V (r+1) = EV α H V r ∧ EV α H V (r+1) = ED α H V r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  have hX : ∀ κ, XUh α H (n+1+1) κ = XVh α H (n+1) κ ∧ XVh α H (n+1+1) κ = XDh α H (n+1) κ := fun κ => by
    have h1 := X_next (α := α) κ (hh H κ) (show 1 ≤ n+1 by omega)
    rw [ite_eq_left hs] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have e1 : XUh α H (n+1+1) = XVh α H (n+1) := funext fun κ => (hX κ).1
  have e2 : XVh α H (n+1+1) = XDh α H (n+1) := funext fun κ => (hX κ).2
  have e3 : JU α H (n+1+1) = JV α H (n+1) := by funext x y; unfold JU JV; rw [e1]
  have e4 : JV α H (n+1+1) = JD α H (n+1) := by funext x y; unfold JV JD; rw [e2]
  have e5 : gaUV α H (n+1+1) = ((gaUV α H (n+1)).2, gaD α H (n+1)) := by
    change (if _ then _ else _) = _; rw [ite_eq_left hs]
  have r1 : (row α (n+1+1)).u = (row α (n+1)).v := by rw [e, Step.next_sw _ hs]
  have r2 : (row α (n+1+1)).v = (row α (n+1)).u + (row α (n+1)).v := by rw [e, Step.next_sw _ hs]
  have r3 : (row α (n+1+1)).A = (row α (n+1)).c := by rw [e, Step.next_sw _ hs]
  have r4 : (row α (n+1+1)).c = (row α (n+1)).d := by rw [e, Step.next_sw _ hs]
  have r5 : (row α (n+1+1)).σ = -(row α (n+1)).σ := by rw [e, Step.next_sw _ hs]
  refine ⟨⟨r1, r2, r3, r4, r5⟩, ⟨e3, e4⟩, ⟨e1, e2⟩, ⟨by unfold gaU gaV; rw [e5], by unfold gaV; rw [e5]⟩, ?_, ?_⟩
  · funext x y
    unfold EU EV; rw [e3, r3, r5]; congr 3 <;> ring_nf
  · funext x y
    unfold EV ED; rw [e4, r4, r5]; congr 3 <;> ring_nf

/-- The next row when d_r ≥ c_r. -/
theorem nxt_not {r : ℕ} (h1 : 1 ≤ r) (hs : ¬ (row α r).d < (row α r).c) :
    ((row α (r+1)).u = (row α r).u + (row α r).v ∧ (row α (r+1)).v = (row α r).v ∧ (row α (r+1)).A = (row α r).d ∧
      (row α (r+1)).c = (row α r).c ∧ (row α (r+1)).σ = (row α r).σ) ∧
    (JU α H (r+1) = JD α H r ∧ JV α H (r+1) = JV α H r) ∧
    (XUh α H (r+1) = XDh α H r ∧ XVh α H (r+1) = XVh α H r) ∧
    (gaU α H (r+1) = gaD α H r ∧ gaV α H (r+1) = gaV α H r) ∧
    (EU α H V (r+1) = ED α H V r ∧ EV α H V (r+1) = EV α H V r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  have hX : ∀ κ, XUh α H (n+1+1) κ = XDh α H (n+1) κ ∧ XVh α H (n+1+1) κ = XVh α H (n+1) κ := fun κ => by
    have h1 := X_next (α := α) κ (hh H κ) (show 1 ≤ n+1 by omega)
    rw [ite_eq_right hs] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have e1 : XUh α H (n+1+1) = XDh α H (n+1) := funext fun κ => (hX κ).1
  have e2 : XVh α H (n+1+1) = XVh α H (n+1) := funext fun κ => (hX κ).2
  have e3 : JU α H (n+1+1) = JD α H (n+1) := by funext x y; unfold JU JD; rw [e1]
  have e4 : JV α H (n+1+1) = JV α H (n+1) := by funext x y; unfold JV; rw [e2]
  have e5 : gaUV α H (n+1+1) = (gaD α H (n+1), (gaUV α H (n+1)).2) := by
    change (if _ then _ else _) = _; rw [ite_eq_right hs]
  have r1 : (row α (n+1+1)).u = (row α (n+1)).u + (row α (n+1)).v := by rw [e, Step.next_not _ hs]
  have r2 : (row α (n+1+1)).v = (row α (n+1)).v := by rw [e, Step.next_not _ hs]
  have r3 : (row α (n+1+1)).A = (row α (n+1)).d := by rw [e, Step.next_not _ hs]
  have r4 : (row α (n+1+1)).c = (row α (n+1)).c := by rw [e, Step.next_not _ hs]
  have r5 : (row α (n+1+1)).σ = (row α (n+1)).σ := by rw [e, Step.next_not _ hs]
  refine ⟨⟨r1, r2, r3, r4, r5⟩, ⟨e3, e4⟩, ⟨e1, e2⟩, ⟨by unfold gaU; rw [e5], by unfold gaV; rw [e5]⟩, ?_, ?_⟩
  · funext x y
    unfold EU ED; rw [e3, r3, r5]
  · funext x y
    unfold EV; rw [e4, r4, r5]

#print axioms Th_eq
#print axioms nxt_sw
#print axioms nxt_not
end XXZ.AnnalsGibbs.TBA.Ang
end
