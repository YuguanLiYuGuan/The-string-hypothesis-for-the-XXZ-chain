import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.OrderClosed

/-!
Row by row elimination for the density equation of Section 4.4.

The rows of the table satisfy H_j = g_j + q_j (s_j H_{j-1} + ...), where the coupling to row
j+1 is s_{j+1} H_{j+1} inside a run and D_j H_j - s_{j+1} H_{j+1} at an interchange, and
D_j = s_{j+1} V_{j+1}.  If H_{j+1} = W H_j with 0 ≤ W ≤ V_{j+1}, the coupling is P H_j with
0 ≤ P ≤ D_j in both cases, and V_j = s_j + D_j V_j gives 0 ≤ W_j ≤ V_j one row to the left.
Only operators on a Banach lattice are used, so that the bounded continuous functions and
the integrable ones are treated together.
-/

noncomputable section
open Filter
open scoped Topology Classical

namespace XXZ.AnnalsGibbs.TBA

section Positive
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E]

/-- A positive operator on a Banach lattice. -/
def Pos (A : E →L[ℝ] E) : Prop := ∀ f, 0 ≤ f → 0 ≤ A f

namespace Pos
variable {A B : E →L[ℝ] E}

theorem zero : Pos (0 : E →L[ℝ] E) := fun _ _ => le_rfl

theorem one : Pos (1 : E →L[ℝ] E) := fun _ h => h

theorem add (hA : Pos A) (hB : Pos B) : Pos (A + B) := fun f h => add_nonneg (hA f h) (hB f h)

theorem mul (hA : Pos A) (hB : Pos B) : Pos (A * B) := fun f h => hA _ (hB f h)

theorem pow (hA : Pos A) (n : ℕ) : Pos (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hA

theorem mono (hA : Pos A) {f g : E} (h : f ≤ g) : A f ≤ A g := by
  have := hA (g - f) (sub_nonneg.2 h)
  rwa [map_sub, sub_nonneg] at this

theorem apply_le (hAB : Pos (B - A)) {f : E} (hf : 0 ≤ f) : A f ≤ B f := by
  have h : 0 ≤ B f - A f := hAB f hf
  exact sub_nonneg.1 h

theorem abs_apply_le (hA : Pos A) (f : E) : |A f| ≤ A |f| := by
  refine sup_le (hA.mono (le_abs_self f)) ?_
  rw [← map_neg]
  exact hA.mono (neg_le_abs f)

theorem opNorm_le (hA : Pos A) (hAB : Pos (B - A)) : ‖A‖ ≤ ‖B‖ := by
  refine A.opNorm_le_bound (norm_nonneg _) fun f => ?_
  have h1 : |A f| ≤ |B (|f|)| := (hA.abs_apply_le f).trans
    ((apply_le hAB (abs_nonneg f)).trans (le_abs_self _))
  have h2 := B.le_opNorm (|f|)
  rw [norm_abs_eq_norm] at h2
  exact (norm_le_norm_of_abs_le_abs h1).trans h2

theorem opNorm_le_one (hA : Pos A) (h : Pos (1 - A)) : ‖A‖ ≤ 1 :=
  (hA.opNorm_le h).trans ContinuousLinearMap.norm_id_le

end Pos

variable [CompleteSpace E]

/-- The Neumann series of (1 - A)⁻¹. -/
def geo (A : E →L[ℝ] E) : E →L[ℝ] E := ∑' n : ℕ, A ^ n

theorem geo_mul {A : E →L[ℝ] E} (h : ‖A‖ < 1) : geo A * (1 - A) = 1 := geom_series_mul_neg A h

theorem mul_geo {A : E →L[ℝ] E} (h : ‖A‖ < 1) : (1 - A) * geo A = 1 := mul_neg_geom_series A h

theorem geo_pos {A : E →L[ℝ] E} (hA : Pos A) (h : ‖A‖ < 1) : Pos (geo A) := by
  intro f hf
  have hs : Summable fun n : ℕ => A ^ n := summable_geometric_of_norm_lt_one h
  have h1 : HasSum (fun n : ℕ => (A ^ n) f) (geo A f) :=
    hs.hasSum.map (ContinuousLinearMap.apply ℝ E f) (ContinuousLinearMap.apply ℝ E f).continuous
  exact h1.nonneg fun n => hA.pow n f hf

theorem geo_eq {A : E →L[ℝ] E} (h : ‖A‖ < 1) (f : E) : geo A f = f + A (geo A f) := by
  have h1 : geo A f - A (geo A f) = f := congrArg (fun B : E →L[ℝ] E => B f) (mul_geo h)
  exact sub_eq_iff_eq_add.1 h1

theorem eq_geo {A : E →L[ℝ] E} (h : ‖A‖ < 1) {x f : E} (hx : x = f + A x) : x = geo A f := by
  have h1 : (1 - A) x = f := sub_eq_iff_eq_add.2 hx
  have h2 : geo A ((1 - A) x) = x := congrArg (fun B : E →L[ℝ] E => B x) (geo_mul h)
  rw [← h1, h2]

theorem geo_apply_norm {A : E →L[ℝ] E} (h : ‖A‖ ≤ 1 / 2) (f : E) : ‖geo A f‖ ≤ 2 * ‖f‖ := by
  have h1 : ‖geo A f‖ ≤ ‖f‖ + 1 / 2 * ‖geo A f‖ := by
    conv_lhs => rw [geo_eq (h.trans_lt (by norm_num)) f]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((A.le_opNorm _).trans ?_))
    gcongr
  linarith

/-- One row: if V = s + D V, 0 ≤ q ≤ 1 and 0 ≤ P ≤ D, the response (1 - q P)⁻¹ q s lies
between 0 and V. -/
theorem row_response {q P s D V : E →L[ℝ] E} (hq : Pos q) (hq1 : Pos (1 - q)) (hP : Pos P)
    (hPD : Pos (D - P)) (hs : Pos s) (hV : Pos V) (hD : Pos D) (hn : ‖q * P‖ < 1)
    (e : V = s + D * V) : Pos (geo (q * P) * q * s) ∧ Pos (V - geo (q * P) * q * s) := by
  have hg := geo_pos (hq.mul hP) hn
  refine ⟨(hg.mul hq).mul hs, ?_⟩
  have h1 : V - geo (q * P) * q * s =
      geo (q * P) * ((1 - q) * s + (1 - q) * (D * V) + q * ((D - P) * V)) := by
    have e1 : (1 - q * P) * V = q * s + ((1 - q) * s + (1 - q) * (D * V) + q * ((D - P) * V)) := by
      have : (1 - q * P) * V = V - q * P * V := by rw [sub_mul, one_mul]
      rw [this]
      nth_rewrite 1 [e]
      noncomm_ring
    have e2 : V = geo (q * P) * ((1 - q * P) * V) := by rw [← mul_assoc, geo_mul hn, one_mul]
    nth_rewrite 1 [e2]
    rw [e1]
    noncomm_ring
  rw [h1]
  exact hg.mul (((hq1.mul hs).add (hq1.mul (hD.mul hV))).add (hq.mul (hPD.mul hV)))

/-- The same bound for the first row, where the input is a given element φ. -/
theorem row_first {q P D : E →L[ℝ] E} {φ m : E} (hq : Pos q) (hq1 : Pos (1 - q)) (hP : Pos P)
    (hPD : Pos (D - P)) (hD : Pos D) (hφ : 0 ≤ φ) (hm : 0 ≤ m) (hn : ‖q * P‖ < 1)
    (e : m = φ + D m) : 0 ≤ geo (q * P) (q φ) ∧ geo (q * P) (q φ) ≤ m := by
  have hg := geo_pos (hq.mul hP) hn
  refine ⟨hg _ (hq _ hφ), ?_⟩
  have e1 : (1 - q * P) m = q φ + ((1 - q) φ + (1 - q) (D m) + q ((D - P) m)) := by
    change m - q (P m) = q φ + ((φ - q φ) + (D m - q (D m)) + q (D m - P m))
    rw [map_sub]
    nth_rewrite 1 [e]
    abel
  have e2 : m = geo (q * P) ((1 - q * P) m) := by
    have := congrArg (fun B : E →L[ℝ] E => B m) (geo_mul hn)
    exact this.symm
  rw [e1, map_add] at e2
  have h2 : 0 ≤ geo (q * P) ((1 - q) φ + (1 - q) (D m) + q ((D - P) m)) :=
    hg _ (add_nonneg (add_nonneg (hq1 _ hφ) (hq1 _ (hD _ hm))) (hq _ (hPD _ hm)))
  exact (le_add_of_nonneg_right h2).trans e2.ge

end Positive

/-- The operators of a table with rows 1, …, J.  Row j ends a run if sw j holds.  The last
row carries the operator P₀ in place of the coupling to the right: P₀ = 0 for a complete
table, and 0 ≤ P₀ ≤ D for a truncated one. -/
structure Rows (E : Type*) [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E] (J : ℕ) where
  s : ℕ → E →L[ℝ] E
  V : ℕ → E →L[ℝ] E
  q : ℕ → E →L[ℝ] E
  P₀ : E →L[ℝ] E
  sw : ℕ → Prop
  s_pos : ∀ j, Pos (s j)
  V_pos : ∀ j, Pos (V j)
  s_norm : ∀ j, ‖s j‖ ≤ 1 / 2
  V_norm : ∀ j, ‖V j‖ ≤ 1
  q_pos : ∀ j, Pos (q j)
  q_le : ∀ j, 1 ≤ j → j < J → Pos (1 - q j)
  step : ∀ j, 1 ≤ j → j < J → V j = s j + s (j+1) * V (j+1) * V j
  P₀_pos : Pos P₀
  P₀_norm : ‖q J * P₀‖ ≤ 1 / 2
  last : Pos (V J - geo (q J * P₀) * q J * s J)

namespace Rows
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] {J : ℕ} (R : Rows E J)

/-- D_j = s_{j+1} V_{j+1}. -/
def D (j : ℕ) : E →L[ℝ] E := R.s (j+1) * R.V (j+1)

theorem D_pos (j : ℕ) : Pos (R.D j) := (R.s_pos _).mul (R.V_pos _)

theorem D_norm (j : ℕ) : ‖R.D j‖ ≤ 1 / 2 := by
  refine (norm_mul_le _ _).trans ?_
  calc _ ≤ 1 / 2 * 1 := mul_le_mul (R.s_norm _) (R.V_norm _) (norm_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- The effective diagonal operator of row j after the elimination of k rows to its right. -/
def P : ℕ → ℕ → E →L[ℝ] E
  | 0, _ => R.P₀
  | k+1, j =>
    let W := geo (R.q (j+1) * P k (j+1)) * R.q (j+1) * R.s (j+1)
    if R.sw j then R.D j - R.s (j+1) * W else R.s (j+1) * W

/-- The response H_j = W H_{j-1}. -/
def W (k j : ℕ) : E →L[ℝ] E := geo (R.q j * R.P k j) * R.q j * R.s j

theorem P_succ (k j : ℕ) : R.P (k+1) j =
    if R.sw j then R.D j - R.s (j+1) * R.W k (j+1) else R.s (j+1) * R.W k (j+1) := rfl

theorem q_norm {j : ℕ} (h1 : 1 ≤ j) (h : j < J) : ‖R.q j‖ ≤ 1 :=
  (R.q_pos j).opNorm_le_one (R.q_le j h1 h)

/-- The invariants of the elimination. -/
theorem invariants : ∀ k j, 1 ≤ j → j + k = J →
    Pos (R.P k j) ∧ ‖R.q j * R.P k j‖ ≤ 1 / 2 ∧ Pos (R.W k j) ∧ Pos (R.V j - R.W k j) ∧
      (j < J → Pos (R.D j - R.P k j)) := by
  intro k
  induction k with
  | zero =>
    intro j hj h
    obtain rfl : j = J := by omega
    refine ⟨R.P₀_pos, R.P₀_norm, ?_, R.last, fun h => absurd h (lt_irrefl _)⟩
    exact ((geo_pos ((R.q_pos j).mul R.P₀_pos) (R.P₀_norm.trans_lt (by norm_num))).mul
      (R.q_pos j)).mul (R.s_pos j)
  | succ k ih =>
    intro j hj h
    have hjJ : j < J := by omega
    obtain ⟨_, _, hW, hVW, _⟩ := ih (j+1) (by omega) (by omega)
    have hsW := (R.s_pos (j+1)).mul hW
    have hsVW := (R.s_pos (j+1)).mul hVW
    have hP : Pos (R.P (k+1) j) ∧ Pos (R.D j - R.P (k+1) j) := by
      rw [P_succ]
      split_ifs with hsw
      · refine ⟨?_, ?_⟩
        · rw [D, ← mul_sub]; exact hsVW
        · rw [sub_sub_cancel]; exact hsW
      · refine ⟨hsW, ?_⟩
        rw [D, ← mul_sub]; exact hsVW
    have hn : ‖R.q j * R.P (k+1) j‖ ≤ 1 / 2 := by
      refine (norm_mul_le _ _).trans ?_
      calc _ ≤ 1 * (1 / 2) := mul_le_mul (R.q_norm hj hjJ)
            ((hP.1.opNorm_le hP.2).trans (R.D_norm j)) (norm_nonneg _) zero_le_one
        _ = 1 / 2 := by norm_num
    have hr := row_response (R.q_pos j) (R.q_le j hj hjJ) hP.1 hP.2 (R.s_pos j) (R.V_pos j)
      (R.D_pos j) (hn.trans_lt (by norm_num)) (R.step j hj hjJ)
    exact ⟨hP.1, hn, hr.1, hr.2, fun _ => hP.2⟩

theorem norm_qP {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) : ‖R.q j * R.P k j‖ < 1 :=
  (R.invariants k j hj h).2.1.trans_lt (by norm_num)

theorem W_norm {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) : ‖R.W k j‖ ≤ 1 :=
  ((R.invariants k j hj h).2.2.1.opNorm_le (R.invariants k j hj h).2.2.2.1).trans (R.V_norm j)

/-- The coupling of row j to the rows j-1, j, j+1. -/
def cpl (H : ℕ → E) (j : ℕ) : E :=
  R.s j (H (j-1)) + if j = J then R.P₀ (H j) else
    if R.sw j then R.D j (H j) - R.s (j+1) (H (j+1)) else R.s (j+1) (H (j+1))

/-- The contribution of the inhomogeneous terms in the rows j, …, J. -/
def G (g : ℕ → E) : ℕ → ℕ → E
  | 0, j => geo (R.q j * R.P 0 j) (g j)
  | k+1, j => geo (R.q j * R.P (k+1) j)
      (g j + R.q j (if R.sw j then - R.s (j+1) (G g k (j+1)) else R.s (j+1) (G g k (j+1))))

/-- A row equation in terms of the effective operator. -/
theorem cpl_eq {H g : ℕ → E} {k j : ℕ} (hjJ : j < J)
    (h : H (j+1) = R.W k (j+1) (H j) + R.G g k (j+1)) :
    R.cpl H j = R.s j (H (j-1)) + (R.P (k+1) j (H j) +
      if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1))) := by
  rw [cpl, ite_eq_right hjJ.ne, P_succ, h]
  congr 1
  split_ifs
  · rw [map_add]
    change _ = R.D j (H j) - R.s (j+1) (R.W k (j+1) (H j)) + _
    abel
  · rw [map_add]
    rfl

/-- Every solution of the rows j, …, J is the response to H_{j-1} plus the contribution
of the inhomogeneous terms. -/
theorem reduce {H g : ℕ → E} : ∀ k j, 1 ≤ j → j + k = J →
    (∀ i, j ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i)) →
    H j = R.W k j (H (j-1)) + R.G g k j := by
  intro k
  induction k with
  | zero =>
    intro j hj h he
    obtain rfl : j = J := by omega
    have h1 := he j le_rfl le_rfl
    rw [cpl, ite_eq_left rfl, map_add, ← add_assoc] at h1
    have h2 := eq_geo (R.norm_qP (k := 0) hj h) h1
    rw [map_add] at h2
    rw [h2, add_comm]
    rfl
  | succ k ih =>
    intro j hj h he
    have h0 := ih (j+1) (by omega) (by omega) fun i hi => he i (by omega)
    rw [Nat.add_sub_cancel] at h0
    have h1 := he j le_rfl (by omega)
    rw [R.cpl_eq (by omega) h0, map_add, map_add] at h1
    have h2 : H j = (R.q j (R.s j (H (j-1))) + (g j + R.q j
        (if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1))))) +
        (R.q j * R.P (k+1) j) (H j) := by
      refine h1.trans ?_
      change _ = _ + R.q j (R.P (k+1) j (H j))
      abel
    have h3 := eq_geo (R.norm_qP (k := k+1) hj h) h2
    rw [map_add] at h3
    exact h3

theorem G_norm {g : ℕ → E} {B : ℝ} (hg : ∀ i, 1 ≤ i → i ≤ J → ‖g i‖ ≤ B) (hB : 0 ≤ B) :
    ∀ k j, 1 ≤ j → j + k = J → ‖R.G g k j‖ ≤ 2 * (k+1) * B := by
  intro k
  induction k with
  | zero =>
    intro j hj h
    have h1 := geo_apply_norm (R.invariants 0 j hj h).2.1 (g j)
    have h2 := hg j hj (by omega)
    push_cast
    change ‖geo (R.q j * R.P 0 j) (g j)‖ ≤ _
    linarith
  | succ k ih =>
    intro j hj h
    have h0 := ih (j+1) (by omega) (by omega)
    have h1 := hg j hj (by omega)
    have h2 : ‖R.q j (if R.sw j then - R.s (j+1) (R.G g k (j+1))
        else R.s (j+1) (R.G g k (j+1)))‖ ≤ (k+1) * B := by
      have h3 : ‖(if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1)))‖ =
          ‖R.s (j+1) (R.G g k (j+1))‖ := by split_ifs <;> simp
      refine ((R.q j).le_opNorm _).trans ?_
      rw [h3]
      calc _ ≤ 1 * (1 / 2 * (2 * (k+1) * B)) :=
            mul_le_mul (R.q_norm hj (by omega)) (((R.s (j+1)).le_opNorm _).trans
              (mul_le_mul (R.s_norm _) h0 (norm_nonneg _) (by norm_num))) (norm_nonneg _) zero_le_one
        _ = (k+1) * B := by ring
    refine (geo_apply_norm (R.invariants (k+1) j hj h).2.1 _).trans ?_
    have h4 := norm_add_le (g j) (R.q j (if R.sw j then - R.s (j+1) (R.G g k (j+1))
      else R.s (j+1) (R.G g k (j+1))))
    push_cast
    linarith

theorem cpl_congr {H H' : ℕ → E} {j : ℕ} (h0 : H (j-1) = H' (j-1)) (h1 : H j = H' j)
    (h2 : j ≠ J → H (j+1) = H' (j+1)) : R.cpl H j = R.cpl H' j := by
  unfold cpl
  rw [h0, h1]
  split_ifs with a b
  · rfl
  · rw [h2 a]
  · rw [h2 a]

/-- Solution of the rows j, …, J for a prescribed H_{j-1}. -/
theorem exists_from (g : ℕ → E) : ∀ k j, 1 ≤ j → j + k = J → ∀ x : E,
    ∃ H : ℕ → E, H (j-1) = x ∧ ∀ i, j ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i) := by
  intro k
  induction k with
  | zero =>
    intro j hj h x
    obtain rfl : j = J := by omega
    set y := R.W 0 j x + R.G g 0 j with hy
    refine ⟨fun i => if i = j then y else x, by simp [show j - 1 ≠ j by omega], fun i h1 h2 => ?_⟩
    obtain rfl : i = j := by omega
    have e1 : y = geo (R.q i * R.P 0 i) (R.q i (R.s i x) + g i) := by rw [map_add]; rfl
    have e2 := geo_eq (R.norm_qP (k := 0) hj h) (R.q i (R.s i x) + g i)
    rw [← e1] at e2
    simp only [cpl, ite_true, ite_eq_right (show i - 1 ≠ i by omega), map_add]
    rw [e2, ← e2]
    change _ = g i + (R.q i (R.s i x) + R.q i (R.P₀ y))
    rw [← add_assoc, add_comm (g i)]
    exact e2
  | succ k ih =>
    intro j hj h x
    set y := R.W (k+1) j x + R.G g (k+1) j with hy
    obtain ⟨H', h1, h2⟩ := ih (j+1) (by omega) (by omega) y
    rw [Nat.add_sub_cancel] at h1
    have h3 := R.reduce k (j+1) (by omega) (by omega) h2
    rw [Nat.add_sub_cancel] at h3
    refine ⟨fun i => if i = j - 1 then x else H' i, ite_eq_left rfl, fun i hi hiJ => ?_⟩
    rcases hi.eq_or_lt with rfl | hlt
    · have e1 : y = geo (R.q j * R.P (k+1) j) ((g j + R.q j (if R.sw j then
          - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1)))) + R.q j (R.s j x)) := by
        rw [map_add, hy, add_comm]; rfl
      have e2 := geo_eq (R.norm_qP (k := k+1) hj h) ((g j + R.q j (if R.sw j then
          - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1)))) + R.q j (R.s j x))
      rw [← e1] at e2
      have h5 : (fun i => if i = j - 1 then x else H' i) (j+1) =
          R.W k (j+1) ((fun i => if i = j - 1 then x else H' i) j) + R.G g k (j+1) := by
        simp only [ite_eq_right (show j + 1 ≠ j - 1 by omega), ite_eq_right (show j ≠ j - 1 by omega)]
        exact h3
      rw [R.cpl_eq (by omega) h5]
      simp only [ite_eq_right (show j ≠ j - 1 by omega), ite_true]
      rw [h1, map_add, map_add]
      refine e2.trans ?_
      change _ + R.q j (R.P (k+1) j y) = _
      abel
    · have e : R.cpl (fun i => if i = j - 1 then x else H' i) i = R.cpl H' i :=
        R.cpl_congr (ite_eq_right (by omega)) (ite_eq_right (by omega))
          fun _ => ite_eq_right (by omega)
      simp only [ite_eq_right (show i ≠ j - 1 by omega)]
      rw [e]
      exact h2 i hlt hiJ

/-- The density equation has a solution for every inhomogeneous term. -/
theorem exists_solution (hJ : 1 ≤ J) (g : ℕ → E) :
    ∃ H : ℕ → E, H 0 = 0 ∧ ∀ i, 1 ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i) :=
  R.exists_from g (J-1) 1 le_rfl (by omega) 0

/-- A bound that depends only on the number of rows. -/
theorem solution_norm {H g : ℕ → E} {B : ℝ} (h0 : H 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i))
    (hg : ∀ i, 1 ≤ i → i ≤ J → ‖g i‖ ≤ B) (hB : 0 ≤ B) :
    ∀ i, i ≤ J → ‖H i‖ ≤ i * (2 * J * B) := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; simp
  | succ i ih =>
    intro hi
    have h1 := R.reduce (J - (i+1)) (i+1) (by omega) (by omega) fun k hk => h k (by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 := R.G_norm hg hB (J - (i+1)) (i+1) (by omega) (by omega)
    have h3 : ((J - (i+1) : ℕ) : ℝ) + 1 ≤ J := by
      have : J - (i+1) + 1 ≤ J := by omega
      exact_mod_cast this
    have h4 : ‖R.W (J - (i+1)) (i+1) (H i)‖ ≤ ‖H i‖ := by
      refine ((R.W _ _).le_opNorm _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (R.W_norm (by omega) (by omega))
    have h5 : 2 * (((J - (i+1) : ℕ) : ℝ) + 1) * B ≤ 2 * J * B := by gcongr
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have := ih (by omega)
    push_cast
    linarith

theorem cpl_sub (H H' : ℕ → E) (j : ℕ) :
    R.cpl (fun i => H i - H' i) j = R.cpl H j - R.cpl H' j := by
  unfold cpl
  split_ifs <;> simp only [map_sub] <;> abel

/-- Uniqueness. -/
theorem solution_unique {H H' g : ℕ → E} (h0 : H 0 = 0) (h0' : H' 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i))
    (h' : ∀ i, 1 ≤ i → i ≤ J → H' i = g i + R.q i (R.cpl H' i)) {i : ℕ} (hi : i ≤ J) :
    H i = H' i := by
  have h1 := R.solution_norm (H := fun i => H i - H' i) (g := fun _ => 0) (B := 0)
    (by simp [h0, h0']) (fun i a b => by
      rw [cpl_sub, map_sub, zero_add]
      nth_rewrite 1 [h i a b, h' i a b]
      abel) (fun i _ _ => by simp) le_rfl i hi
  simp only [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- No contribution when the inhomogeneous terms to the right vanish. -/
theorem G_eq_zero {g : ℕ → E} : ∀ k j, (∀ i, j ≤ i → g i = 0) → R.G g k j = 0 := by
  intro k
  induction k with
  | zero => intro j h; change geo _ (g j) = 0; rw [h j le_rfl, map_zero]
  | succ k ih =>
    intro j h
    have h1 := ih (j+1) fun i hi => h i (by omega)
    change geo _ (g j + R.q j _) = 0
    rw [h1, h j le_rfl]
    simp

/-! ### Positivity and the majorant -/

/-- The majorant M, V₂ M, V₃ V₂ M, … -/
def maj (M : E) : ℕ → E
  | 0 => 0
  | 1 => M
  | n+2 => R.V (n+2) (maj M (n+1))

theorem maj_nonneg {M : E} (hM : 0 ≤ M) : ∀ n, 0 ≤ R.maj M n
  | 0 => le_rfl
  | 1 => hM
  | n+2 => R.V_pos (n+2) _ (maj_nonneg hM (n+1))

/-- The input φ in the first row only. -/
def inp (φ : E) (i : ℕ) : E := if i = 1 then φ else 0

variable {H : ℕ → E} {φ M : E}

/-- The holes are positive and lie below the majorant. -/
theorem holes_bound (hJ : 1 ≤ J) (h0 : H 0 = 0) (hφ : 0 ≤ φ) (hM : 0 ≤ M)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = R.q i (inp φ i + R.cpl H i))
    (hM1 : 1 < J → M = φ + R.D 1 M) (hMJ : J = 1 → geo (R.q 1 * R.P₀) (R.q 1 φ) ≤ M) :
    ∀ i, i ≤ J → 0 ≤ H i ∧ H i ≤ R.maj M i := by
  have h' : ∀ i, 1 ≤ i → i ≤ J → H i = R.q i (inp φ i) + R.q i (R.cpl H i) := fun i a b => by
    rw [← map_add]; exact h i a b
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact ⟨le_rfl, le_rfl⟩
  | succ i ih =>
    intro hi
    have h1 := R.reduce (g := fun i => R.q i (inp φ i)) (J - (i+1)) (i+1) (by omega) (by omega)
      fun k hk => h' k (by omega)
    rw [Nat.add_sub_cancel] at h1
    have hW := (R.invariants (J - (i+1)) (i+1) (by omega) (by omega))
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0, map_zero] at h1
      rw [h1.trans (zero_add _)]
      rcases hJ.eq_or_lt with rfl | hlt
      · refine ⟨?_, hMJ rfl⟩
        exact geo_pos ((R.q_pos 1).mul R.P₀_pos) (R.P₀_norm.trans_lt (by norm_num)) _
          (R.q_pos 1 _ hφ)
      · have hG : R.G (fun i => R.q i (inp φ i)) (J - (0+1)) (0+1) =
            geo (R.q 1 * R.P (J - (0+1)) 1) (R.q 1 φ) := by
          obtain ⟨k, hk⟩ : ∃ k, J - (0+1) = k + 1 := ⟨J - 2, by omega⟩
          rw [hk]
          have h2 : R.G (fun i => R.q i (inp φ i)) k (0+1+1) = 0 := R.G_eq_zero _ _ fun i hi => by
            change R.q i (inp φ i) = 0
            rw [inp, ite_eq_right (by omega), map_zero]
          change geo _ (R.q 1 (inp φ 1) + R.q 1 _) = _
          rw [h2]
          simp [inp]
        have hG' : R.G (fun i => R.q i (inp φ i)) (J - (0+1)) (0+1) =
            geo (R.q 1 * R.P (J - (0+1)) (0+1)) (R.q 1 φ) := hG
        rw [hG']
        exact row_first (R.q_pos 1) (R.q_le 1 le_rfl hlt) hW.1 (hW.2.2.2.2 hlt) (R.D_pos 1) hφ hM
          (hW.2.1.trans_lt (by norm_num)) (hM1 hlt)
    · have hG : R.G (fun i => R.q i (inp φ i)) (J - (i+1)) (i+1) = 0 :=
        R.G_eq_zero _ _ fun k hk => by
          change R.q k (inp φ k) = 0
          rw [inp, ite_eq_right (by omega), map_zero]
      rw [hG, add_zero] at h1
      obtain ⟨h2, h3⟩ := ih (by omega)
      rw [h1]
      refine ⟨hW.2.2.1 _ h2, ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      change _ ≤ R.V (m+2) (R.maj M (m+1))
      exact (Pos.apply_le hW.2.2.2.1 h2).trans ((R.V_pos (m+2)).mono h3)

/-- Bounds for the total densities T_j = φ δ_{j1} + (coupling)_j. -/
theorem total_bound (hJ : 1 ≤ J) (h0 : H 0 = 0) (hφ : 0 ≤ φ) (hM : 0 ≤ M)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = R.q i (inp φ i + R.cpl H i))
    (hM1 : 1 < J → M = φ + R.D 1 M) (hMJ : J = 1 → geo (R.q 1 * R.P₀) (R.q 1 φ) ≤ M)
    (hT1 : J = 1 → ∀ f, 0 ≤ f → f ≤ M → φ + R.P₀ f ≤ M)
    (hTJ : ∀ y f, 0 ≤ y → 0 ≤ f → f ≤ R.V J y → R.s J y + R.P₀ f ≤ R.V J y) :
    ∀ i, 1 ≤ i → i ≤ J → inp φ i + R.s i (H (i-1)) ≤ inp φ i + R.cpl H i ∧
      inp φ i + R.cpl H i ≤ R.maj M i := by
  have hb := R.holes_bound hJ h0 hφ hM h hM1 hMJ
  have h' : ∀ i, 1 ≤ i → i ≤ J → H i = R.q i (inp φ i) + R.q i (R.cpl H i) := fun i a b => by
    rw [← map_add]; exact h i a b
  intro i hi hiJ
  -- the coupling through the effective operator
  obtain ⟨P, hP, hPD, hc⟩ : ∃ P : E →L[ℝ] E, Pos P ∧ (i < J → Pos (R.D i - P)) ∧
      R.cpl H i = R.s i (H (i-1)) + P (H i) ∧ (i = J → P = R.P₀) := by
    rcases hiJ.eq_or_lt with rfl | hlt
    · exact ⟨R.P₀, R.P₀_pos, fun h => absurd h (lt_irrefl _), by rw [cpl, ite_eq_left rfl],
        fun _ => rfl⟩
    · obtain ⟨k, hk⟩ : ∃ k, i + (k+1) = J := ⟨J - i - 1, by omega⟩
      have h1 := R.reduce (g := fun i => R.q i (inp φ i)) k (i+1) (by omega) (by omega)
        fun k hk => h' k (by omega)
      rw [Nat.add_sub_cancel] at h1
      have hG : R.G (fun i => R.q i (inp φ i)) k (i+1) = 0 := R.G_eq_zero _ _ fun k hk => by
        change R.q k (inp φ k) = 0
        rw [inp, ite_eq_right (by omega), map_zero]
      have hv := R.invariants (k+1) i hi hk
      refine ⟨R.P (k+1) i, hv.1, hv.2.2.2.2, ?_, fun h => absurd h hlt.ne⟩
      rw [R.cpl_eq hlt h1, hG]
      simp
  obtain ⟨hc, hPJ⟩ := hc
  have hHi := hb i hiJ
  have hHp := hb (i-1) (by omega)
  have hsH := (R.s_pos i).mono hHp.2
  rw [hc]
  refine ⟨add_le_add_right (le_add_of_nonneg_right (hP _ hHi.1)) _, ?_⟩
  rcases hi.eq_or_lt with rfl | hi1
  · have e0 : R.s 1 (H (1-1)) = 0 := by
      rw [Nat.sub_self, h0, map_zero]
    rw [e0, zero_add]
    change φ + P (H 1) ≤ M
    rcases hJ.eq_or_lt with rfl | hlt
    · rw [hPJ rfl]; exact hT1 rfl _ hHi.1 hHi.2
    · calc φ + P (H 1) ≤ φ + R.D 1 M := by
            refine add_le_add_right ?_ _
            exact (Pos.apply_le (hPD hlt) hHi.1).trans ((R.D_pos 1).mono hHi.2)
        _ = M := (hM1 hlt).symm
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have e0 : (inp φ (m+2) : E) = 0 := ite_eq_right (by omega)
    rw [e0, zero_add]
    have hy : 0 ≤ R.maj M (m+1) := R.maj_nonneg hM _
    change R.s (m+2) (H (m+1)) + P (H (m+2)) ≤ R.V (m+2) (R.maj M (m+1))
    refine (add_le_add_left hsH _).trans ?_
    change R.s (m+2) (R.maj M (m+1)) + P (H (m+2)) ≤ _
    rcases hiJ.eq_or_lt with heq | hlt
    · rw [hPJ heq]
      subst heq
      exact hTJ _ _ hy hHi.1 hHi.2
    · refine (add_le_add_right ((Pos.apply_le (hPD hlt) hHi.1).trans
        ((R.D_pos _).mono hHi.2)) _).trans (le_of_eq ?_)
      exact (congrArg (fun B : E →L[ℝ] E => B (R.maj M (m+1))) (R.step (m+2) (by omega) hlt)).symm

end Rows

#print axioms Rows.total_bound
#print axioms Rows.exists_solution
#print axioms Rows.solution_unique
end XXZ.AnnalsGibbs.TBA
end
