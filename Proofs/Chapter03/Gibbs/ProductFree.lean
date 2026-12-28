import AnnalsGibbs.ProductCut
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Section 3, Lemma 3.1. The comparison at a cut and the averaged
replacement of an interval concern the state alone. We keep those
inputs explicit and independent of the choice of the auxiliary matrices.
The bound on the operator norms is a separate input.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset Real
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin.Pass Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 950000

abbrev State := ∀ n : ℕ, Physical n
abbrev Replaced := ∀ (_ : Bool) (l d k : ℕ), Physical (l+d+k)
abbrev Labels (M : ℕ) := Bool × Bool × Index M × Index M

variable {M n d : ℕ} {η v : ℂ} {S : State} {R : Replaced} {H C B γ : ℝ}
  {e : ℕ → ℕ → ℝ} {b : Bool} {a x t : ℝ}

def peak (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) :=
  univ.sup' univ_nonempty (fun z : Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2))

theorem below (S : State) (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Index M) :
    weighted (S n) (W M η v r adj n i j) ≤ peak S M η v n :=
  le_sup' (f:=fun z : Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2)) (mem_univ (r,adj,i,j))

theorem peak_nonneg (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) : 0 ≤ peak S M η v n :=
  (weighted_nonneg _ _).trans (below S M η v false false n (0,0) (0,0))

def Cut (S : State) (C : ℝ) : Prop :=
  ∀ (r : Bool) (n d : ℕ) (A : Physical n) (B : Physical d),
    weighted (S (n+d)) (join r A B) ≤ C * weighted (S n) A * weighted (S d) B

def size (M : ℕ) := (Fintype.card (Index M):ℝ)^2

theorem peak_cut (hc : 0 < C) (hcut : Cut S C) (M : ℕ) (η v : ℂ) (n d : ℕ) :
    peak S M η v (n+d) ≤ size M * C * peak S M η v n * peak S M η v d := by
  rw [peak, sup'_le_iff]
  rintro ⟨r,adj,i,j⟩ _
  rw [split,mul_assoc (size M * C),mul_assoc (size M),← mul_assoc C]
  apply weighted_sum
  intro k
  refine (hcut r n d _ _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (below S M η v r adj n k j) hc.le)
    (below S M η v r adj d i k) (weighted_nonneg _ _)
    (mul_nonneg hc.le (peak_nonneg _ _ _ _ _))

/-- On a tensor product, the replaced interval carries the normalized
trace. Its two exterior factors enter only through operator norms. -/
def Middle (R : Replaced) : Prop :=
  ∀ (r : Bool) (l d k : ℕ) (A : Physical l) (B : Physical d) (D : Physical k),
    weighted (R r l d k) (join r (join r A B) D) ≤ ‖A‖^2 * meanSq B * ‖D‖^2

/-- Consequence of the trace norm comparison for an arbitrary observable.
Here R r l d k represents the square root of the replaced density matrix.
For each fixed d the comparison error e d n will tend to zero. -/
def Refresh (S : State) (R : Replaced) (e : ℕ → ℕ → ℝ) : Prop :=
  ∀ (r : Bool) (A : ∀ n, Physical n) (d : ℕ), 0 < d → ∀ B : ℝ,
    (∀ l k, weighted (R r l d k) (A (l+d+k)) ≤ B) →
    ∀ n ≥ d, weighted (S n) (A n) ≤ e d n * ‖A n‖^2 + B

def Bounded (M : ℕ) (η v : ℂ) (H : ℝ) : Prop :=
  ∀ (r adj : Bool) (n : ℕ) (i j : Index M), ‖W M η v r adj n i j‖ ≤ H

theorem join_sum (r : Bool) {ι : Type} [Fintype ι] (A : ι → Physical n) (B : Physical d) :
    join r (∑ i, A i) B = ∑ i, join r (A i) B := by
  ext x y
  simp only [join, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

theorem middle_bound (hm : Middle R) (ho : Bounded M η v H)
    (hs : ∀ (p : Equiv.Perm (Fin d)) (i j : Index M), meanSq (entry M η v p i j) ≤ B)
    (r adj : Bool) (i j : Index M) (l k : ℕ) :
    weighted (R r l d k) (W M η v r adj (l+d+k) i j) ≤
      size M * (size M * (H^2 * B * H^2)) := by
  rw [split]
  apply weighted_sum
  intro u
  rw [split M η v r adj l d,join_sum]
  apply weighted_sum
  intro w
  refine (hm r l d k _ _ _).trans ?_
  have hmiddle : meanSq (W M η v r adj d u w) ≤ B := by
    cases adj
    · exact hs _ _ _
    simp only [W,ite_true,meanSq_adjoint]
    exact hs _ _ _
  have hz : 0 ≤ meanSq (W M η v r adj d u w) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ho r adj l w j) 2)
    hmiddle hz (sq_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) (ho r adj k i u) 2)
    (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hz.trans hmiddle))

#print axioms below
#print axioms peak_nonneg
#print axioms peak_cut
#print axioms join_sum
#print axioms middle_bound
end XXZ.AnnalsGibbs.Product
end
