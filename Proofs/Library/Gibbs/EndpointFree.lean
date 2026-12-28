import AnnalsGibbs.EndpointCut

/-! For each length take the maximum over both orders, each adjoint
and both quotient coordinates. Adapt ProductFree and ProductResult,
using the same state comparisons Cut, Middle and Refresh. The size of
the sum at a cut is now the dimension of the scalar quotient.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Filter Finset Real
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {M n d : ℕ} {η v : ℂ} {S : State} {R : Replaced} {H C B γ : ℝ}
  {e : ℕ → ℕ → ℝ}

abbrev Labels (M : ℕ) := Bool × Bool × Coord (M+1) × Coord (M+1)

def offDiagonal (M : ℕ) : Coord (M+1) :=
  ⟨(0,(0 : Fin (M+1)).succ), fun h => Fin.succ_ne_zero _ (Prod.mk.inj h).2⟩

theorem labels_nonempty (M : ℕ) : (univ : Finset (Labels M)).Nonempty :=
  ⟨(false,false,offDiagonal M,offDiagonal M),mem_univ _⟩

def peak (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) :=
  univ.sup' (labels_nonempty M) (fun z : Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2))

theorem below (S : State) (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) :
    weighted (S n) (W M η v r adj n i j) ≤ peak S M η v n :=
  le_sup' (f:=fun z : Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2)) (mem_univ (r,adj,i,j))

theorem peak_nonneg (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) : 0 ≤ peak S M η v n :=
  (weighted_nonneg _ _).trans
    (below S M η v false false n (offDiagonal M) (offDiagonal M))

def size (M : ℕ) := (Fintype.card (Coord (M+1)):ℝ)^2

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

def Bounded (M : ℕ) (η v : ℂ) (H : ℝ) : Prop :=
  ∀ (r adj : Bool) (n : ℕ) (i j : Coord (M+1)), ‖W M η v r adj n i j‖ ≤ H

/-- Splitting twice keeps only a normalized trace on the replaced interval.
The two exterior intervals contribute the two factors of H². -/
theorem middle_bound (hm : Middle R) (ho : Bounded M η v H)
    (hs : ∀ (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)), meanSq (entry (M+1) η v p i j) ≤ B)
    (r adj : Bool) (i j : Coord (M+1)) (l k : ℕ) :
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

#print axioms labels_nonempty
#print axioms below
#print axioms peak_nonneg
#print axioms peak_cut
#print axioms middle_bound
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
