import StringsIX.MuIXFast

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

/-- Until the nearer end is reached grow symmetrically. Then keep
that distance j fixed, adding sites at the farther end. -/
def offset (e : Bool) (j l : ℕ) :=
  if e then min j (l/2) else l - min j (l/2)

theorem offset_le (e : Bool) (j l : ℕ) : offset e j l ≤ l := by
  unfold offset
  split <;> omega

theorem offset_step (e : Bool) (j l : ℕ) :
    let i := offset e j l
    let i' := offset e j (l+1)
    (i' = i+1 ∧ l/2 ≤ i) ∨ (i' = i ∧ l/2 ≤ l-i) := by
  unfold offset
  cases e <;> simp only [Bool.false_eq_true,if_true,if_false] <;> omega

def side (U : (k : ℕ) → Physical (k+1)) (k : ℕ) (e : Bool) (j : ℕ) : ChainOp := fun n =>
  if h : k < n then translates false U n k ⟨offset e j (n-k-1),
    by have := offset_le e j (n-k-1); omega⟩ else 0

theorem side_place (h : k < n) (H : Product.State) (e : Bool) (j : ℕ) :
    mean (H n) (side U k e j n) =
      window H false (U k) (offset e j (n-k-1)) (n-(offset e j (n-k-1)+k+1)) := by
  rw [side,dite_eq_left h]
  exact (placed H false (U k) (insert_length false (k:=k) (n:=n)
    ⟨offset e j (n-k-1),by have := offset_le e j (n-k-1); omega⟩)).1

theorem side_return (h : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (k n : ℕ) (e : Bool) (j : ℕ) :
    freeNorm (root (freeExponent b z Δ)) (side U k e j n) ≤ B*Real.exp (-δ*k) := by
  rcases lt_or_ge k n with hi|hi
  · rw [side,dite_eq_left hi]
    exact h.decay ..
  · rw [side,dite_eq_right (not_lt.mpr hi)]
    simpa [freeNorm,Product.weighted,square] using (mul_pos hB (Real.exp_pos (-δ*k))).le

theorem side_center (U : (k : ℕ) → Physical (k+1)) (k : ℕ) (e : Bool) (j : ℕ) :
    side U k e j (j+(k+1)+j) = middle U k (j+(k+1)+j) := by
  have he : offset e j (j+(k+1)+j-k-1) = (j+(k+1)+j-k-1)/2 := by
    unfold offset
    split <;> omega
  rw [side,middle,dite_eq_left (by omega),dite_eq_left (by omega)]
  congr 2

#print axioms offset_step
#print axioms side_place
#print axioms side_center
end XXZ.StringsIX.TraceLimit
end
