import StringsIX.TrIXLinks
import StringsIX.CoreBulk
import StringsIX.OppMean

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


/-- Read the k+1 sites in the middle of an n-site open chain.
An absent word has zero trace contribution. -/
def middle (U : (k : ℕ) → Physical (k+1)) (k : ℕ) : ChainOp := fun n =>
  if h : k < n then translates false U n k ⟨(n-k-1)/2,by omega⟩ else 0

theorem middle_place (h : k < n) (H : Product.State) :
    mean (H n) (middle U k n) = window H false (U k) ((n-k-1)/2) (n-((n-k-1)/2+k+1)) ∧
    ‖middle U k n‖ = ‖U k‖ := by
  rw [middle,dite_eq_left h]
  exact placed H false (U k) (insert_length false (k:=k) (n:=n) ⟨(n-k-1)/2,by omega⟩)

theorem middle_short (h : n ≤ k) : middle U k n = 0 := by
  simp [middle,not_lt.mpr h]

theorem middle_return (h : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (k n : ℕ) :
    freeNorm (root (freeExponent b z Δ)) (middle U k n) ≤ B*Real.exp (-δ*k) := by
  rcases lt_or_ge k n with hi|hi
  · rw [middle,dite_eq_left hi]
    exact h.decay ..
  · rw [middle_short hi]
    simpa [freeNorm,Product.weighted,square] using (mul_pos hB (Real.exp_pos (-δ*k))).le

theorem middle_bound (h : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (k : ℕ) : ‖U k‖ ≤ B := by
  rw [← (middle_place (U:=U) (Nat.lt_succ_self k) (freeExponent b z Δ)).2,
    middle,dite_eq_left (Nat.lt_succ_self k)]
  exact h.bound ..

theorem middle_tendsto {H : Product.State}
    (h : Deletion H C γ) (hc : 0 ≤ C) (hg : 0 < γ) (k : ℕ) :
    Tendsto (fun n => mean (H n) (middle U k n)) atTop
      (𝓝 (bulkMean H (translates false U) k)) := by
  obtain ⟨a,ha⟩ := h.one hc hg false U
  rw [bulk_unique (half_pos hg) (translates_inserted false U) ha]
  have he := bulk_tendsto (half_pos hg) (translates_inserted false U) ha k
    (s:=fun n => n+(k+1)) (j:=fun n => ⟨n/2,by omega⟩) (fun m => by
      filter_upwards [eventually_ge_atTop (2*m)] with n hn
      omega)
  apply (tendsto_add_atTop_iff_nat (k+1)).mp
  exact he.congr fun n => by
    change mean _ _ = mean _ (middle U k (n+(k+1)))
    rw [middle,dite_eq_left (by omega)]
    congr 3
    omega

#print axioms middle_place
#print axioms middle_short
#print axioms middle_return
#print axioms middle_bound
#print axioms middle_tendsto
end XXZ.StringsIX.TraceLimit
end
