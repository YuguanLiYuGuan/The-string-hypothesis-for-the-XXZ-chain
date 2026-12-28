import AnnalsGibbs.TailXXZ
import AnnalsGibbs.CovBond
import AnnalsGibbs.CovLocal
import AnnalsGibbs.BondEnds

/-! Apply the local covariance estimate to the XXZ truncations. Both
tensor orders are allowed, including intervals at the ends. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

/-- Truncated interval including the two extra sites of the boundary bonds. -/
def neighbourhood (n x d R : ℕ) :=
  (range n).filter fun p => x ≤ p+R+1 ∧ p ≤ x+d+R

def LocalObservable (r : Bool) (d R n : ℕ) (i : Site d n) (U : Physical n) : Prop :=
  let s := neighbourhood n (offset r i.val (n-(i.val+d))) d R
  (∀ p ∈ range n, p ∉ s → Away U p) ∧ Commute (∑ p ∈ s, Sz n p) U

variable (b z Δ : ℝ)

def short (r : Bool) (d R n : ℕ) (i : Site d n) : Physical n :=
  if h : i.val+d+(n-(i.val+d)) = n then
    h ▸ approxBlock b z Δ r i.val d (n-(i.val+d)) R
  else 0

theorem short_estimates (r : Bool) (d R n : ℕ) (hd : d ≤ n) (i : Site d n) :
    let Y := short b z Δ r d R n i
    let C := controlSize b z Δ d
    ‖Y‖ ≤ 1 + 2^d*(localSize C * localSize C) ∧
    ‖centred (freeExponent b z Δ) r d n i - Y‖ ≤ errorSize C d R ∧
    LocalObservable r d R n i Y := by
  dsimp only [short, LocalObservable, centred, interval]
  have hi : i.val+d+(n-(i.val+d)) = n := by omega
  rw [dite_eq_left hi, dite_eq_left hi]
  generalize hl : i.val = l at *
  generalize hk : n-(l+d) = k at *
  clear hl hk i hd
  subst n
  let Y := approxBlock b z Δ r l d k R
  let s := neighbourhood (l+d+k) (offset r l k) d R
  have ha : ∀ p ∈ range (l+d+k), p ∉ s → Away Y p := by
    intro p hp hn
    refine approxBlock_away b z Δ r l d k R ?_
    simp only [s,neighbourhood,mem_filter,hp,true_and] at hn
    omega
  have hm := totalSz_replacement r l d k
    (totalSz_cutAt b z Δ (l+d+k) 0 (indices (l+d+k)) (meeting (offset r l k) d) (R+1))
  have hx := approxBlock_bound b z Δ r l d k R
  refine ⟨hx.1,?_,ha,totalSz_local (s:=s) (filter_subset _ _) hm ha⟩
  rw [centred_eq r l d k (free_self b z Δ (l+d+k))]
  exact hx.2

/-- Only the usual finite-support estimate on each fixed neighbourhood
is used. No uniformity in the width or a bound for nonlocal insertions
is required. -/
def LocalCluster : Prop := ∀ r d, 0 < d → ∀ R,
  ExponentialCovariance (freeExponent b z Δ) d (LocalObservable r d R)

theorem xxz_clustering (h : LocalCluster b z Δ) (r : Bool) (d : ℕ) (hd : 0 < d) :
    Clustering (freeExponent b z Δ) r d := by
  let C := controlSize b z Δ d
  refine clustering_of_local (A:=short b z Δ r d) (Loc:=LocalObservable r d)
    (B:=1+2^d*(localSize C * localSize C)) (free_self b z Δ)
    (by unfold localSize majorant; positivity) ?_ ?_ ?_ (Eventually.of_forall (h r d hd))
  · exact Eventually.of_forall fun R => (eventually_ge_atTop d).mono fun n hn i =>
      (short_estimates b z Δ r d R n hn i).1
  · intro ε hε
    filter_upwards [(errorSize_zero C d).eventually_le_const hε] with R hR
    exact (eventually_ge_atTop d).mono fun n hn i =>
      (short_estimates b z Δ r d R n hn i).2.1.trans hR
  · exact Eventually.of_forall fun R => (eventually_ge_atTop d).mono fun n hn i =>
      (short_estimates b z Δ r d R n hn i).2.2

#print axioms short_estimates
#print axioms xxz_clustering
end XXZ.AnnalsGibbs.Gibbs.Bond
end
