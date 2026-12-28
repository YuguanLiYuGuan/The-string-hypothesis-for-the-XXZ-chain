import StringsIX.ClusterIXDeletion
import StringsIX.VarIXUniform

/-! At fixed parameters combine finite-chain local indistinguishability
and uniform clustering. The limit is selected from actual central
insertions, so it agrees with any separately identified bulk mean.
Both published estimates are kept as explicit premises. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {A : Translates} {X : (k : ℕ) → Physical (k+1)} {z : ℕ → ℂ}
variable {b w Δ δ B J : ℝ}

def central (H : Product.State) (A : Translates) (k N : ℕ) :=
  mean (H (N+(k+1)+N)) (A (N+(k+1)+N) k ⟨N,by omega⟩)

def bulkMean (H : Product.State) (A : Translates) (k : ℕ) :=
  limUnder atTop (central H A k)

theorem norm_of_inserted {U : Physical (k+1)} {Y : Physical n} {i : ℕ}
    (h : Inserted k U i Y) : ‖Y‖ = ‖U‖ := by
  obtain ⟨r,l,t,e,_,hy⟩ := h
  subst n Y
  exact norm_insert r l t U

theorem bulk_tendsto (hg : 0 < γ)
    (ha : ∀ n k (i : Fin (n-k)), Inserted k (X k) i.val (A n k i))
    (h : OnePoint H A z C γ) (k : ℕ)
    {s : ℕ → ℕ} {j : ∀ N, Fin (s N-k)}
    (hpos : ∀ m, ∀ᶠ N in atTop, m ≤ (j N).val ∧ (j N).val + m < s N-k) :
    Tendsto (fun N => mean (H (s N)) (A (s N) k (j N))) atTop (𝓝 (z k)) := by
  have ht := exp_decay (C^(k+2) * ‖X k‖) hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hpos m] with N hn
  rw [dist_eq_norm]
  have hu := h _ k m (j N) hn.1 hn.2
  rw [norm_of_inserted (ha _ _ _)] at hu
  exact hu.trans_lt hm

theorem central_tendsto (hg : 0 < γ)
    (ha : ∀ n k (i : Fin (n-k)), Inserted k (X k) i.val (A n k i))
    (h : OnePoint H A z C γ) (k : ℕ) :
    Tendsto (central H A k) atTop (𝓝 (z k)) := by
  refine bulk_tendsto hg ha h k (s:=fun N => N+(k+1)+N)
    (j:=fun N => ⟨N,by omega⟩) ?_
  intro m
  filter_upwards [eventually_ge_atTop m] with N hN
  omega

theorem bulk_unique (hg : 0 < γ)
    (ha : ∀ n k (i : Fin (n-k)), Inserted k (X k) i.val (A n k i))
    (h : OnePoint H A z C γ) : bulkMean H A = z := by
  funext k
  exact (central_tendsto hg ha h k).limUnder_eq

theorem free_intervals (h₁ : LocalIndistinguishability) (h₂ : UniformClustering)
    (b w Δ : ℝ) :
    let H := freeExponent b w Δ
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
      (∀ r (X : (k : ℕ) → Physical (k+1)),
        OnePoint H (translates r X) (bulkMean H (translates r X)) C γ) ∧
      (∀ n, TwoPoint (H n) C γ) := by
  obtain ⟨C,γ,hc,hg,ho⟩ := free_one h₁ b w Δ
  obtain ⟨D,δ,hd,hm,ht⟩ := twoPoint_free h₂ b w Δ
  refine ⟨max C D,min γ δ,hc.trans (le_max_left _ _),lt_min hg hm,?_,?_⟩
  · intro r U
    obtain ⟨z,hz⟩ := ho r U
    rw [bulk_unique hg (translates_inserted r U) hz]
    exact hz.enlarge (zero_le_one.trans hc) (le_max_left _ _) (min_le_left _ _)
  exact fun n => (ht n).enlarge (zero_le_one.trans hd) (le_max_right _ _) (min_le_right _ _)

/-- No input about individual one-point limits or variance is required. -/
theorem fixed_variance (h₁ : LocalIndistinguishability) (h₂ : UniformClustering)
    (r : Bool) (hb : 0 ≤ B) (hd : 0 < δ)
    (hX : LocalReturns (freeExponent b w Δ) X B δ) :
    let H := freeExponent b w Δ
    let z := bulkMean H (translates r X)
    Summable z ∧ ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      let S := root H n
      let Y := pass r X z n
      weighted S Y ≤ D * n * (1+Real.log n)^4 ∧
      weighted S Yᴴ ≤ D * n * (1+Real.log n)^4 := by
  obtain ⟨C,γ,hc,hg,hu,_⟩ := free_intervals h₁ h₂ b w Δ
  exact xxz_fixed r h₂ hb hd hc hg hX (hu r X)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.norm_of_inserted
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.bulk_tendsto
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.central_tendsto
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.bulk_unique
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.free_intervals
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.fixed_variance
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
