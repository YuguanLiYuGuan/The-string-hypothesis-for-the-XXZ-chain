import StringsIX.ClusterIXInitial

/-! Identify the bulk expectation without either free-end vector or
the auxiliary coordinate used at the first site. This separates the
observable in the infinite chain from the finite-volume boundary
normalization. -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F : Transfer E} {U : Flow E G} {L : Start U}

theorem Perron.evaluate (h : Perron F) (A : E →L[ℂ] E) :
    expectation F A = h.u (A h.v) := by
  rw [expectation,div_eq_iff h.amplitude_ne]
  simp only [value,amplitude,h.projection,map_smul,smul_eq_mul]
  ring

theorem Start.block_first (L : Start U) (x y : Bits d) (v : E × ℂ) :
    (L.augment.block x y v).1 = U.block x y v.1 := by
  change U.res (L.augment.word x y (L.augment.inc v)).1 = _
  rw [L.word_first]
  rfl

theorem Start.operator_first (L : Start U) (X : Physical d) (v : E × ℂ) :
    (L.augment.operator X v).1 = U.operator X v.1 := by
  have hf (c : ℂ) (x : E × ℂ) : (c • x).1 = c • x.1 := rfl
  simp only [Flow.operator,assemble,_root_.sum_apply,_root_.smul_apply,Prod.fst_sum,
    hf,L.block_first]

theorem Start.expectation (L : Start U) (h : Perron F) (X : Physical d) :
    Cluster.expectation (initialTransfer F) (L.augment.operator X) = h.u (U.operator X h.v) := by
  rw [h.initial.evaluate]
  change h.u (L.augment.operator X (h.v,F.left h.v)).1 = _
  rw [L.operator_first]

variable [CompleteSpace E]

theorem single_estimates [Nontrivial E] (h : Gap F) :
    ∃ C γ : ℝ, Estimates F C γ := by
  have hv : Family (fun _ : Unit => F) :=
    ⟨continuous_const,continuous_const,continuous_const,continuous_const,fun _ => h⟩
  obtain ⟨M,γ,_,_,he⟩ := hv.approximation
  obtain ⟨B,_,hb⟩ := estimate (L:=1) (he ())
  exact ⟨B,γ,hb⟩

theorem FreeEntries.bulk (A : FreeEntries H F L) (h : Perron F)
    (hH : ∀ n, IsSelfAdjoint (H n)) (r : Bool)
    {X : (k : ℕ) → Physical (k+1)} (hX : ∀ k, Preserves (X k)) :
    bulkMean H (translates r X) = fun k => h.u (U.operator (X k) h.v) := by
  obtain ⟨C,γ,he⟩ := single_estimates h.initial.gap
  obtain ⟨D,hd,hs,hr⟩ := L.augment.bound
  let ht := (A.entries.units r hH hd hs hr).full hd
  have hh := ht.bulk hH he (by positivity) hX
  refine hh.trans (funext fun k => ?_)
  exact L.expectation h (X k)

theorem FreeEntries.limit (A : FreeEntries H F L) (h : Perron F)
    (hH : ∀ n, IsSelfAdjoint (H n)) (r : Bool)
    {X : (k : ℕ) → Physical (k+1)} (hX : ∀ k, Preserves (X k)) (k : ℕ) :
    Tendsto (central H (translates r X) k) atTop (𝓝 (h.u (U.operator (X k) h.v))) := by
  obtain ⟨C,γ,he⟩ := single_estimates h.initial.gap
  obtain ⟨D,hd,hs,hr⟩ := L.augment.bound
  let B := (A.entries.units r hH hd hs hr).full hd
  have hb := B.one_point hH he (by positivity) hX
  have ht := central_tendsto he.pos (translates_inserted r X) hb k
  rw [← L.expectation h]
  exact ht

theorem FreeEntries.independent (A : FreeEntries H F L) (h : Perron F)
    (hH : ∀ n, IsSelfAdjoint (H n)) {X : (k : ℕ) → Physical (k+1)}
    (hX : ∀ k, Preserves (X k)) :
    bulkMean H (translates true X) = bulkMean H (translates false X) := by
  rw [A.bulk h hH true hX,A.bulk h hH false hX]

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.evaluate
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.block_first
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.operator_first
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.expectation
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.single_estimates
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.FreeEntries.bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.FreeEntries.limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.FreeEntries.independent
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
