import StringsIX.ClusterIXPublished

/-! At b = 0 the open Gibbs state is an exact product for any real
field. All finite-volume boundary and connected-correlation errors
vanish. This check uses no transfer representation and no external
clustering theorem. -/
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
variable (w Δ : ℝ)

theorem zero_split (r : Bool) (p q : ℕ) :
    freeExponent 0 w Δ (p+q) =
      splitExponent r (freeExponent 0 w Δ p) (freeExponent 0 w Δ q) := by
  rw [split_eq]
  simp [freeExponent,cutExponent,masked,Bond.pair]

theorem product_state (r : Bool) (p q : ℕ) :
    state (freeExponent 0 w Δ (p+q)) =
      join r (state (freeExponent 0 w Δ p)) (state (freeExponent 0 w Δ q)) := by
  rw [zero_split w Δ r,state,exp_split,join_normalized _ _ _ (free_self _ _ _ _).exp_nonneg]
  rfl

theorem product_mean (r : Bool) (X : Physical p) (Y : Physical q) :
    mean (freeExponent 0 w Δ (p+q)) (join r X Y) =
      mean (freeExponent 0 w Δ p) X * mean (freeExponent 0 w Δ q) Y := by
  rw [mean,product_state w Δ r,join_mul,trace_join]
  rfl

theorem product_identity (n : ℕ) : mean (freeExponent 0 w Δ n) 1 = 1 := by
  rw [mean,mul_one,mean_one (free_self _ _ _ _)]

theorem product_window (r : Bool) (p q : ℕ) (X : Physical d) :
    window (freeExponent 0 w Δ) r X p q = mean (freeExponent 0 w Δ d) X := by
  rw [window,insertAt,product_mean,product_mean,product_identity w Δ,
    product_identity w Δ,one_mul,mul_one]

theorem product_placed (X : Physical (k+1)) {i : ℕ}
    {Y : Physical n} (h : Inserted k X i Y) :
    mean (freeExponent 0 w Δ n) Y = mean (freeExponent 0 w Δ (k+1)) X := by
  obtain ⟨s,l,t,e,_,hy⟩ := h
  subst n Y
  exact product_window w Δ s l t X

theorem product_zero {X Y : Physical (p+q)} (hx : OnPrefix p X)
    (hy : OnSuffix p Y) :
    connected (freeExponent 0 w Δ (p+q)) X Y = 0 := by
  obtain ⟨d,he,U,hu⟩ := hx
  obtain ⟨e,hf,V,hv⟩ := hy
  have hd := Nat.add_left_cancel he
  have he' := Nat.add_left_cancel hf
  subst d e
  change X = join false U (1:Physical q) at hu
  change Y = join false (1:Physical p) V at hv
  subst X Y
  change mean _ ((join false U (1:Physical q))ᴴ * join false (1:Physical p) V) -
    mean _ (join false U (1:Physical q))ᴴ * mean _ (join false (1:Physical p) V) = 0
  rw [join_adjoint,conjTranspose_one,join_mul,one_mul,mul_one,
    product_mean,product_mean,product_mean,product_identity w Δ,
    product_identity w Δ,mul_one,one_mul,sub_self]

theorem disjoint_zero {X Y : Physical n} {x y u v : ℕ}
    (hx : ActsOn n x y X) (hy : ActsOn n u v Y) (hu : u < n) (hs : y < u) :
    connected (freeExponent 0 w Δ n) X Y = 0 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hu.le
  exact product_zero w Δ (prefix_of_acts hx hs (by omega))
    (suffix_of_acts hy le_rfl (by omega))

theorem product_two (n : ℕ) : TwoPoint (freeExponent 0 w Δ n) 1 1 := by
  intro k m i j X Y hx hy hs
  rcases hs with hs|hs
  · rw [disjoint_zero w Δ hx hy (by omega) (by omega),norm_zero]
    positivity
  rw [norm_connected_swap (free_self _ _ _ _),disjoint_zero w Δ hy hx
    (by omega) (by omega),norm_zero]
  positivity

theorem product_one (r : Bool) (X : (k : ℕ) → Physical (k+1)) :
    OnePoint (freeExponent 0 w Δ) (translates r X)
      (fun k => mean (freeExponent 0 w Δ (k+1)) (X k)) 1 1 := by
  intro n k m i _ _
  rw [product_placed w Δ (X k) (translates_inserted r X n k i),sub_self,norm_zero]
  positivity

theorem product_bulk (r : Bool) (X : (k : ℕ) → Physical (k+1)) :
    bulkMean (freeExponent 0 w Δ) (translates r X) =
      fun k => mean (freeExponent 0 w Δ (k+1)) (X k) :=
  bulk_unique zero_lt_one (translates_inserted r X) (product_one w Δ r X)

theorem product_intervals (r : Bool) (X : (k : ℕ) → Physical (k+1)) :
    let H := freeExponent 0 w Δ
    OnePoint H (translates r X) (bulkMean H (translates r X)) 1 1 ∧
    ∀ n, TwoPoint (H n) 1 1 := by
  refine ⟨?_,product_two w Δ⟩
  rw [product_bulk]
  exact product_one w Δ r X

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.zero_split
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_state
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_mean
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_identity
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_window
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_placed
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_zero
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.disjoint_zero
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_two
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_intervals
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
