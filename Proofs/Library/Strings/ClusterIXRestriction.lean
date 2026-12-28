import StringsIX.ClusterIXDeletion

/-! Recover the actual local matrix from ActsOn. Its commutator with
the interval spin is part of ActsOn. This is essential for restricting
the exterior transfer states to balanced records. -/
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

def Preserves (X : Physical d) : Prop :=
  ∀ x y, X x y ≠ 0 → Bethe.numberDown x = Bethe.numberDown y

theorem Preserves.adjoint {X : Physical d} (h : Preserves X) : Preserves Xᴴ := by
  intro i j hij
  exact (h j i (fun he => hij (by rw [conjTranspose_apply,he,star_zero]))).symm

theorem total_of_acts {x y : ℕ} {Y : Physical n} (h : ActsOn n x y Y) :
    Commute (totalSz n) Y := by
  let s := (range n).filter fun i => x ≤ i ∧ i ≤ y
  have he : Commute (∑ i ∈ range n \ s, Sz n i) Y := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    exact (h.1 i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).Sz_comm.symm
  rw [totalSz_eq,←sum_sdiff (show s ⊆ range n from filter_subset _ _)]
  exact he.add_left h.2

theorem left_inj (r : Bool) (p q : ℕ) : Function.Injective (leftPart r p q) := by
  intro A B he
  let y : Bits q := fun _ => false
  ext x u
  have hh := Matrix.ext_iff.mpr he ((pieces r p q).symm (x,y)) ((pieces r p q).symm (u,y))
  change join r A (1:Physical q) _ _ = join r B (1:Physical q) _ _ at hh
  simpa only [joined_entry,Matrix.one_apply_eq,mul_one] using hh

theorem left_restrict {r : Bool} {A : Physical p} {i : ℕ} (hi : i < p)
    (h : Away (leftPart r p q A) (leftStart r q+i)) : Away A i := by
  intro a b
  apply left_inj r p q
  rw [map_mul,map_mul,left_E r q hi]
  exact (h a b).eq

theorem spins_pair (r : Bool) (x : Bits p) (y : Bits q) :
    spinSum ((pieces r p q).symm (x,y)) = spinSum x + spinSum y := by
  rw [spinSum_join r]
  change spinSum ((pieces r p q) ((pieces r p q).symm (x,y))).1 +
    spinSum ((pieces r p q) ((pieces r p q).symm (x,y))).2 = _
  rw [Equiv.apply_symm_apply]

theorem preserves_insert {r : Bool} {X : Physical d}
    (h : Commute (totalSz (p+d+q)) (insertAt r p q X)) : Preserves X := by
  intro x y hxy
  let a : Bits p := fun _ => false
  let b : Bits q := fun _ => false
  let f (x : Bits d) := (pieces r (p+d) q).symm ((pieces r p d).symm (a,x),b)
  have he : insertAt r p q X (f x) (f y) ≠ 0 := by
    simpa only [insertAt,f,joined_entry,Matrix.one_apply_eq,one_mul,mul_one] using hxy
  have hc := preserves_of_commute (totalSz_numberDown h) _ _ he
  have hs : spinSum (f x) = spinSum (f y) := by rw [spinSum_count,spinSum_count,hc]
  simp only [f,spins_pair,add_left_inj,add_right_inj] at hs
  rw [spinSum_count,spinSum_count,sub_right_inj] at hs
  exact_mod_cast hs

theorem local_form (r : Bool) (p q : ℕ) {Y : Physical (p+(k+1)+q)}
    (h : ActsOn _ (offset r p q) (offset r p q + k) Y) :
    ∃ X : Physical (k+1), Preserves X ∧ Y = insertAt r p q X := by
  have exterior (i : ℕ) (hi : i < p+(k+1)+q)
      (ho : i < offset r p q ∨ offset r p q + k < i) : Away Y i := by
    refine h.1 i (mem_range.mpr hi) (fun he => ?_)
    have := (mem_filter.mp he).2
    omega
  have hout : ∀ i : ℕ, rightStart r (p+(k+1)) ≤ i →
      i < rightStart r (p+(k+1)) + q → Away Y i := by
    intro i ha hb
    apply exterior
    all_goals cases r <;> simp only [rightStart,offset,ite_true,Bool.false_eq_true,ite_false] at * <;> omega
  obtain ⟨A,hA⟩ := exists_leftPart_of_away hout
  have hin : ∀ i : ℕ, leftStart r (k+1) ≤ i → i < leftStart r (k+1) + p → Away A i := by
    intro i ha hb
    have hi : i < p+(k+1) := by
      cases r <;> simp only [leftStart,ite_true,Bool.false_eq_true,ite_false] at * <;> omega
    apply left_restrict (r:=r) (q:=q) hi
    rw [←hA]
    apply exterior
    all_goals cases r <;> simp only [leftStart,offset,ite_true,Bool.false_eq_true,ite_false] at * <;> omega
  obtain ⟨X,hX⟩ := exists_rightPart_of_away hin
  have hy : Y = insertAt r p q X := by rw [hA,hX]; rfl
  refine ⟨X,preserves_insert (p:=p) (q:=q) (r:=r) ?_,hy⟩
  rw [←hy]
  exact total_of_acts h

def attach (r : Bool) (i : Fin (n-k)) (X : Physical (k+1)) : Physical n :=
  insert_length r i ▸ insertAt r (if r then n-(i.val+k+1) else i.val)
    (if r then i.val else n-(i.val+k+1)) X

theorem local_cast (r : Bool) (p q : ℕ) (e : p+(k+1)+q=n) {Y : Physical n}
    (h : ActsOn _ (offset r p q) (offset r p q + k) Y) :
    ∃ X : Physical (k+1), Preserves X ∧ Y = (e ▸ insertAt r p q X) := by
  subst n
  exact local_form r p q h

theorem local_matrix (r : Bool) (i : Fin (n-k)) {Y : Physical n}
    (h : ActsOn _ i.val (i.val + k) Y) :
    ∃ X : Physical (k+1), Preserves X ∧ Y = attach r i X := by
  refine local_cast r _ _ (insert_length r i) ?_
  cases r <;> simpa [offset] using h

theorem attach_norm (r : Bool) (i : Fin (n-k)) (X : Physical (k+1)) :
    ‖attach r i X‖ = ‖X‖ :=
  (placed (fun _ => 0) r X (insert_length r i)).2

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Preserves.adjoint
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.total_of_acts
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.left_inj
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.left_restrict
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.spins_pair
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.preserves_insert
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.local_form
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.local_cast
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.local_matrix
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.attach_norm
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
