import StringsIX.ClusterIXTrace

/-! A pair of separated intervals in a finite chain. To match the
sesquilinear covariance used in VarIX we insert the adjoint in the
first interval. The two lengths may differ. -/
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
variable {F : Transfer E} {r : Bool} {a : ℕ}

theorem split_lengths (i : Fin (n-k)) (j : Fin (n-a)) (hij : i.val+k < j.val) :
    i.val + (k+1) + gap i j = j.val ∧
    gap i j + (a+1) + tail j = tail i ∧
    i.val + (k+1) + gap i j + (a+1) + tail j = n := by
  unfold gap tail
  omega

theorem two_cost (_h : Estimates F C γ) (hd : 0 ≤ D)
    (A B : E →L[ℂ] E) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ‖A‖ ≤ D^(k+2) * x) (hb : ‖B‖ ≤ D^(a+2) * y) :
    4*C^12 * ‖A‖ * ‖B‖ * Real.exp (-γ*m) ≤
      (base C D)^((k+1)+(a+1)+1) * x * y * Real.exp (-γ*m) := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ 4*C^12 * (D^(k+2)*x) * (D^(a+2)*y) := by gcongr
    _ = 4*C^12 * D^(k+2)*D^(a+2) * x * y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (absorb_two (C:=C) hd (k+1) (a+1)) hx) hy

namespace Representation
variable (A : Representation H r F D) (hH : ∀ n, IsSelfAdjoint (H n))
include A hH

theorem inserted_pair (h : Estimates F C γ) (hd : 0 ≤ D)
    (i : Fin (n-k)) (j : Fin (n-a)) {X : Physical (k+1)} {Y : Physical (a+1)}
    (hX : Preserves X) (hY : Preserves Y) (hij : i.val+k+m < j.val) :
    ‖mean (H n) (attach r i X * attach r j Y) -
      mean (H n) (attach r i X) * mean (H n) (attach r j Y)‖ ≤
      (base C D)^((k+1)+(a+1)+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*m) := by
  have hs : i.val+k < j.val := by omega
  obtain ⟨ha,hb,hc⟩ := split_lengths i j hs
  rw [A.double_mean hH i j hX hY hs,A.single_mean hH i hX,A.single_mean hH j hY]
  have he := two_error h i.val (k+1) (gap i j) (a+1) (tail j)
    (show m ≤ gap i j by unfold gap;omega) (A.block k X) (A.block a Y)
  rw [hc,hb,ha] at he
  exact he.trans (two_cost h hd _ _ (norm_nonneg _) (norm_nonneg _) (A.bound _ X hX) (A.bound _ Y hY))

theorem ordered (h : Estimates F C γ) (hd : 0 ≤ D)
    (i : Fin (n-k)) (j : Fin (n-a)) {X Y : Physical n}
    (hX : ActsOn n i.val (i.val+k) X) (hY : ActsOn n j.val (j.val+a) Y)
    (hij : i.val+k+m < j.val) :
    ‖connected (H n) X Y‖ ≤
      (base C D)^((k+1)+(a+1)+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*m) := by
  obtain ⟨U,hu,he⟩ := local_matrix r i (acts_adjoint hX)
  obtain ⟨V,hv,hf⟩ := local_matrix r j hY
  have hn : ‖X‖ = ‖U‖ := by
    rw [←Matrix.l2_opNorm_conjTranspose X,he,attach_norm]
  change ‖mean (H n) (Xᴴ * Y) - mean (H n) Xᴴ * mean (H n) Y‖ ≤ _
  rw [he,hf,hn,attach_norm]
  exact A.inserted_pair hH h hd i j hu hv hij

theorem intervals (h : Estimates F C γ) (hd : 0 ≤ D)
    (i : Fin (n-k)) (j : Fin (n-a)) {X Y : Physical n}
    (hX : ActsOn n i.val (i.val+k) X) (hY : ActsOn n j.val (j.val+a) Y)
    (hij : i.val+k+m < j.val ∨ j.val+a+m < i.val) :
    ‖connected (H n) X Y‖ ≤
      (base C D)^((k+1)+(a+1)+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*m) := by
  rcases hij with hs|hs
  · exact A.ordered hH h hd i j hX hY hs
  rw [norm_connected_swap (hH n),Nat.add_comm (k+1) (a+1),mul_right_comm _ ‖X‖ ‖Y‖]
  exact A.ordered hH h hd j i hY hX hs

theorem two_point (h : Estimates F C γ) (hd : 0 ≤ D) :
    ∀ n, TwoPoint (H n) (base C D) γ := by
  intro n k m i j X Y hx hy hs
  rw [two_mul]
  exact A.intervals hH h hd i j hx hy hs

/-- All lengths and all admissible observables use the same constants
at this parameter. -/
theorem both (h : Approximation F C γ) (hd : 0 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ 0 < γ ∧
      (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
        OnePoint H (translates r X) (bulkMean H (translates r X)) K γ) ∧
      ∀ n, TwoPoint (H n) K γ := by
  obtain ⟨B,_,hb⟩ := estimate (L:=1) h
  exact ⟨base B D,base_one B D,h.pos,fun _ hx => A.one_bulk hH hb hd hx,A.two_point hH hb hd⟩

end Representation

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.split_lengths
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.two_cost
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.inserted_pair
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.ordered
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.intervals
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.two_point
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.both
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
