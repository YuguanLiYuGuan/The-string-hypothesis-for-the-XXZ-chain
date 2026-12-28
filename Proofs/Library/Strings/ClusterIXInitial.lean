import StringsIX.ClusterIXPerron
import StringsIX.ClusterIXStart
import StringsIX.ClusterIXSite
import StringsIX.ClusterIXEntries

/-! Match the boundary convention with one initial weight and n-1
steps. Prove compactness of the new square, the eigenvector
conditions and the matrix-element identity for the augmented maps. -/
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
open Bethe ContinuousLinearMap
variable {F : Transfer E} {U : Flow E G} {L : Start U}

theorem initial_compact (h : IsCompactOperator (F.T^2 : E →L[ℂ] E)) :
    IsCompactOperator ((initialTransfer F).T^2 : E × ℂ →L[ℂ] E × ℂ) := by
  let p := ContinuousLinearMap.fst ℂ E ℂ
  let i := ContinuousLinearMap.inl ℂ E ℂ
  let j := ContinuousLinearMap.inr ℂ E ℂ
  let a := (F.T^2).comp p
  let b := F.left.comp (F.T.comp p)
  have he : (initialTransfer F).T^2 = i.comp a + j.comp b := by
    apply ContinuousLinearMap.ext
    intro x
    rw [pow_two,mul_apply_eq_comp,add_apply]
    change (F.T (F.T x.1),F.left (F.T x.1)) =
      (F.T (F.T x.1),0) + (0,F.left (F.T x.1))
    simp
  rw [he]
  exact ((h.comp_clm p).clm_comp i).add
    ((isCompactOperator_of_locallyCompactSpace_dom b).clm_comp j)

theorem initial_eigen (z : ℂ) (hz : 1 ≤ ‖z‖) (x : E × ℂ) (hx : x ≠ 0)
    (he : (initialTransfer F).T x = z • x) :
    x.1 ≠ 0 ∧ F.T x.1 = z • x.1 := by
  refine ⟨?_,congrArg Prod.fst he⟩
  intro hh
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have ha : F.left x.1 = z*x.2 := congrArg Prod.snd he
  rw [hh,map_zero] at ha
  have hb := (mul_eq_zero.mp ha.symm).resolve_left hn
  exact hx (Prod.ext hh hb)

def Perron.initial (h : Perron F) : Perron (initialTransfer F) where
  v := (h.v,F.left h.v)
  u := h.u.comp (ContinuousLinearMap.fst ℂ E ℂ)
  normalized := h.normalized
  left x := h.left x.1
  right := Prod.ext h.right rfl
  projection x := by
    change (F.P x.1,F.left (F.P x.1)) = (h.u x.1 • h.v,h.u x.1 • F.left h.v)
    rw [h.projection,map_smul]
  start := h.start
  finish := h.finish
  compact := initial_compact h.compact
  pairing z hz x hx he := by
    obtain ⟨ha,hb⟩ := initial_eigen z hz x hx he
    exact h.pairing z hz x.1 ha hb

/-- Start at the empty incoming record. The last vector imposes the
right free end. All scalar factors removed at normalization, including
the power of the Perron root, belong to prefactor. -/
structure FreeEntries (H : Product.State) (F : Transfer E) (L : Start U) where
  prefactor : ℕ → ℂ
  transfer : U.transfer = F.T
  start : L.row = F.left
  entry : ∀ n, ∀ x y : Bits (n+1), numberDown x = numberDown y →
    NormedSpace.exp (H (n+1)) y x = prefactor (n+1) *
      L.first (x 0) (y 0) (U.word (fun i => x i.succ) (fun i => y i.succ) (U.inc F.right))

def FreeEntries.entries (A : FreeEntries H F L) :
    Entries H (initialTransfer F) L.augment where
  prefactor := A.prefactor
  transfer := by rw [L.transfer,A.transfer,A.start];rfl
  entry n hn x y hxy := by
    cases n with
    | zero => omega
    | succ n => rw [L.first_entry]; exact A.entry n x y hxy

variable {ι : Type*} [TopologicalSpace ι] {W : ι → Flow E G} {R : ∀ t, Start (W t)}

theorem ContinuousSites.initial (h : ContinuousSites W)
    (hl : ∀ a b, Continuous fun t => (R t).first a b) :
    ContinuousSites (fun t => (R t).augment) where
  site a b := column_continuous (h.site a b) (hl a b)
  inc := Continuous.prod_mapL ℂ h.inc (continuous_const (y:=(1:ℂ →L[ℂ] ℂ)))
  res := Continuous.prod_mapL ℂ h.res (continuous_const (y:=(1:ℂ →L[ℂ] ℂ)))


#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.initial_compact
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.initial_eigen
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.initial
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.FreeEntries.entries
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.ContinuousSites.initial
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
