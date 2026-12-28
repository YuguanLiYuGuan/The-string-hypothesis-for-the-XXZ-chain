import StringsIX.ClusterIXFlow
import StringsIX.ClusterIXExtend

/-! The first physical site uses a boundary functional on unrestricted
records. An additional scalar coordinate makes this a full step.
A chain of n sites uses the boundary functional followed by n-1
ordinary steps, including when n = 1. -/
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
variable {F : Transfer E} {U : Flow E G}
open ContinuousLinearMap

def column (A : E →L[ℂ] E) (f : E →L[ℂ] ℂ) : E × ℂ →L[ℂ] E × ℂ :=
  (A.prod f).comp (ContinuousLinearMap.fst ℂ E ℂ)

theorem column_apply (A : E →L[ℂ] E) (f : E →L[ℂ] ℂ) (x : E × ℂ) :
    column A f x = (A x.1,f x.1) := rfl

theorem column_continuous {ι : Type*} [TopologicalSpace ι] {A : ι → E →L[ℂ] E}
    {f : ι → E →L[ℂ] ℂ} (ha : Continuous A) (hf : Continuous f) :
    Continuous fun t => column (A t) (f t) := by
  have h : Continuous fun t => (A t).prod (f t) :=
    (prodₗᵢ (𝕜:=ℂ) (E:=E) (F:=E) (G:=ℂ) ℂ).continuous.comp (ha.prodMk hf)
  exact h.clm_comp continuous_const

def initialTransfer (F : Transfer E) : Transfer (E × ℂ) where
  T := column F.T F.left
  P := column F.P (F.left.comp F.P)
  left := ContinuousLinearMap.snd ℂ E ℂ
  right := (F.right,0)

theorem initial_power (F : Transfer E) (x : E × ℂ) (n : ℕ) :
    (((initialTransfer F).T ^ n) x).1 = (F.T ^ n) x.1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' F.T,mul_apply_eq_comp,mul_apply_eq_comp]
    change F.T ((((initialTransfer F).T ^ n) x).1) = _
    rw [ih]

theorem initial_factor (F : Transfer E) (n : ℕ) :
    factor (initialTransfer F) (n+1) = factor F n := by
  rw [factor,pow_succ',mul_apply_eq_comp]
  change F.left ((((initialTransfer F).T ^ n) (initialTransfer F).right).1) = _
  rw [initial_power]
  rfl

/-- An empty incoming record, followed by the first pair of spins. -/
structure Start (U : Flow E G) where
  first : Bool → Bool → G →L[ℂ] ℂ
  flow : ∀ a b g, first a b g = first a b (U.sector (stepCurrent 0 a b) g)

namespace Start
variable (L : Start U)

def row : E →L[ℂ] ℂ := ∑ a : Bool, (L.first a a).comp U.inc

def augment : Flow (E × ℂ) (G × ℂ) where
  site a b := column (U.site a b) (L.first a b)
  inc := U.inc.prodMap (1:ℂ →L[ℂ] ℂ)
  res := U.res.prodMap (1:ℂ →L[ℂ] ℂ)
  sector c := (U.sector c).prodMap (if c = 0 then (1:ℂ →L[ℂ] ℂ) else 0)
  retract x := by
    change (U.res (U.inc x.1),x.2) = x
    rw [U.retract]
  zero x := by
    simp only [ite_true]
    change (U.sector 0 x.1,x.2) = (U.inc (U.res x.1),x.2)
    rw [U.zero]
  flow c a b x := by
    apply Prod.ext
    · exact U.flow c a b x.1
    by_cases h : c=0
    · subst c
      simp only [ite_true]
      exact L.flow a b x.1
    simp only [ite_eq_right h]
    rfl

theorem transfer : L.augment.transfer = column U.transfer L.row := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Flow.transfer,Start.row,_root_.sum_apply,ContinuousLinearMap.comp_apply,column_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  rfl

theorem word_first (x y : Bits n) (z : G × ℂ) :
    (L.augment.word x y z).1 = U.word x y z.1 := by
  induction n with
  | zero => rw [Flow.word_nil,Flow.word_nil];rfl
  | succ n ih =>
    rw [Flow.word_cons,Flow.word_cons,mul_apply_eq_comp,mul_apply_eq_comp]
    change U.site (x 0) (y 0) (L.augment.word (fun i : Fin n => x i.succ) (fun i => y i.succ) z).1 = _
    rw [ih]

theorem first_entry (F : Transfer E) (x y : Bits (n+1)) :
    (initialTransfer F).left (L.augment.block x y (initialTransfer F).right) =
    L.first (x 0) (y 0) (U.word (fun i => x i.succ) (fun i => y i.succ) (U.inc F.right)) := by
  rw [Flow.block,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Flow.word_cons,mul_apply_eq_comp]
  change L.first (x 0) (y 0) (L.augment.word (fun i : Fin n => x i.succ)
    (fun i => y i.succ) (U.inc F.right,0)).1 = _
  rw [L.word_first]

end Start

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.column_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.column_continuous
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.initial_power
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.initial_factor
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.transfer
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.word_first
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Start.first_entry
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
