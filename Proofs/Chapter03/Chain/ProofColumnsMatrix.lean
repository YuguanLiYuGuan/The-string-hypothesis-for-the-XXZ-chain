import ProofColumnsW
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal finite matrices in the spin and block-count coordinates.
The inclusion has one nonzero entry per row. -/
noncomputable section
namespace XXZ.Annals55.Columns
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open XXZ.StringsIX.QtmClose XXZ.StringsIX.QtmClose.Expansion
open AnnalsGibbs.TBA.Bridge AnnalsGibbs.TBA.Bridge.AxisPair
open Bethe Filter
open scoped Topology
set_option maxHeartbeats 600000

variable {W : Q.Weights}

open Matrix

private theorem commute {X : Type} [Fintype X] [DecidableEq X]
    (A B : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (h : ∀ w, A (B w) = B (A w)) :
    Commute (LinearMap.toMatrix' A) (LinearMap.toMatrix' B) := by
  change _ * _ = _ * _
  rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearMap.ext h)

theorem expanded_matrix {ι : Type} [DecidableEq ι] [Fintype ι] {a : List ι}
    (hW : Physical W) (z : ℝ) (ξ : ι → ℂ) (hn : a.Nodup) (ha : ∀ i, i ∈ a)
    (l k : ℕ) (y r : ℂ) :
    Commute (LinearMap.toMatrix' (op W z ξ a l y))
      (LinearMap.toMatrix' (op W z ξ a k r)) :=
  commute _ _ (expanded hW z ξ hn ha l k y r)

variable {J : Type} [DecidableEq J] (m : J → ℕ)

def inclusion : Vector m →ₗ[ℂ] SpinAmplitudes (Points m) where
  toFun := lift m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def subop (W : Q.Weights) (z : ℝ) (ξ : J → ℂ) (a : List J) (l : ℕ) (y : ℂ) :
    Vector m →ₗ[ℂ] Vector m where
  toFun := restricted m W z ξ a l y
  map_smul' c w := restricted_smul m W z ξ a l y w c
  map_add' v w := by
    have h := (op W z (expand m W.η ξ) (blocks m a) l y).map_add (lift m v) (lift m w)
    exact funext fun x => congrFun h (unpack m x)

variable [Fintype J] {a : List J}

theorem restrict_matrix (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (hn : a.Nodup) (l : ℕ) (y : ℂ) :
    LinearMap.toMatrix' (op W z (expand m W.η ξ) (blocks m a) l y) *
      LinearMap.toMatrix' (inclusion m) =
    LinearMap.toMatrix' (inclusion m) * LinearMap.toMatrix' (subop m W z ξ a l y) := by
  rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearMap.ext (invariance m hm hW z ξ hn l y))

theorem restricted_matrix (hm : ∀ j, 0 < m j) (hW : Physical W)
    (z : ℝ) (ξ : J → ℂ) (hn : a.Nodup) (ha : ∀ i, i ∈ a)
    (l k : ℕ) (y r : ℂ) :
    Commute (LinearMap.toMatrix' (subop m W z ξ a l y))
      (LinearMap.toMatrix' (subop m W z ξ a k r)) :=
  commute _ _ (restricted_commute m hm hW z ξ hn ha l k y r)

variable {N : ℕ} (d : Fin N → ℕ)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

def pairOp (W : Q.Weights) (z : ℝ) (ζ δ : Variables N) :
    Vector (mult d) →ₗ[ℂ] Vector (mult d) where
  toFun := colF W.s d W.η z ζ δ
  map_add' _ _ := by rw [colF,colF,colF,rawF_add,smul_add]
  map_smul' c v := by
    change colF W.s d W.η z ζ δ (c • v) = c • colF W.s d W.η z ζ δ v
    rw [colF,colF,rawF_smul,smul_comm]

theorem W_matrix (hd : ∀ i, 0 < d i) (hW : Physical W) (z : ℝ) (ζ δ : Variables N)
    (l : ℕ) (y : ℂ) :
    Commute (LinearMap.toMatrix'
      (subop (mult d) W z (centers W.η ζ δ) (pairs N) l y))
      (LinearMap.toMatrix' (pairOp d W z ζ δ)) :=
  commute _ _ (commute_W d hd hW z ζ δ l y)

#print axioms expanded_matrix
#print axioms restrict_matrix
#print axioms restricted_matrix
#print axioms W_matrix
end XXZ.Annals55.Columns
