import AFOColumnLimit
import Mathlib.Data.List.Rotate

set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric Filter
open Distinct.ColumnTrace.Charge.Grid
open StringsIX.Resonance StringsIX.Resonance.Model
open AxPass.Periodic Annals55.Truncation
open scoped Matrix.Norms.L2Operator Topology Real
variable {L : ℕ} {z Δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

open Step61.Site.Fusion.Spin.Pass (Bits words)
open StringsIX.Resonance.Opp (chainK wordSite chainError)
open AxPass
set_option maxHeartbeats 680000

def turn [NeZero L] (k : Fin L) := words (Equiv.addRight k)

theorem rot_path [NeZero L] (k : Fin L) (x y : Bits L) :
    Opp.path false (turn k x) (turn k y) = (Opp.path false x y).rotate k.val := by
  apply List.ext_getElem (by simp [Opp.path_length])
  intro i hi hj
  rw [List.getElem_rotate]
  simp only [Opp.path, Opp.line, List.getElem_ofFn, List.length_ofFn]
  rfl

theorem rot_site (w : List Letter) (k : ℕ) (hk : k < w.length) :
    (wordSite H 0 w k).trace = (wordSite H 0 (w.rotate k) 0).trace := by
  obtain ⟨a,v,hv⟩ : ∃ a v, w.drop k = a :: v := by
    cases he : w.drop k with
    | nil => have h := congrArg List.length he; simp at h; omega
    | cons a v => exact ⟨a,v,rfl⟩
  rw [List.rotate_eq_drop_append_take hk.le, hv, List.cons_append, Opp.wordSite_zero,
    Opp.chainK_append, wordSite, hv, show w.drop (k+1) = v by rw [← List.drop_drop, hv];rfl]
  rw [show (a::v).take 1 = [a] by rfl, Opp.chainError_singleton, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

theorem zero_site (l n : ℕ) (x y : Bits (1+l+n)) :
    (wordSite H 0 (Opp.path false x y) 0).trace = term H l n x y := by
  rw [trace_entry]
  let a := Product.first false (1+l) n x
  let b := Product.first false (1+l) n y
  let u := Opp.path false (Product.first false 1 l a) (Product.first false 1 l b)
  let v := Opp.path false (Product.last false 1 l a) (Product.last false 1 l b)
  let w := Opp.path false (Product.last false (1+l) n x) (Product.last false (1+l) n y)
  have hu : u.length = 1 := Opp.path_length _ _ _
  have hs : Opp.path false x y = u ++ (v ++ w) := by
    rw [Opp.path_join (n:=1+l) (m:=n),Opp.path_join (n:=1) (m:=l),List.append_assoc]
  rw [hs, wordSite, List.drop_zero, zero_add,
    show (u ++ (v ++ w)).drop 1 = v ++ w by simpa [hu] using List.drop_left (l₁:=u) (l₂:=v++w),
    show (u ++ (v ++ w)).take 1 = u by simpa [hu] using List.take_left (l₁:=u) (l₂:=v++w),
    List.take_zero, Opp.chainK_nil, mul_one, Opp.chainK_append]
  simp only [chainError, mul_zero, zero_smul, sub_zero]
  rfl

end XXZ.AnnalsGibbs.TBA.Bridge.Division
