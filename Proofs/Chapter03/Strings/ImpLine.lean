import StringsIX.ImpNormalize
import StringsIX.RatDifferentThreeTerm
import StringsIX.RatDifferentEndpoint

/-! Restricting the column recurrence to a vector normalized in a
single coordinate. Only the fundamental auxiliary dimension needs a
common eigenvector. The higher-dimensional traces act on a specified
vector and the selected coordinate gives the scalar at each step. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {ι : Type} [DecidableEq ι] {W : Q.Weights}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem column_analytic {p : E} (W : Q.Weights) (z : ℝ) (a : List ι) (m : ℕ)
    {ξ : E → ι → ℂ} {y : E → ℂ} {w : E → SpinAmplitudes ι}
    (hξ : ∀ i, AnalyticAt ℂ (fun t => ξ t i) p) (hy : AnalyticAt ℂ y p)
    (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) p) (x : ι → Bool) :
    AnalyticAt ℂ (fun t => column W z (ξ t) a m (y t) (w t) x) p := by
  have hs (v : ℂ) : AnalyticAt ℂ W.s v :=
    Differentiable.analyticAt (fun r => (W.deriv r).differentiableAt) v
  have hd (i : ι) (k : ℕ) :
      AnalyticAt ℂ (fun t => W.s (shifted W (ξ t) m (y t) i+k*W.η)) p :=
    (hs _).comp (f:=fun t => shifted W (ξ t) m (y t) i+k*W.η)
      (((((hξ i).sub hy).sub analyticAt_const).div_const (c:=2)).add analyticAt_const)
  unfold column action
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro k _
  apply analyticAt_const.mul
  suffices ∀ l u, AnalyticAt ℂ
      (fun t => ordered W.s m W.η (shifted W (ξ t) m (y t)) a (slot k (w t)) l u) p
    from this k x
  induction a with
  | nil =>
    intro l u
    by_cases he : l = k
    · simpa [ordered,slot,he] using hw u
    simp [ordered,slot,he,analyticAt_const]
  | cons i a ih =>
    intro l u
    change AnalyticAt ℂ (fun t => localAction W.s m W.η (shifted W (ξ t) m (y t) i) i
      (ordered W.s m W.η (shifted W (ξ t) m (y t)) a (slot k (w t))) l u) p
    unfold localAction
    split_ifs <;> first
      | exact ((hd i _).mul (ih _ _)).add (analyticAt_const.mul (ih _ _))
      | exact ((hd i _).mul (ih _ _)).add analyticAt_const

structure Frame (ι : Type) where
  ξ : ι → ℂ
  a : List ι
  x : ι → Bool
  w : SpinAmplitudes ι

namespace Frame
variable (B : Frame ι) (W : Q.Weights) (z : ℝ)

def q (d : ℕ) (y : ℂ) := if d = 0 then 0 else
  column W z B.ξ B.a (d-1) y B.w B.x

theorem zero (y : ℂ) : B.q W z 0 y = 0 := by simp [q]

theorem succ (m : ℕ) (y : ℂ) :
    B.q W z (m+1) y = column W z B.ξ B.a m y B.w B.x := by simp [q]

theorem analytic (d : ℕ) (y : ℂ) : AnalyticAt ℂ (B.q W z d) y := by
  cases d with
  | zero => rw [show B.q W z 0 = fun _ => 0 from funext (B.zero W z)];exact analyticAt_const
  | succ m =>
    rw [show B.q W z (m+1) = _ from funext (B.succ W z m)]
    exact column_analytic W z B.a m (ξ:=fun _ => B.ξ) (y:=id) (w:=fun _ => B.w)
      (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) _

structure Line : Prop where
  nodup : B.a.Nodup
  normalized : B.w B.x = 1
  fundamental : ∀ y, column W z B.ξ B.a 1 y B.w = B.q W z 2 y • B.w

variable {B W z}

theorem Line.one (h : B.Line W z) (y : ℂ) :
    B.q W z 1 y = vacuum W B.ξ B.a y := by
  rw [B.succ W z 0,column_zero,h.normalized,mul_one]

theorem Line.reverse (h : B.Line W z) (hW : Physical W) (D : ℕ) (hD : 1 ≤ D) (y : ℂ) :
    B.q W z D (y+W.η) * B.q W z 2 (y-((D:ℂ)-1)*W.η) =
    B.q W z (D+1) y * B.q W z 1 (y-((D:ℂ)-2)*W.η) +
    B.q W z (D-1) (y+2*W.η) * B.q W z 1 (y-D*W.η) := by
  match D with
  | 0 => omega
  | 1 =>
    rw [B.zero W z]
    norm_num
    ring
  | m+2 =>
    have e := column_fusion hW z B.ξ B.a h.nodup m y B.w B.x
    rw [h.fundamental,column_smul,mul_comm] at e
    rw [show (((m+2:ℕ):ℂ)-1) = ((m+1:ℕ):ℂ) by push_cast;ring,
      show (((m+2:ℕ):ℂ)-2) = (m:ℂ) by push_cast;ring,h.one,h.one,
      show m+2-1 = m+1 by omega,B.succ W z (m+1),B.succ W z (m+2),B.succ W z m]
    exact e

def rev (B : Frame ι) (W : Q.Weights) (z : ℝ) (y : ℂ) (i j : ℤ) :=
  B.q W z (j-i).toNat (y-((i+j:ℤ):ℂ)*W.η)

theorem Line.three (h : B.Line W z) (hW : Physical W) (y : ℂ) :
    ThreeTerm (B.rev W z y) where
  diagonal := by intro i;simp [rev,zero]
  step := by
    intro i k hik
    let D := (k+1-i).toNat
    let w := y-((i+k+1+1:ℤ):ℂ)*W.η
    have e : (D:ℂ) = (k:ℂ)+1-i := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ k+1-i)]
      simp only [Int.cast_sub,Int.cast_add,Int.cast_one]
    have r := h.reverse hW D (by unfold D;omega) w
    have e₁ : B.rev W z y i (k+1) = B.q W z D (w+W.η) := by
      rw [rev];congr 1;unfold w;push_cast;ring
    have e₂ : B.rev W z y k (k+1+1) = B.q W z 2 (w-((D:ℂ)-1)*W.η) := by
      rw [rev,e,show (k+1+1-k).toNat = 2 by omega];congr 1;unfold w;push_cast;ring
    have e₃ : B.rev W z y i (k+1+1) = B.q W z (D+1) w := by
      rw [rev,show (k+1+1-i).toNat = D+1 by unfold D;omega];congr 1;unfold w;push_cast;ring
    have e₄ : B.rev W z y k (k+1) = B.q W z 1 (w-((D:ℂ)-2)*W.η) := by
      rw [rev,e,show (k+1-k).toNat = 1 by omega];congr 1;unfold w;push_cast;ring
    have e₅ : B.rev W z y i k = B.q W z (D-1) (w+2*W.η) := by
      rw [rev,show (k-i).toNat = D-1 by unfold D;omega];congr 1;unfold w;push_cast;ring
    have e₆ : B.rev W z y (k+1) (k+1+1) = B.q W z 1 (w-D*W.η) := by
      rw [rev,e,show (k+1+1-(k+1)).toNat = 1 by omega];congr 1;unfold w;push_cast;ring
    rw [e₁,e₂,e₃,e₄,e₅,e₆]
    exact r

end Frame

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.column_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.reverse
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.three
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
