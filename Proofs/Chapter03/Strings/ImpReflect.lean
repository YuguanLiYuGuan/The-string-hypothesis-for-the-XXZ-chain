import StringsIX.ImpLine

/-! The inhomogeneous fusion above gives the opposite recurrence to
eq:threeterm. At fixed shifts use four indices in reverse order.
The intermediate vacuum factors are nonzero off a discrete set,
so continuity gives the desired relation at every spectral argument. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {ι : Type} [DecidableEq ι] {W : Q.Weights} {z : ℝ} {B : Frame ι}

omit [DecidableEq ι] in
theorem vacuum_nonzero (hw : W.s W.η ≠ 0) (ξ : ι → ℂ) (a : List ι) (c : ℂ) :
    ∀ᶠ y in codiscrete ℂ, vacuum W ξ a (y-c) ≠ 0 := by
  induction a with
  | nil => exact Eventually.of_forall fun _ => by simp [vacuum]
  | cons i a ih =>
    filter_upwards [endpoint_away hw (ξ i+c),ih] with y hh h
    rw [show -y+(ξ i+c) = ξ i-(y-c) by ring] at hh
    exact mul_ne_zero hh h

theorem continuous_ext {f g : ℂ → ℂ} {y : ℂ} (hf : ContinuousAt f y)
    (hg : ContinuousAt g y) (he : f =ᶠ[codiscrete ℂ] g) : f y = g y :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left (nhdsWithin_le_nhds (s:={y}ᶜ))).congr'
      (he.symm.filter_mono (nhdsNE_le_codiscrete y)))

namespace Frame
theorem rev_cont (B : Frame ι) (W : Q.Weights) (z : ℝ) (i j : ℤ) :
    Continuous fun y => B.rev W z y i j :=
  (continuous_iff_continuousAt.mpr fun u => (B.analytic W z (j-i).toNat u).continuousAt).comp
    (continuous_id.sub continuous_const)

namespace Line
variable (h : B.Line W z) (hW : Physical W) (hw : W.s W.η ≠ 0)
include h hW hw

theorem plucker {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (y : ℂ) :
    B.rev W z y i k * B.rev W z y j l =
      B.rev W z y i l * B.rev W z y j k + B.rev W z y k l * B.rev W z y i j := by
  have hm : ∀ᶠ u in codiscrete ℂ, ∀ p ∈ Finset.Ico j l, IsUnit (B.rev W z u p (p+1)) := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    filter_upwards [vacuum_nonzero hw B.ξ B.a (((p+(p+1):ℤ):ℂ)*W.η)] with u hu
    simpa only [rev,show (p+1-p).toNat = 1 by omega,h.one,isUnit_iff_ne_zero] using hu
  have hc := B.rev_cont W z
  refine continuous_ext ((hc i k).mul (hc j l)).continuousAt
    (((hc i l).mul (hc j k)).add ((hc k l).mul (hc i j))).continuousAt ?_
  exact hm.mono fun u hu => (h.three hW u).plucker hij hjk hkl
    (fun p hp hl => hu p (mem_Ico.mpr ⟨hp,hl⟩))

theorem forward (D : ℕ) (hD : 1 ≤ D) (y : ℂ) :
    B.q W z D (y-W.η) * B.q W z 2 (y+((D:ℂ)-1)*W.η) =
    B.q W z (D+1) y * B.q W z 1 (y+((D:ℂ)-2)*W.η) +
    B.q W z (D-1) (y-2*W.η) * B.q W z 1 (y+D*W.η) := by
  let l : ℤ := D+1
  let Y := y+((D:ℂ)+1)*W.η
  have r := h.plucker hW hw (i:=0) (j:=1) (k:=2) (l:=l)
    (by decide) (by decide) (by unfold l;omega) Y
  have e₁ : B.rev W z Y 0 2 = B.q W z 2 (y+((D:ℂ)-1)*W.η) := by
    rw [rev,show ((2:ℤ)-0).toNat=2 by decide];congr 1;unfold Y;push_cast;ring
  have e₂ : B.rev W z Y 1 l = B.q W z D (y-W.η) := by
    rw [rev,show (l-1).toNat=D by unfold l;omega];congr 1;unfold Y l;push_cast;ring
  have e₃ : B.rev W z Y 0 l = B.q W z (D+1) y := by
    rw [rev,show (l-0).toNat=D+1 by unfold l;omega];congr 1;unfold Y l;push_cast;ring
  have e₄ : B.rev W z Y 1 2 = B.q W z 1 (y+((D:ℂ)-2)*W.η) := by
    rw [rev,show ((2:ℤ)-1).toNat=1 by decide];congr 1;unfold Y;push_cast;ring
  have e₅ : B.rev W z Y 2 l = B.q W z (D-1) (y-2*W.η) := by
    rw [rev,show (l-2).toNat=D-1 by unfold l;omega];congr 1;unfold Y l;push_cast;ring
  have e₆ : B.rev W z Y 0 1 = B.q W z 1 (y+D*W.η) := by
    rw [rev,show ((1:ℤ)-0).toNat=1 by decide];congr 1;unfold Y;push_cast;ring
  rw [e₁,e₂,e₃,e₄,e₅,e₆,mul_comm] at r
  exact r

/-- Every higher trace acts by the coordinate used above. It is
enough to assume a joint eigenline of the fundamental family. -/
theorem eigen (m : ℕ) (y : ℂ) :
    column W z B.ξ B.a m y B.w = B.q W z (m+1) y • B.w := by
  induction m using Nat.twoStepInduction generalizing y with
  | zero => funext x;rw [column_zero,h.one];rfl
  | one => exact h.fundamental y
  | more m ih ih' =>
    funext x
    have hl := column_analytic (p:=y) W z B.a (m+2) (ξ:=fun _ => B.ξ)
      (y:=id) (w:=fun _ => B.w) (fun _ => analyticAt_const) analyticAt_id
      (fun _ => analyticAt_const) x
    have hr := (B.analytic W z (m+2+1) y).continuousAt.mul (continuousAt_const (y:=B.w x))
    refine continuous_ext hl.continuousAt hr ?_
    filter_upwards [vacuum_nonzero hw B.ξ B.a (m*W.η)] with u hu
    change column W z B.ξ B.a (m+2) u B.w x = B.q W z (m+2+1) u * B.w x
    have e := column_fusion hW z B.ξ B.a h.nodup m u B.w x
    rw [h.fundamental,column_smul,ih',ih] at e
    simp only [Pi.smul_apply,smul_eq_mul] at e
    have r := h.reverse hW (m+2) (by omega) u
    rw [show (((m+2:ℕ):ℂ)-1) = ((m+1:ℕ):ℂ) by push_cast;ring,
      show (((m+2:ℕ):ℂ)-2) = (m:ℂ) by push_cast;ring,h.one,h.one,
      show m+2-1 = m+1 by omega] at r
    apply mul_right_cancel₀ hu
    linear_combination B.w x * r - e

end Line
end Frame

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.vacuum_nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.rev_cont
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.plucker
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.forward
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Frame.Line.eigen
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
