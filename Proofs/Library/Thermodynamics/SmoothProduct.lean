import XXZ.PhaseFourSmoothChord
import XXZ.PhaseFourGAngleWeakQuotient

/-! Isolate all poles other than those of the selected string. The
smooth residual is a product of two chords and regular factors of this
one string. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles.Assignment
variable {κ : Type*} {s : Finset κ} {r : κ → ℂ} {x : ℝ} {v : ℂ}

def pieces (s : Finset κ) (r : κ → ℂ) (v z : ℂ) := ∏ i ∈ s, (X (z+v)-r i)

def scatter (v r : ℂ) := sinh v / 2 / (X v - r)

theorem X_speed (v z : ℂ) :
    HasDerivAt (fun y => X (y+v)) (sinh (z+v)/2) z := by
  unfold X
  convert ((((hasDerivAt_id' z).add_const v).div_const 2).csinh.pow 2) using 1
  rw [sinh_half]
  ring

theorem pieces_reg (hs : ∀ i ∈ s, X (x+v) ≠ r i) :
    Regular (pieces s r v) x := by
  refine ⟨prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hs i hi),?_⟩
  unfold pieces X
  fun_prop

theorem pieces_eval (hs : ∀ i ∈ s, X (x+v) ≠ r i) :
    logDeriv (pieces s r v) x = ∑ i ∈ s, scatter (x+v) (r i) := by
  have h (i : κ) := (X_speed v (x:ℂ)).sub_const (r i)
  unfold pieces
  rw [logDeriv_fun_prod (f:=fun i z => X (z+v)-r i)
    (fun i hi => sub_ne_zero.mpr (hs i hi)) (fun i _ => (h i).differentiableAt)]
  refine sum_congr rfl fun i _ => ?_
  rw [logDeriv_apply,(h i).deriv]
  rfl

theorem pieces_chord [DecidableEq κ] {i : κ} (hi : i ∈ s) {a : ℂ}
    (ha : X (a+v) = r i) :
    dslope (pieces s r v) a = chord v a * pieces (s.erase i) r v := by
  have hu : pieces s r v = (fun z => (X (z+v)-r i)*pieces (s.erase i) r v z) :=
    funext fun _ => (mul_prod_erase s _ hi).symm
  rw [hu,vertex ha]
  unfold pieces X
  fun_prop

theorem pieces_split {g : ℂ → ℂ} (hg : Regular g x)
    (hs : ∀ i ∈ s, X (x+v) ≠ r i) :
    logDeriv (g*pieces s r v) x =
    logDeriv g x + ∑ i ∈ s, scatter (x+v) (r i) := by
  have hp := pieces_reg hs
  rw [logDeriv_mul _ hg.ne hp.ne hg.diff hp.diff,pieces_eval hs]

theorem pieces_split_drop {g : ℂ → ℂ} {A : ℂ} (hg : Regular (dslope g A) x)
    (hgA : g A = 0) (hA : DifferentiableAt ℂ g A) (hs : ∀ i ∈ s, X (x+v) ≠ r i) :
    logDeriv (dslope (g*pieces s r v) A) x =
    logDeriv (dslope g A) x + ∑ i ∈ s, scatter (x+v) (r i) := by
  rw [remove hgA hA,pieces_split hg hs]
  unfold pieces X
  fun_prop

theorem main_difference {f g h k m p : ℂ → ℂ}
    (hf : Regular f x) (hg : Regular g x) (hh : Regular h x)
    (hk : Regular k x) (hm : Regular m x) (hp : Regular p x) :
    logDeriv (fun z => (-1:ℂ) / (f z * g z * h z / (k z * m z * p z))) x =
    logDeriv k x - logDeriv f x + logDeriv m x + logDeriv p x -
      logDeriv g x - logDeriv h x := by
  have hu := (hf.mul hg).mul hh
  have hv := (hk.mul hm).mul hp
  change logDeriv (fun z => (-1:ℂ) / (f*g*h/(k*m*p)) z) x = _
  rw [negative_reciprocal (hu.div hv).ne (hu.div hv).diff,
    logDeriv_div _ hu.ne hv.ne hu.diff hv.diff,
    logDeriv_mul _ (hf.mul hg).ne hh.ne (hf.mul hg).diff hh.diff,
    logDeriv_mul _ (hk.mul hm).ne hp.ne (hk.mul hm).diff hp.diff,
    logDeriv_mul _ hf.ne hg.ne hf.diff hg.diff,logDeriv_mul _ hk.ne hm.ne hk.diff hm.diff]
  ring

theorem corners (u : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ range u, (f (j+2)-f j) = f u + f (u+1)-f 0-f 1 := by
  induction u with
  | zero => simp
  | succ u h =>
    rw [sum_range_succ,h]
    ring

end XXZ.Step70.Smooth
end
