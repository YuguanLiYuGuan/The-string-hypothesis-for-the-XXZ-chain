import XXZ.PhaseFourSmoothEdge

/-! After cancelling the two chords, the remaining difference
depends on the finite list of members and the single-site factor.
No logarithmic derivative of a close exterior pole is estimated here. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace XXZ.Step70.Smooth
open Angles.Phase

open Finset Angles Angles.Assignment Angles.Potential Step65.Ray
variable {α a x : ℝ} {t : Contour.Extension α} {n i : ℕ} 
open Volume Volume.Window
variable {q b p f : ℕ} {w : Window n q b p f}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ}

variable {A : w.Arrangement d} {m : ι} {V : ℂ} {P : Polynomial ℂ}

def arm (r : Fin t.u → ℂ) (a : ℝ) (j : ℕ) :=
  pieces univ r (offset t a j)

def start (t : Contour.Extension α) : Fin t.u := ⟨0,t.hu⟩
def stop (t : Contour.Extension α) : Fin t.u := ⟨t.u-1,by have := t.hu;omega⟩

def shortArm (r : Fin t.u → ℂ) (a : ℝ) (j : ℕ) (v : Fin t.u) (y : ℂ) :=
  chord (offset t a j) y * pieces (univ.erase v) r (offset t a j)

structure Core (t : Contour.Extension α) (r : Fin t.u → ℂ) (a x : ℝ) (H B : ℂ) : Prop where
  off₀ : Angles.Phase.Regular (arm r a 0) x
  off₁ : Angles.Phase.Regular (shortArm r a 1 (start t) B) x
  off₂ : Angles.Phase.Regular (shortArm r a t.u (stop t) H) x
  off₃ : Angles.Phase.Regular (arm r a (t.u+1)) x
  first : X (B+offset t a 1) = r (start t)
  last : X (H+offset t a t.u) = r (stop t)

def rem (t : Contour.Extension α) (r : Fin t.u → ℂ) (a x : ℝ) (H B : ℂ) :=
  siteCost (x+theta t a t.u) - siteCost (x+theta t a 0) +
    logDeriv (arm r a 0) x + logDeriv (shortArm r a 1 (start t) B) x -
    logDeriv (shortArm r a t.u (stop t) H) x - logDeriv (arm r a (t.u+1)) x

def Factors (A : w.Arrangement d) (m : ι) (P : Polynomial ℂ) (r : Fin t.u → ℂ) : Prop :=
  ∀ z : ℂ, P.eval z = (∏ i, (z-r i))*((∏ j, (z-w.r j)) *
    ∏ j ∈ others A m, (z-w.root j))

variable {r : Fin t.u → ℂ} {H B : ℂ}

theorem Factors.expr (h : Factors A m P r) (a : ℝ) (j : ℕ) :
    vertices t n P a (j+t.v) = arm r a j * full A m (offset t a j) := by
  rw [vertex_expr]
  exact funext fun z => h _

theorem Factors.drop (h : Factors A m P r) {j : ℕ} {v : Fin t.u}
    (hy : X (H+offset t a j) = r v) :
    dslope (vertices t n P a (j+t.v)) H =
      shortArm r a j v H * full A m (offset t a j) := by
  rw [h.expr]
  have he : arm r a j H = 0 := by
    apply prod_eq_zero (mem_univ v) (sub_eq_zero.mpr hy)
  rw [remove he,arm,pieces_chord (mem_univ v) hy]
  · rfl
  · unfold arm pieces X
    fun_prop
  unfold full pieces X
  fun_prop

theorem log_pair {g : ℂ → ℂ} (hg : Angles.Phase.Regular g x) (h : Good A m (x+V)) :
    logDeriv (g*full A m V) x = logDeriv g x + outer A m (x+V) := by
  rw [logDeriv_mul _ hg.ne (full_reg h).ne hg.diff (full_reg h).diff,full_log h]

set_option maxHeartbeats 600000 in
theorem quotient_main (hx : 0 < x) (hr : Core t r a x H B)
    (h : Factors A m P r)
    (h₀ : Good A m (x+offset t a 0)) (h₁ : Good A m (x+offset t a 1))
    (h₂ : Good A m (x+offset t a t.u)) (h₃ : Good A m (x+offset t a (t.u+1))) :
    logDeriv (fun z => (-1:ℂ)/ smoothed t n P a H B z) x =
    ideal A m t a x + rem t r a x H B := by
  have hv (j : ℕ) : sites t n P a (j+t.v) = actualSite n (evalAngle t a (j+t.v:ℕ)) :=
    funext (sites_eq t n P a (j+t.v))
  have hu := main_difference (actualSite_regular hx n (evalAngle t a (0+t.v:ℕ)))
    (hr.off₂.mul (full_reg h₂)) (hr.off₃.mul (full_reg h₃))
    (actualSite_regular hx n (evalAngle t a (t.u+t.v:ℕ))) (hr.off₀.mul (full_reg h₀))
    (hr.off₁.mul (full_reg h₁))
  rw [site_log hx,site_log hx,log_pair hr.off₀ h₀,log_pair hr.off₁ h₁,
    log_pair hr.off₂ h₂,log_pair hr.off₃ h₃] at hu
  have hv₀ := hv 0
  have hf₀ := h.expr a 0
  have hf₁ := h.drop hr.first
  have hf₃ := h.expr a (t.u+1)
  rw [Nat.zero_add] at hv₀ hf₀ hu
  rw [Nat.add_comm 1] at hf₁
  rw [Nat.add_right_comm] at hf₃
  unfold smoothed
  simp only [hv₀,hv t.u,hf₀,hf₁,h.drop hr.last,hf₃]
  rw [hu,ideal_eq,rem]
  simp only [theta, Nat.zero_add]
  ring

end XXZ.Step70.Smooth
end
