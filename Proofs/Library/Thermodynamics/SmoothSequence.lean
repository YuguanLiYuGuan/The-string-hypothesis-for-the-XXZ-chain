import XXZ.PhaseFourSmoothContinuous
import XXZ.PhaseFourSmoothQuotient
import XXZ.PhaseFourDetGramMahler

/-! Joint continuity of the residual in all member positions,
including an exact coincidence at either endpoint. -/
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
open Harmonic Angles.Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {u β : ℕ → ℝ} {H B : ℕ → ℂ}
  {r : ℕ → Fin t.u → ℂ}

def model (t : Contour.Extension α) (x : ℝ) (i : Fin t.u) := X (x+offset t α (i.val+1))

def Stable (f : ℕ → ℂ → ℂ) (u : ℕ → ℝ) (g : ℂ → ℂ) (x : ℝ) : Prop :=
  (∀ᶠ j in atTop, Angles.Phase.Regular (f j) (u j)) ∧
    Tendsto (fun j => logDeriv (f j) (u j)) atTop (𝓝 (logDeriv g x))


theorem Stable.mul {f g : ℕ → ℂ → ℂ} {p q : ℂ → ℂ}
    (hf : Stable f u p x) (hg : Stable g u q x)
    (hp : Angles.Phase.Regular p x) (hq : Angles.Phase.Regular q x) :
    Stable (fun i => f i * g i) u (p*q) x := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with i hi hj using hi.mul hj
  rw [logDeriv_mul _ hp.ne hq.ne hp.diff hq.diff]
  apply (hf.2.add hg.2).congr'
  filter_upwards [hf.1,hg.1] with i hi hj
  exact (logDeriv_mul _ hi.ne hj.ne hi.diff hj.diff).symm

theorem chord_ne (hx : 0 < x) (t : Contour.Extension α) (a : ℝ) (j : ℕ) :
    sinh (x+offset t a j) ≠ 0 := by
  apply Volume.sinh_nonzero
  simpa [offset_real] using hx

theorem chord_seq (hx : 0 < x) (hu : Tendsto u atTop (𝓝 x))
    (hb : Tendsto β atTop (𝓝 α)) (hH : Tendsto H atTop (𝓝 (x:ℂ)))
    (t : Contour.Extension α) (j : ℕ) :
    Angles.Phase.Regular (chord (offset t α j) x) x ∧
      Stable (fun i => chord (offset t (β i) j) (H i)) u (chord (offset t α j) x) x := by
  have hn := chord_ne hx t α j
  have hv := offset_limit hb t j
  have he : chord (offset t α j) x x ≠ 0 := by
    rw [chord,sub_self,sincH_zero,show ((x:ℂ)+x)/2=x by ring]
    exact mul_ne_zero (by norm_num) hn
  have ht : Tendsto (fun i => chord (offset t (β i) j) (H i) (u i)) atTop
      (𝓝 (chord (offset t α j) x x)) :=
    ((sincH_analytic _).continuousAt.tendsto.comp (hu.ofReal.sub hH)).mul
      (Complex.continuous_sinh.continuousAt.tendsto.comp
        (((hu.ofReal.add hH).div_const 2).add hv))
  refine ⟨⟨he,(chord_analytic ..).differentiableAt⟩,?_,chord_limit hu.ofReal hH hv hn⟩
  filter_upwards [ht.eventually_ne he] with i hi
  exact ⟨hi,(chord_analytic ..).differentiableAt⟩

theorem pieces_seq (hi : Irrational α) (hx : 0 < x) (hu : Tendsto u atTop (𝓝 x))
    (hb : Tendsto β atTop (𝓝 α))
    (hr : ∀ j, Tendsto (fun i => r i j) atTop (𝓝 (model t x j)))
    (j : ℕ) (s : Finset (Fin t.u)) (hs : ∀ i ∈ s, j ≠ i.val+1) :
    Angles.Phase.Regular (pieces s (model t x) (offset t α j)) x ∧
    Stable (fun i => pieces s (r i) (offset t (β i) j)) u
      (pieces s (model t x) (offset t α j)) x := by
  have hn (i) (h : i ∈ s) : X (x+offset t α j) ≠ model t x i := offset_ne hi hx (hs i h)
  have hv := hu.ofReal.add (offset_limit hb t j)
  have hX : Tendsto (fun i => X (u i+offset t (β i) j)) atTop (𝓝 (X (x+offset t α j))) :=
    (show Continuous X by unfold X;fun_prop).continuousAt.tendsto.comp hv
  have he : ∀ᶠ i in atTop, ∀ k ∈ s, X (u i+offset t (β i) j) ≠ r i k := by
    rw [eventually_all_finset]
    exact fun k hk => ((hX.sub (hr k)).eventually_ne (sub_ne_zero.mpr (hn k hk))).mono (fun _ hi => sub_ne_zero.mp hi)
  refine ⟨pieces_reg hn,he.mono (fun i h => pieces_reg h),?_⟩
  rw [pieces_eval hn]
  have ht : Tendsto (fun i => ∑ k ∈ s, scatter (u i+offset t (β i) j) (r i k)) atTop
      (𝓝 (∑ k ∈ s, scatter (x+offset t α j) (model t x k))) := by
    apply tendsto_finsetSum
    intro k hk
    exact ((Complex.continuous_sinh.continuousAt.tendsto.comp hv).div_const 2).div
      (hX.sub (hr k)) (sub_ne_zero.mpr (hn k hk))
  exact ht.congr' (he.mono fun i h => (pieces_eval h).symm)

end XXZ.Step70.Smooth
end
