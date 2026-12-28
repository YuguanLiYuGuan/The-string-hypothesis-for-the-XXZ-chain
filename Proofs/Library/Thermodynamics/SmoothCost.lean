import XXZ.PhaseFourSmoothSequence

/-! Convergence of the entire bounded correction before a compactness
argument takes the supremum over the selected centres. -/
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


theorem correction_seq (hi : Irrational α) (hx : 0 < x)
    (hu : Tendsto u atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 α))
    (hr : ∀ j, Tendsto (fun i => r i j) atTop (𝓝 (model t x j)))
    (hH : Tendsto H atTop (𝓝 (x:ℂ))) (hB : Tendsto B atTop (𝓝 (x:ℂ)))
    (h₁ : ∀ i, X (H i+offset t (β i) t.u) = r i (stop t))
    (h₂ : ∀ i, X (B i+offset t (β i) 1) = r i (start t)) :
    (∀ᶠ i in atTop, Core t (r i) (β i) (u i) (H i) (B i)) ∧
    Tendsto (fun i => rem t (r i) (β i) (u i) (H i) (B i)) atTop
      (𝓝 (rem t (model t x) α x x x)) := by
  have h₀ := (pieces_seq hi hx hu hb hr 0 univ (fun j _ => Nat.zero_ne_add_one _)).2
  have h₃ := (pieces_seq hi hx hu hb hr (t.u+1) univ (fun j _ => by omega)).2
  have hg₁ := pieces_seq hi hx hu hb hr 1 (univ.erase (start t)) (by
    intro j hj he
    exact (ne_of_mem_erase hj) (Fin.ext (show j.val=0 by omega)))
  have hg₂ := pieces_seq hi hx hu hb hr t.u (univ.erase (stop t)) (by
    intro j hj he
    exact (ne_of_mem_erase hj) (Fin.ext (show j.val=t.u-1 by omega)))
  have hf₁ := chord_seq hx hu hb hB t 1
  have hf₂ := chord_seq hx hu hb hH t t.u
  have hm := hf₁.2.mul hg₁.2 hf₁.1 hg₁.1
  have hn := hf₂.2.mul hg₂.2 hf₂.1 hg₂.1
  constructor
  · filter_upwards [h₀.1,hm.1,hn.1,h₃.1] with i hv hm hn hw
    exact ⟨hv,hm,hn,hw,h₂ i,h₁ i⟩
  exact (((((loc_cost hx hu hb t t.u).sub (loc_cost hx hu hb t 0)).add
    h₀.2).add hm.2).sub hn.2).sub h₃.2

def Close (t : Extension α) (a x : ℝ) (r : Fin t.u → ℂ) (H B : ℂ) (δ : ℝ) :=
  ‖H-x‖ ≤ δ ∧ ‖B-x‖ ≤ δ ∧
  (∀ j, ∃ z : ℂ, ‖z-pos t a x j.val‖ ≤ δ ∧ r j = X z) ∧
  X (H+offset t a t.u) = r (stop t) ∧ X (B+offset t a 1) = r (start t)

theorem cost_seq (hi : Irrational α) (hx : 0 < x)
    (hu : Tendsto u atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 α))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ i, Close t (β i) (u i) (r i) (H i) (B i) (δ i)) :
    (∀ᶠ i in atTop, Core t (r i) (β i) (u i) (H i) (B i)) ∧
    Tendsto (fun i => rem t (r i) (β i) (u i) (H i) (B i)) atTop
      (𝓝 (rem t (model t x) α x x x)) := by
  have lim {z w : ℕ → ℂ} {y : ℂ} (hw : Tendsto w atTop (𝓝 y))
      (he : ∀ i, ‖z i-w i‖ ≤ δ i) : Tendsto z atTop (𝓝 y) := by
    have h₁ : Tendsto (fun i => z i-w i) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall he) hd
    simpa only [sub_add_cancel,zero_add] using h₁.add hw
  refine correction_seq hi hx hu hb ?_ (lim hu.ofReal fun i => (h i).1)
    (lim hu.ofReal fun i => (h i).2.1) (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2)
  intro j
  choose z he hz using fun i => (h i).2.2.1 j
  have hp : Tendsto (fun i => pos t (β i) (u i) j.val) atTop
      (𝓝 (pos t α x j.val)) := hu.ofReal.add (offset_limit hb t (j.val+1))
  apply ((show Continuous X by unfold X;fun_prop).continuousAt.tendsto.comp
      (lim hp he)).congr'
  exact Eventually.of_forall fun i => (hz i).symm

end XXZ.Step70.Smooth
end
