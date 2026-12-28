import AFOIrrL1
import AFRIrrational

/-! Annals 3a95ccfe, 08_easyplane.tex:662–671. The compactness proof, stated
for any representatives satisfying the equations in every reached row. -/

noncomputable section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Main
open Plane Plane.IrrCompact

theorem from_compacts {F : ℕ → ℝ →ᵇ ℝ} {f : ℝ →ᵇ ℝ}
    (hc : ConvOnCompacts F f) {G : ℕ → ℝ → ℝ} (he : ∀ᶠ n in atTop, G n = F n) :
    TendstoLocallyUniformly G f atTop := by
  have hu : TendstoLocallyUniformly (fun n x => F n x) f atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hc
  exact hu.congr_inseparable (he.mono fun _ hn x => .of_eq (congrFun hn.symm x))

theorem from_integrals {F : ℕ → ℝ →ᵇ ℝ} {f : ℝ →ᵇ ℝ}
    (hc : Tendsto (fun n => ∫ x, |F n x - f x|) atTop (𝓝 0))
    {G : ℕ → ℝ → ℝ} (he : ∀ᶠ n in atTop, G n = F n) :
    Tendsto (fun n => ∫ x, |G n x - f x|) atTop (𝓝 0) :=
  hc.congr' (he.mono fun n hn => by dsimp only; rw [hn])

/-- Each fixed row is eventually ordinary. Its four functions converge
locally uniformly, and all three densities also converge in L¹. -/
theorem irrational_compactness {α b z : ℝ} (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
    {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) b z (l n) (T n) (H n))
    {l₀ T₀ H₀ : ℕ → ℝ → ℝ} (hS₀ : Equil α b z l₀ T₀ H₀) {j : ℕ} (hj : 1 ≤ j) :
    Reached α (j+1) ∧ (∀ᶠ n in atTop, Reached (a n) (j+1)) ∧
    TendstoLocallyUniformly (fun n => l n j) (l₀ j) atTop ∧
    TendstoLocallyUniformly (fun n => T n j) (T₀ j) atTop ∧
    TendstoLocallyUniformly (fun n => H n j) (H₀ j) atTop ∧
    TendstoLocallyUniformly (fun n => rhoP (a n) z (l n) (T n) j) (rhoP α z l₀ T₀ j) atTop ∧
    Tendsto (fun n => ∫ x, |T n j x - T₀ j x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |H n j x - H₀ j x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |rhoP (a n) z (l n) (T n) j x - rhoP α z l₀ T₀ j x|) atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h.le hi
  have hr₀ : Reached α (j+1) :=
    (reached_iff h0 h.le _).mpr (by rw [← hL.eq_len]; exact le_top)
  have hr' := row_reached hL ha0 ha2 ha j
  have hr := (row_reached hL ha0 ha2 ha (j+1)).mono fun n hn =>
    (reached_iff (ha0 n) (ha2 n) _).mpr hn.le
  obtain ⟨hl,ht,hh,hp,it,ih,ip⟩ := local_and_l1 hL ha0 ha2 ha b z hj
  obtain ⟨el,et,eh⟩ := hS₀.eq_lib h0 h.le hj (by rw [← hL.eq_len]; exact le_top)
  have e := hr'.mono fun n hn => (hS n).eq_lib (ha0 n) (ha2 n) hj hn.le
  have el' : ∀ᶠ n in atTop, l n j =
      (fun x => lP0 α z j + (dev (a n) b z j).fn x) := by
    filter_upwards [e, hL.inf.agree h.le ha ha2 j] with n hn hg
    funext x
    rw [hn.1, lE_apply, hg.lP0_eq (hL.inf.d_pos h.le j)]
  have et' : ∀ᶠ n in atTop, T n j = (tot (a n) b z j).fn := e.mono fun _ hn => hn.2.1
  have eh' : ∀ᶠ n in atTop, H n j = (hole (a n) b z j).fn := e.mono fun _ hn => hn.2.2
  have ep' : ∀ᶠ n in atTop, rhoP (a n) z (l n) (T n) j = (particles (a n) b z j).fn := by
    filter_upwards [hr, et', eh'] with n hn hn' hn''
    rw [rhoP_eq_sub_of_reached_succ (hS n) hj hn, hn', hn'']
    rfl
  have hc : ConvOnCompacts
      (fun n => BoundedContinuousFunction.const ℝ (lP0 α z j) + (dev (a n) b z j).fn)
      (lE α b z j) := by
    unfold ConvOnCompacts at hl ⊢
    exact hl.const_add (BoundedContinuousFunction.const ℝ (lP0 α z j)).toContinuousMap
  rw [rhoP_eq_sub_of_reached_succ hS₀ hj hr₀, el, et, eh]
  exact ⟨hr₀, hr, from_compacts hc el', from_compacts ht et', from_compacts hh eh',
    from_compacts hp ep', from_integrals it et', from_integrals ih eh', from_integrals ip ep'⟩

#print axioms from_compacts
#print axioms from_integrals
#print axioms irrational_compactness
end XXZ.AnnalsGibbs.TBA.Main
end
