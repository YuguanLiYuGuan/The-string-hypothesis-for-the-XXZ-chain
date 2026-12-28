import XXZ.PhaseFourGAngleLightGeneric
import XXZ.PhaseFourGAngleLightVertical

/-! Step 70, step70_fusion.md (5) to (18).
Combine almost-everywhere pointwise convergence and a common
zero-free neighborhood. The finite reference angle is displaced
by u n. There is no rate assumption on that displacement. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential

variable {p : ℝ} [Fact (0 < p)] {F : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {θ r K : ℝ}

theorem secants_of_angles {P : AddCircle p → Prop} (hp : ∀ᵐ t ∂volume, P t)
    {H : ℝ → Prop} (hh : ∀ᶠ a in 𝓝 θ, H a)
    {A : ℝ → ℝ} {x D : ℝ} (hd : HasDerivAt A D 0)
    (ht : ∀ y : ℝ, P (↑(θ+y)) → H (θ+y) →
      Tendsto (fun n => sectionLog (F n) n x (u n+y)) atTop (𝓝 (A y))) :
    Secants F u x D := by
  refine ⟨A,hd,?_⟩
  intro δ hδ
  obtain ⟨y,hy,hy',hp₁,hh₁,hp₂,hh₂⟩ := secant_angles hp hδ hh
  refine ⟨y,hy,hy',ht y hp₁ hh₁,?_⟩
  rw [sub_eq_add_neg] at hp₂ hh₂
  simpa only [sub_eq_add_neg] using ht (-y) hp₂ hh₂

theorem vertical_of_angles {S : Set ℝ} (hc : IsCompact S) (hx : ∀ x ∈ S, 0 < x)
    (hr : 0 < r) (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ ball (x:ℂ) r, LogBound n K (F n) z)
    {P : AddCircle p → Prop} (hp : ∀ᵐ t ∂volume, P t)
    {H : ℝ → Prop} (hh : ∀ᶠ a in 𝓝 θ, H a)
    {g : ℝ → ℝ} (hg : ∀ x ∈ S, ContinuousAt g x)
    {A : ℝ → ℝ → ℝ} (hd : ∀ x : ℝ, 0 < x → HasDerivAt (A x) (g x) 0)
    (ht : ∀ᵐ x : ℝ, 0 < x → ∀ y : ℝ, P (↑(θ+y)) → H (θ+y) →
      Tendsto (fun n => sectionLog (F n) n x (u n+y)) atTop (𝓝 (A x y))) :
    TendstoUniformlyOn (fun n (x : ℝ) => verticalRate n (F n) x) g atTop S := by
  refine vertical_uniform hc hr hu hb hg ?_
  intro x hx' δ hδ
  obtain ⟨y,hy,hy',ht'⟩ := nearby_real ht (hx x hx') hδ
  exact ⟨y,hy,secants_of_angles hp hh (hd y hy') (ht' hy')⟩

/-- Both finite and limiting arguments may shift. Their difference
is exactly canceled before applying the convergence at a fixed angle. -/
theorem fixed_argument (V : ℕ → ℝ → ℝ → ℝ) (v : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 θ)) {S : Set ℝ} (hc : IsCompact S) (hx : ∀ x ∈ S, 0 < x)
    (hr : 0 < r)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ ball (x:ℂ) r, LogBound n K (F n) z)
    {P : AddCircle p → Prop} (hp : ∀ᵐ t ∂volume, P t)
    {H : ℝ → Prop} (hh : ∀ᶠ a in 𝓝 θ, H a)
    {g : ℝ → ℝ} (hg : ∀ x ∈ S, ContinuousAt g x)
    {A : ℝ → ℝ → ℝ} (hd : ∀ x : ℝ, 0 < x → HasDerivAt (A x) (g x) 0)
    (he : ∀ n x y, sectionLog (F n) n x y = V n x (y+v n))
    (ht : ∀ᵐ x : ℝ, 0 < x → ∀ y : ℝ, P (↑(θ+y)) → H (θ+y) →
      Tendsto (fun n => V n x (θ+y)) atTop (𝓝 (A x y))) :
    TendstoUniformlyOn (fun n (x : ℝ) => verticalRate n (F n) x) g atTop S := by
  have hu : Tendsto (fun n => θ-v n) atTop (𝓝 0) := by simpa using hv.const_sub θ
  refine vertical_of_angles hc hx hr hu hb hp hh hg hd ?_
  filter_upwards [ht] with x htx hpos y hy hz
  refine (htx hpos y hy hz).congr' (Eventually.of_forall fun n => ?_)
  change V n x (θ+y) = sectionLog (F n) n x (θ-v n+y)
  rw [he,show θ-v n+y+v n = θ+y by ring]

end XXZ.Step70.Angles.Potential
end
