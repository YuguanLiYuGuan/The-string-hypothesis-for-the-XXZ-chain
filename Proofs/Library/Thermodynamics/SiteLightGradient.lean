import XXZ.PhaseFourSiteLightUniform
import XXZ.PhaseFourSiteLightContact

/-! Step 69 §7. On the middle line both components of the
normalized logarithmic derivative are fixed. The tangential
component uses convergence of the values, the normal component
uses the first-order upper estimate on both sides. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single

def Directional (v : ℂ → ℝ) (g : ℂ → ℂ) (z : ℂ) :=
  ∀ w : ℂ, HasDerivAt (fun t : ℝ => v (z+t*w)) (g z*w).re 0

def Derivatives (V : ℕ → ℂ → ℝ) (G : ℕ → ℂ → ℂ) (S : Set ℂ) :=
  ∀ z ∈ S, ∃ r : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ w ∈ ball z r, Directional (V n) (G n) w

def Tangent (V : ℕ → ℂ → ℝ) (v : ℂ → ℝ) (g : ℂ → ℂ) (z w : ℂ) :=
  ∃ A : ℝ → ℝ, A 0 = v z ∧ HasDerivAt A (g z*w).re 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, UpperLimit (fun n => V n (z+t*w)) (A t)

variable {V : ℕ → ℂ → ℝ} {G : ℕ → ℂ → ℂ} {v : ℂ → ℝ} {g : ℂ → ℂ}
  {S : Set ℂ} {x : ℝ} {z w : ℂ}

theorem Directional.along (v : ℂ → ℝ) (g : ℂ → ℂ) (z w : ℂ) (t : ℝ)
    (h : Directional v g (z+t*w)) :
    HasDerivAt (fun s : ℝ => v (z+s*w)) (g (z+t*w)*w).re t := by
  have hh : HasDerivAt (fun s : ℝ => v (z+t*w+s*w)) (g (z+t*w)*w).re (t-t) := by
    rw [sub_self];exact h w
  have hc := hh.comp (h:=fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
  rw [mul_one] at hc
  have he : ((fun s : ℝ => v (z+t*w+s*w)) ∘ (fun y => y-t)) = fun s : ℝ => v (z+s*w) := by
    funext s
    simp only [Function.comp_apply,Complex.ofReal_sub]
    congr 1
    ring
  rwa [he] at hc

theorem Derivatives.control (hd : Derivatives V G S) (ho : Oscillation G S)
    (hz : z∈S) (hw : ‖w‖=1) (ε : ℝ) (he : 0<ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ t : ℝ, |t|<r →
      DifferentiableAt ℝ (fun s : ℝ => V n (z+s*w)) t ∧
      |deriv (fun s : ℝ => V n (z+s*w)) t - (G n z*w).re| < ε := by
  obtain ⟨r,hr,h₀⟩ := hd z hz
  obtain ⟨s,hs,h₁⟩ := ho z hz ε he
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [h₀,h₁] with n hn hm t ht
  have hi : dist (z+t*w) z = |t| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp ht
  have hv := Directional.along _ _ _ _ t (hn _ (mem_ball.mpr (hi.trans_lt h₂)))
  refine ⟨hv.differentiableAt,?_⟩
  rw [hv.deriv,←Complex.sub_re,←sub_mul]
  apply (Complex.abs_re_le_norm _).trans_lt
  rw [norm_mul,hw,mul_one,←dist_eq_norm]
  exact hm _ (mem_ball.mpr (hi.trans_lt h₃))

theorem Tangent.derivative (h : Tangent V v g z w) (hd : Derivatives V G S)
    (ho : Oscillation G S) (hz : z ∈ S) (hw : ‖w‖=1)
    (hc : Tendsto (fun n => V n z) atTop (𝓝 (v z))) :
    Tendsto (fun n => (G n z*w).re) atTop (𝓝 (g z*w).re) := by
  obtain ⟨A,hA,h₀,h₁⟩ := h
  exact derivative_control (F:=fun n t => V n (z+t*w)) h₀ (by simpa [hA] using hc)
    h₁ (hd.control ho hz hw)

theorem tangent_real (hd : Directional v g x)
    (hc : ∀ᶠ t : ℝ in 𝓝 x, Tendsto (fun n => V n t) atTop (𝓝 (v t))) :
    Tangent V v g x 1 := by
  refine ⟨fun t => v ((x:ℂ)+t*1),by simp,hd 1,?_⟩
  have he : Tendsto (fun t : ℝ => x+t) (𝓝 0) (𝓝 x) := by
    simpa using (continuousAt_id (x:=(0:ℝ))).const_add x |>.tendsto
  filter_upwards [he.eventually hc] with t ht
  simpa using UpperLimit.of_tendsto ht

theorem both_components (hd : Derivatives V G S) (ho : Oscillation G S)
    (hx : (x:ℂ)∈S) (hh : Directional v g x)
    (hc : ∀ᶠ t : ℝ in 𝓝 x, Tendsto (fun n => V n t) atTop (𝓝 (v t)))
    (hn : Tangent V v g x Complex.I) :
    Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
  have ht := (tangent_real hh hc).derivative hd ho hx norm_one hc.self_of_nhds
  have hv := hn.derivative hd ho hx Complex.norm_I hc.self_of_nhds
  simp only [mul_one] at ht
  simp only [Complex.mul_I_re] at hv
  have hm := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv.neg).mul_const Complex.I)
  simpa [Function.comp_def] using hm

end XXZ.Step70.Fusion.Band.Single
end

