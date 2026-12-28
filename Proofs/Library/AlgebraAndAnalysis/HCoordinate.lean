import XXZ.Paper93BHTangent
/-! Appendix A.3. Vary the actual coefficient by u, using any choice of
a root of -u. The derivative is independent of that choice. -/
noncomputable section
open Complex Filter Metric
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step37 Step37.FcWronskian Step61.Site
variable {n : ℕ} {k : Index n}

theorem branch_parameter {d : ℕ} (hd : 0 < d) :
    ∃ r : ℂ → ℂ, (∀ u, -(r u)^d = u) ∧ r 0 = 0 ∧
      Tendsto r (𝓝[≠] 0) (𝓝[≠] 0) ∧ ContinuousAt r 0 := by
  choose r hr using fun u : ℂ => IsAlgClosed.exists_pow_nat_eq (-u) hd
  have hz : r 0 = 0 := by
    by_contra h
    exact pow_ne_zero d h (by rw [hr,neg_zero])
  have ht : ContinuousAt r 0 := by
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨ε^d,by positivity,fun u hu => ?_⟩
    rw [hz,dist_zero_right]
    have hh : ‖r u‖^d < ε^d := by rw [←norm_pow,hr,norm_neg];simpa using hu
    exact lt_of_not_ge fun a => hh.not_ge (pow_le_pow_left₀ he.le a _)
  refine ⟨r,fun u => by rw [hr,neg_neg],hz,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,ht⟩
  · simpa only [hz] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht' h
  have hh := hr t
  rw [show r t = 0 from h,zero_pow hd.ne'] at hh
  exact ht' (neg_eq_zero.mp hh.symm)

def Realizes (Z : FcSite n → Index n → FcMat n) (k : Index n) (w y : Index n → ℂ) :=
  ∃ (θ : ℂ → FcSite n) (x : ℂ → Index n → ℂ), θ 0 = 0 ∧ ContinuousAt θ 0 ∧
    (∀ u, fcSiteCoordinates n (θ u) = Pi.single k u) ∧ x 0 = w ∧ HasDerivAt x y 0 ∧
    ∀ᶠ u in 𝓝 0, IsLine (Z (θ u)) (x u)

theorem realize {Z : FcSite n → Index n → FcMat n} {w y : Index n → ℂ}
    {θ : ℂ → FcSite n} {x : ℂ → Index n → ℂ}
    (hθ : ContinuousAt θ 0) (h0 : θ 0 = 0)
    (he : ∀ t, fcSiteCoordinates n (θ t) = Pi.single k (-(t^fcDirectionDegree k)))
    (hx : x 0 = w) (hl : ∀ᶠ t in 𝓝 (0:ℂ), IsLine (Z (θ t)) (x t))
    (hd : Tendsto (fun t : ℂ => (-(t^fcDirectionDegree k))⁻¹ • (x t - w))
      (𝓝[≠] 0) (𝓝 y)) : Realizes Z k w y := by
  obtain ⟨r,hr,hz,ht,hc⟩ := branch_parameter (fcDirectionDegree_pos k)
  refine ⟨θ ∘ r,x ∘ r,by simp [hz,h0],hθ.comp_of_eq hc hz,fun u => by simp only [Function.comp_apply,he,hr],
    by simp [hz,hx],?_,(show Tendsto r (𝓝 0) (𝓝 0) by simpa only [hz] using hc.tendsto).eventually hl⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hd.comp ht).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,slope_def_module,hr,hz,hx,sub_zero]

end XXZ.Paper93B.H

