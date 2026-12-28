import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The order of specialization in §5. The vectors need only converge
on a punctured parameter set. No eigenvector derivative appears. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Matrix Filter
open scoped Topology
variable {ι : Type} [Fintype ι]

theorem eigen_limit {a : ℂ} {l : Filter ℂ} [l.NeBot] (h : l ≤ 𝓝[≠] a)
    {E : ℂ → Matrix ι ι ℂ} {T : Matrix ι ι ℂ}
    {m P : ℂ → ℂ} {μ p : ℂ} {ψ : ℂ → ι → ℂ} {v : ι → ℂ}
    (he : E a = 0) (hm : m a = 1)
    (de : ∀ i j, HasDerivAt (fun z => E z i j) (T i j) a)
    (dm : HasDerivAt m μ a)
    (hv : ∀ j, Tendsto (fun z => ψ z j) l (𝓝 (v j)))
    (hp : Tendsto P l (𝓝 p))
    (hs : ∀ᶠ z in l, E z *ᵥ ψ z = ((1-m z)*P z) • ψ z) :
    T *ᵥ v = (-μ * p) • v := by
  have ht (i j : ι) : Tendsto (fun z => (z-a)⁻¹ * E z i j) l (𝓝 (T i j)) := by
    apply ((de i j).tendsto_slope.mono_left h).congr
    intro z
    simp only [slope_def_module,he,Matrix.zero_apply,sub_zero,smul_eq_mul]
  have hm' : Tendsto (fun z => -((z-a)⁻¹ * (m z-1))) l (𝓝 (-μ)) := by
    simpa only [slope_def_module,hm,smul_eq_mul] using (dm.tendsto_slope.mono_left h).neg
  ext i
  have hl := tendsto_finsetSum Finset.univ (fun j _ => (ht i j).mul (hv j))
  have hr := (hm'.mul hp).mul (hv i)
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [hs] with z hz
  have hh := congrFun hz i
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at hh
  simp only [mul_assoc,← Finset.mul_sum]
  rw [hh]
  ring

theorem normalized {α : Type*} {l : Filter α} {u b : α → ℂ} {c p : ℂ} (hc : c ≠ 0)
    (hu : Tendsto u l (𝓝 1))
    (he : Tendsto (fun x => c*(u x*b x - p)) l (𝓝 0)) : Tendsto b l (𝓝 p) := by
  have ha := ((he.const_mul c⁻¹).add_const p).div hu one_ne_zero
  rw [mul_zero,zero_add,div_one] at ha
  apply ha.congr'
  filter_upwards [hu.eventually_ne one_ne_zero] with x hx
  rw [Pi.div_apply,inv_mul_cancel_left₀ hc,sub_add_cancel,mul_div_cancel_left₀ _ hx]

#print axioms eigen_limit
#print axioms normalized
end XXZ.StringsIX.Boundary
end
