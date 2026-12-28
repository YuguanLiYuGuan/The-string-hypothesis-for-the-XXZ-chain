import StringsIX.SampleIXMatrix
import StringsIX.ResonanceBasis
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! At a resonant value the scalar 1 - m vanishes on every line. First
pass to the limit on a spanning family to see that A a = 0. Then take
the difference quotient before passing to the limit on any one line.
The vectors only have to converge along one sequence.

We use HasDerivAt.tendsto_slope from leanprover-community/mathlib4,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0, Lean 4.36).
The Keldysh result in google-deepmind/formal-papers at da9b15ab
(Apache-2.0, Lean 4.37) concerns analytic matrix functions of a complex
variable. No code from that project is needed here. -/
noncomputable section
namespace XXZ.StringsIX.SampleIX
open Set Filter Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open Matrix
variable {ι κ : Type} [Fintype ι]

variable {A : ℝ → Matrix ι ι ℂ} {a : ℝ} {p : ℕ → ℝ} {m : ℝ → ℂ}
  {v : ℕ → ι → ℂ} {x : ι → ℂ} {r : ℕ → ℂ} {r₀ μ : ℂ}

theorem action_zero_of_limit
    (hd : ∀ i j, DifferentiableAt ℝ (fun b => A b i j) a)
    (hp : Tendsto p atTop (𝓝 a)) (hm : Tendsto (fun n => m (p n)) atTop (𝓝 1))
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 r₀))
    (he : ∀ᶠ n in atTop, A (p n) *ᵥ v n = ((1-m (p n))*r n) • v n) :
    A a *ᵥ x = 0 := by
  have h := ((tendsto_const_nhds (x := (1:ℂ))).sub hm).mul hr
  rw [sub_self,zero_mul] at h
  funext i
  have hL : Tendsto (fun n => (A (p n) *ᵥ v n) i) atTop (𝓝 ((A a *ᵥ x) i)) :=
    tendsto_finsetSum _ fun j _ =>
      ((hd i j).continuousAt.tendsto.comp hp).mul (tendsto_pi_nhds.mp hv j)
  have hR := h.mul (tendsto_pi_nhds.mp hv i)
  rw [zero_mul] at hR
  exact tendsto_nhds_unique_of_eventuallyEq hL hR (he.mono fun _ e => congrFun e i)

theorem action_quotient
    (hd : ∀ i j, DifferentiableAt ℝ (fun b => A b i j) a) (h₀ : A a = 0)
    (hp : Tendsto p atTop (𝓝[≠] a))
    (hm : Tendsto (fun b : ℝ => (m b-1)/((b:ℂ)-a)) (𝓝[≠] a) (𝓝 μ))
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 r₀))
    (he : ∀ᶠ n in atTop, A (p n) *ᵥ v n = ((1-m (p n))*r n) • v n) :
    entryDeriv A a *ᵥ x = (-μ*r₀) • x := by
  let D : ℕ → Matrix ι ι ℂ := fun n => ((p n:ℂ)-a)⁻¹ • A (p n)
  have hD (i j : ι) : Tendsto (fun n => D n i j) atTop (𝓝 (entryDeriv A a i j)) := by
    refine ((hd i j).hasDerivAt.tendsto_slope.comp hp).congr fun n => ?_
    simp only [Function.comp_apply,slope_def_module,h₀,Matrix.zero_apply,sub_zero,
      real_smul,ofReal_inv,ofReal_sub,D,Matrix.smul_apply,smul_eq_mul]
  have hL : Tendsto (fun n => D n *ᵥ v n) atTop (𝓝 (entryDeriv A a *ᵥ x)) :=
    tendsto_pi_nhds.mpr fun i =>
      tendsto_finsetSum _ fun j _ => (hD i j).mul (tendsto_pi_nhds.mp hv j)
  refine tendsto_nhds_unique_of_eventuallyEq hL (((hm.comp hp).neg.mul hr).smul hv) ?_
  filter_upwards [he] with n e
  change (((p n:ℂ)-a)⁻¹ • A (p n)) *ᵥ v n = (-((m (p n)-1)/((p n:ℂ)-a))*r n) • v n
  rw [Matrix.smul_mulVec,e,smul_smul,div_eq_mul_inv]
  congr 1
  ring

/-- The same identity holds simultaneously on the limiting basis. -/
theorem action_on_span {V : ℕ → κ → ι → ℂ} {B : κ → ι → ℂ}
    {R : ℕ → κ → ℂ} {S : κ → ℂ}
    (hd : ∀ i j, DifferentiableAt ℝ (fun b => A b i j) a)
    (hp : Tendsto p atTop (𝓝[≠] a)) (hm : Tendsto (fun n => m (p n)) atTop (𝓝 1))
    (hdm : Tendsto (fun b : ℝ => (m b-1)/((b:ℂ)-a)) (𝓝[≠] a) (𝓝 μ))
    (hb : Submodule.span ℂ (Set.range B) = ⊤)
    (hv : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (B i)))
    (hr : ∀ i, Tendsto (fun n => R n i) atTop (𝓝 (S i)))
    (he : ∀ i, ∀ᶠ n in atTop, A (p n) *ᵥ V n i = ((1-m (p n))*R n i) • V n i) :
    A a = 0 ∧ ∀ i, entryDeriv A a *ᵥ B i = (-μ*S i) • B i := by
  classical
  have h₀ : A a = 0 := by
    have hz (i : κ) : A a *ᵥ B i = (0:ℂ) • B i := by
      rw [zero_smul]
      exact action_zero_of_limit hd (hp.mono_right nhdsWithin_le_nhds) hm (hv i) (hr i) (he i)
    simpa only [zero_smul] using Resonance.scalar_on_span hb hz
  exact ⟨h₀,fun i => action_quotient hd h₀ hp hdm (hv i) (hr i) (he i)⟩

#print axioms XXZ.StringsIX.SampleIX.action_zero_of_limit
#print axioms XXZ.StringsIX.SampleIX.action_quotient
#print axioms XXZ.StringsIX.SampleIX.action_on_span
end XXZ.StringsIX.SampleIX
end
