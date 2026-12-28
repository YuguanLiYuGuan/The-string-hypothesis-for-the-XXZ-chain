import StringsIX.SpinImpSupport

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Pass
namespace Charge.Fast
variable {A : ℂ} {W : Q.Weights} {m : ℕ}
structure Jet (F : ℝ → ℂ → ℂ) (v d : ℂ) : Prop where
  diff : ∀ r, DifferentiableAt ℂ (F r) 0
  value : Tendsto (fun r => F r 0) atTop (𝓝 v)
  first : Tendsto (fun r => deriv (F r) 0) atTop (𝓝 d)

variable {F G : ℝ → ℂ → ℂ} {v w d e : ℂ}

theorem constant (x : ℂ) : Jet (fun _ _ => x) x 0 :=
  ⟨fun _ => differentiableAt_const _,tendsto_const_nhds,
    by simp only [deriv_const]; exact tendsto_const_nhds⟩

theorem Jet.add (h : Jet F v d) (k : Jet G w e) :
    Jet (fun r a => F r a + G r a) (v+w) (d+e) := by
  refine ⟨fun r => (h.diff r).add (k.diff r),h.value.add k.value,?_⟩
  exact (h.first.add k.first).congr fun r => (deriv_fun_add (h.diff r) (k.diff r)).symm

theorem Jet.mul (h : Jet F v d) (k : Jet G w e) :
    Jet (fun r a => F r a * G r a) (v*w) (d*w+v*e) := by
  refine ⟨fun r => (h.diff r).mul (k.diff r),h.value.mul k.value,?_⟩
  exact ((h.first.mul k.value).add (h.value.mul k.first)).congr
    fun r => (deriv_fun_mul (h.diff r) (k.diff r)).symm

theorem Jet.adjust (h : Jet F v d) (hf : ∀ r a, F r a = G r a) (hv : v = w) (hd : d = e) :
    Jet G w e := by
  rwa [← funext (fun r => funext (hf r)),←hv,←hd]

theorem Jet.sub (h : Jet F v d) (k : Jet G w e) :
    Jet (fun r a => F r a - G r a) (v-w) (d-e) := by
  refine ⟨fun r => (h.diff r).sub (k.diff r),h.value.sub k.value,?_⟩
  exact (h.first.sub k.first).congr fun r => (deriv_fun_sub (h.diff r) (k.diff r)).symm

theorem vanishes {z : ℝ → ℂ} (hz : Tendsto z atTop (𝓝 0)) : Jet (fun r _ => z r) 0 0 :=
  ⟨fun _ => differentiableAt_const _,hz,
    by simp only [deriv_const]; exact tendsto_const_nhds⟩

#print axioms Jet.mul
#print axioms Jet.adjust
end Charge.Fast
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
