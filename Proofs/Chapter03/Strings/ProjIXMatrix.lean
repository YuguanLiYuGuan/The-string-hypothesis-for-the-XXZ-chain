import StringsIX.ProjIXLimit
import StringsIX.ImpTrace
import Mathlib.Analysis.Matrix.Normed

/-! Limit of a projected trace after normalization by the continued
eigenvalue. The projection fixes the initial eigenvector, not
necessarily its continuation. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open AnnalsGibbs.Distinct.ColumnTrace Reduction Filter Matrix
open scoped Topology Matrix.Norms.Operator
set_option maxHeartbeats 580000
variable {E J : Type} [TopologicalSpace E] [Zero E] [Fintype J] [DecidableEq J]
  {A : E → Matrix J J ℂ} {v : E → J → ℂ} {x : J} {D : Matrix J J ℂ}

omit [DecidableEq J] in
theorem rest_equation {a : Matrix J J ℂ} {q : J → ℂ} (h : a *ᵥ q = q) :
    a * (a - rest x q a) = a - rest x q a := by
  rw [rest,sub_sub_cancel,mul_vecMulVec,h]

theorem projected_trace (ha : ContinuousAt A 0) (hv : ContinuousAt v 0)
    (he : ∀ᶠ p in 𝓝 0, A p *ᵥ v p = v p)
    (hx : v 0 x = 1) (hd : D *ᵥ v 0 = v 0)
    (h0 : Tendsto (fun n : ℕ => rest x (v 0) (A 0) ^ n) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × E => Matrix.trace (A p.2 ^ p.1 * D))
      (atTop ×ˢ 𝓝 0) (𝓝 1) := by
  let B := fun p => rest x (v p) (A p)
  have hb : ContinuousAt B 0 := by
    apply ha.sub
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have ha' : Tendsto (fun p => A p x j) (𝓝 0) (𝓝 (A 0 x j)) :=
      ((continuous_id.matrix_elem x j).continuousAt.tendsto.comp ha)
    exact (tendsto_pi_nhds.mp hv i).mul ha'
  have hc : Continuous (fun w : Matrix J J ℂ => Matrix.trace (w*D)) :=
    (continuous_id.matrix_mul continuous_const).matrix_trace
  have ht := projected_limit (ha.tendsto.comp (tendsto_snd (f:=atTop (α:=ℕ))))
    (hb.tendsto.comp tendsto_snd) (tendsto_snd.eventually
      (he.mono (fun _ h => rest_equation (x:=x) h))) h0 tendsto_fst
  have hu := hc.continuousAt.tendsto.comp ht
  have hm : Tendsto (fun n : ℕ => (n,(0:E))) atTop (atTop ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hr := hc.continuousAt.tendsto.comp h0
  simp only [Function.comp_def,zero_mul,Matrix.trace_zero] at hr
  have hs := (tendsto_const_nhds (x:=(1:ℂ))).add hr
  rw [add_zero] at hs
  have hy : Tendsto (fun n : ℕ => Matrix.trace (A 0 ^ n * D)) atTop (𝓝 1) := by
    apply hs.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [splitting (A:=A 0) (D:=D) (x:=x) (a:=1) (b:=1) hx (by rw [he.self_of_nhds,one_smul])
      (by rw [hd,one_smul]) hn,one_pow,one_mul]
  rw [← tendsto_nhds_unique (hu.comp hm) hy]
  exact hu

#print axioms rest_equation
#print axioms projected_trace
end XXZ.StringsIX.Projected
end
