import XXZ.PhaseThreePrimitiveGerm
import Mathlib.LinearAlgebra.Lagrange

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionFrozenPolynomialLimit (interpolate), FusionPhysicalTerminalTelescope (Good to nonzero_layer). Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Polynomial Filter Set Topology
namespace XXZ.FusionFrozenPolynomialLimit

/-- The exceptional spectral parameters can be discarded before taking
the limit. The degree bound is for the fixed chain only. -/
theorem interpolate {T:Type*} {l:Filter T} [NeBot l] {S:Set ℂ} (hs:S.Infinite)
    {H:T→ℂ[X]} {d:ℕ} (deg:∀ᶠ t in l,(H t).natDegree≤d) {F:ℂ→ℂ}
    (lim:∀z∈S,Tendsto (fun t=>(H t).eval z) l (𝓝 (F z))) :
    ∃P:ℂ[X],∀z∈S,P.eval z=F z := by
  classical
  letI:Infinite S:=hs.to_subtype
  let e:=Infinite.natEmbedding S
  let v (i:Fin (d+1)):ℂ:=(e i.val).val
  have hv:Function.Injective v:=fun a b eq=>Fin.ext (e.injective (Subtype.ext eq))
  let P:=Lagrange.interpolate Finset.univ v (fun i=>F (v i))
  refine ⟨P,fun z hz=>?_⟩
  have eq:∀ᶠ t in l,H t=Lagrange.interpolate Finset.univ v (fun i=>(H t).eval (v i)):=by
    filter_upwards [deg] with t ht
    apply Lagrange.eq_interpolate hv.injOn
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le ht)
  have interp:Tendsto (fun t=>(H t).eval z) l (𝓝 (P.eval z)) := by
    let B (i:Fin (d+1)):ℂ:=(Lagrange.basis Finset.univ v i).eval z
    have a:=tendsto_finsetSum Finset.univ (fun i _=>(lim (v i) (e i.val).property).mul_const (B i))
    have ev (c:Fin (d+1)→ℂ):(Lagrange.interpolate Finset.univ v c).eval z=∑i,c i*B i:=by
      simp [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,B]
    change Tendsto _ l (𝓝 ((Lagrange.interpolate Finset.univ v (fun i=>F (v i))).eval z))
    rw [ev]
    apply a.congr'
    filter_upwards [eq] with t ht
    exact ((congrArg (fun Q:ℂ[X]=>Q.eval z) ht).trans (ev _)).symm
  exact tendsto_nhds_unique interp (lim z hz)

end XXZ.FusionFrozenPolynomialLimit

namespace XXZ.FusionPhysicalTerminalTelescope
open Finset Filter Topology FusionPhysicalFrozenRows
variable {I : Type*} [Fintype I] {b : I → ℂ} {f : I → ℤ}
def Good (b:I→ℂ) (y:ℂ):Prop :=
  y≠0 ∧ y+1≠0 ∧ (∀i,y≠b i) ∧ (∀i,y⁻¹≠b i)

theorem infinite_good (b:I→ℂ) : Set.Infinite {y:ℂ|Good b y}:=by
  classical
  let K:Finset ℂ:=insert 0 (insert (-1) ((univ.image b) ∪ (univ.image (fun i=>(b i)⁻¹))))
  apply (K.finite_toSet.infinite_compl).mono
  intro y hy
  change y∉K at hy
  simp only [K,Finset.mem_insert,Finset.mem_union,not_or] at hy
  refine ⟨hy.1,fun z=>hy.2.1 (by linear_combination z),?_,?_⟩
  · intro i eq
    exact hy.2.2.1 (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  · intro i eq
    exact hy.2.2.2 (mem_image.mpr ⟨i,mem_univ _,by rw [←eq,inv_inv]⟩)

theorem nonzero_layer (nz:∀i,b i≠0) {y:ℂ} (ny:y≠0) (avoid:∀i,y≠b i) (e:ℤ):
    layer f b e y≠0:=by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold FusionPhysicalFrozenRows.factor
  split_ifs <;> first | exact neg_ne_zero.mpr (nz i) | exact ny | exact sub_ne_zero.mpr (avoid i)

end XXZ.FusionPhysicalTerminalTelescope
