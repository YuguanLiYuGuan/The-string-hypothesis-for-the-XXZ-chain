import XXZ.PhaseFourDetFixedBounds
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Fill the removable matrix coefficient at the rational angle. The
maximum principle is applied in operator norm, preserving the bound
even for coefficients next to the leading term. -/
noncomputable section
open Complex Matrix Filter Finset Metric Bornology
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node.Fine
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free Orbit Chart
  Fixed.Comparison Arithmetic.Axis Step65.Orbits
variable {n m d : ℕ} {O : Mat n} {H M : ℂ → FcMat n}

theorem matrix_bound (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (j : Fin n)
    (ha : Entry M (angle d m))
    (he : ∃ N, RealAction (value m (.inl j)) N ∧ N =ᶠ[𝓝[≠] angle d m] M) :
    ‖M (angle d m)‖ ≤ base n ^ (n-j.val) := by
  let α := angle d m
  have hn' : 0 < n := by omega
  have hp := radius_pos hn'
  obtain ⟨P,hr,hel⟩ := regular_read n
  obtain ⟨N,hN,hM⟩ := he
  have hh : branch P m (.inl j) =ᶠ[𝓝[≠] α] M :=
    ((real hr m (.inl j)).unique hN α).trans hM
  have hv (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hne : z ≠ α) : ∀ θ, Eligible P z θ := by
    have hu := pivots hm hn hd hz hne
    exact hel z hu.sinh_ne (pivot_all hu)
  let f (z : ℂ) := if z=α then M α else branch P m (.inl j) z
  have heq : f =ᶠ[𝓝 α] M := by
    apply eventually_nhdsWithin_iff.mp at hh
    filter_upwards [hh] with z hz
    by_cases he : z=α
    · simp [f,he]
    rw [show f z=branch P m (.inl j) z by simp [f,he],hz he]
  have hD : DifferentiableOn ℂ f (closedBall α (radius n)) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hne : z=α
    · subst z
      exact (mat_diff (M:=M) fun s t => (ha s t).differentiableAt).congr_of_eventuallyEq heq
    rw [mem_closedBall,dist_eq_norm] at hz
    apply (mat_diff (M:=branch P m (.inl j)) fun s t =>
      (analytic (hv z hz hne 0) m (.inl j) s t).differentiableAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hne] with y hy using ite_eq_right hy
  rw [←heq.eq_of_nhds]
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hD.diffContOnCl_ball subset_rfl) ?_ (subset_closure (mem_ball_self hp))
  intro z hz
  have h := mem_sphere.mp (frontier_ball_subset_sphere hz)
  rw [dist_eq_norm] at h
  have hne := sub_ne_zero.mp (norm_pos_iff.mp (h.trans_gt hp))
  have he : f z=first P z j.val := by
    simp [f,hne,branch,scaleMatrix,first,sequence,j.isLt]
  rw [he]
  exact descend hm hn hd h hr (hv z h.le hne 0) _ j.isLt.le

theorem eigen_bound {U A : FcMat n} {x : Word n → ℂ} (ho : Uᵀ*U=1)
    (h : A*U=U*diagonal x) (i : Word n) : ‖x i‖ ≤ ‖A‖ := by
  let v := fun j => U j i
  have hv : v ≠ 0 := by
    intro he
    have hh : (Uᵀ*U) i i=1 := by rw [ho,one_apply_eq]
    simp only [Matrix.mul_apply,transpose_apply] at hh
    change ∑ j, v j * v j=1 at hh
    simp [he] at hh
  have he : A *ᵥ v=x i • v := by
    funext j
    change (A*U) j i=x i*U j i
    rw [h,mul_diagonal,mul_comm]
  have hh := Matrix.linfty_opNorm_mulVec A v
  rw [he,norm_smul] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hv)

theorem coefficient (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    {A B : Word n → ℂ → Polynomial ℂ} {τ : Word n → ℂ → ℂ → ℂ}
    (h : Homogeneous n m d O H A B τ) (i : Word n) (j : Fin n) :
    ‖(A i (angle d m)).coeff j.val‖ ≤ base n ^ (n-j.val) := by
  let a := fun i z => (A i z).coeff j.val
  have hr : Recovered H (angle d m) (value m (.inl j)) a := by
    rw [show value (n:=n) m (.inl j) = fun p => p.w (.inl j) from by
      funext p;rw [value,Sum.elim_inl,one_mul]]
    exact h.first j
  let α := angle d m
  let W := along H
  let U := toComplex O
  let M := localMatrix H a
  have hw : W α=U := by unfold W U α along;rw [←center_eq,h.frame.at_center]
  have hu : Uᵀ*U=1 := orthog_complex h.frame.ortho
  have he : M α*U=U*diagonal (fun i => a i α) := by rw [←hw];exact hr.action.self_of_nhds
  exact (eigen_bound hu he i).trans (matrix_bound hm hn hd j hr.regular hr.continuation)

end XXZ.Step61.Site.Node.Fine

end

noncomputable section
open Complex Finset Polynomial
open scoped NNReal
namespace XXZ.Step61.Site.Node.Fine
open Step33 Step34 Step37 Step60.Fusion Orbit Chart
variable {n m d : ℕ} {O : Mat n} {H : ℂ → FcMat n}

theorem root_of_coeff {K : ℝ} (hk : 0 < K) {Q : Polynomial ℂ}
    (hm : Q.Monic) (hc : ∀ j, j < Q.natDegree → ‖Q.coeff j‖ ≤ K ^ (Q.natDegree-j))
    {x : ℂ} (hx : Q.IsRoot x) : ‖x‖ < 2*K := by
  let a := (K:ℂ)⁻¹
  have ha : ‖a‖=K⁻¹ := by rw [show a=(K:ℂ)⁻¹ by rfl,norm_inv,norm_real,
    Real.norm_eq_abs,abs_of_pos hk]
  have h₀ : (Q.scaleRoots a).Monic := (monic_scaleRoots_iff a).2 hm
  have h₁ : (Q.scaleRoots a).IsRoot (a*x) := by
    rw [IsRoot,scaleRoots_eval_mul,hx,mul_zero]
  have hb : (Q.scaleRoots a).cauchyBound ≤ 2 := by
    rw [cauchyBound,h₀.leadingCoeff,nnNorm_one,div_one,show (2:ℝ≥0)=1+1 by norm_num]
    refine add_le_add (Finset.sup_le fun j hj => ?_) le_rfl
    rw [mem_range,natDegree_scaleRoots] at hj
    rw [←NNReal.coe_le_coe]
    change ‖(Q.scaleRoots a).coeff j‖ ≤ 1
    rw [coeff_scaleRoots,norm_mul,norm_pow,ha,inv_pow,mul_inv_le_iff₀ (by positivity),one_mul]
    exact hc j hj
  have he : ‖a*x‖ < 2 := by
    exact_mod_cast (h₁.norm_lt_cauchyBound h₀.ne_zero).trans_le hb
  rw [norm_mul,ha,inv_mul_lt_iff₀ hk,mul_comm K] at he
  exact he

theorem root (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    {A B : Word n → ℂ → Polynomial ℂ} {τ : Word n → ℂ → ℂ → ℂ}
    (h : Homogeneous n m d O H A B τ) (i : Word n)
    (hA : (A i (angle d m)).Monic) (hN : (A i (angle d m)).natDegree=n)
    {x : ℂ} (hx : (A i (angle d m)).IsRoot x) : ‖x‖ < 2*base n := by
  have hp : 0 < n := by omega
  apply root_of_coeff (by unfold base;positivity) hA _ hx
  rw [hN]
  exact fun j hj => coefficient hm hn hd h i ⟨j,hj⟩

end XXZ.Step61.Site.Node.Fine
