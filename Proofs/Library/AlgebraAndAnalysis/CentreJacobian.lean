import XXZ.Paper93BCentreQuadratic

/-!
# The centre Jacobian at all preimages, step 93B §7.3

The simple nodes of the output move under a perturbation of P, while the
two determinants and the resultant remain continuous. No condition on the
multiplicities of the roots of P or on its values at the nodes is needed.
-/

noncomputable section
open Finset Matrix Polynomial Lagrange Filter
open XXZ.Step65.Det.Isotropic (res res_prod analytic_res)
open XXZ.Step61.Chart (Family)
open scoped Topology

namespace XXZ.Paper93B.Centre

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {z : ι → ℂ} {P S : ℂ[X]}

private theorem continuous_resultant (hk : 0 < k) (hp : P.IsMonicOfDegree k) (S : ℂ[X]) :
    ContinuousAt (fun t => res (P - Polynomial.C t) S) 0 := by
  have hm (t : ℂ) : (P - Polynomial.C t).IsMonicOfDegree k := hp.sub (by simpa using hk)
  have hu : Family (fun t : ℂ => P - Polynomial.C t) 0 := by
    apply Family.by_eval ⟨k, fun t => (hm t).1.le⟩
    intro a
    simp only [eval_sub, eval_C]
    exact analyticAt_const.sub analyticAt_id
  exact (analytic_res hu (Family.const S) (.of_forall hm)
    (.of_forall fun _ => (le_refl S.natDegree))).continuousAt

private theorem continuous_coefficient (P S : ℂ[X]) (k : ℕ) :
    ContinuousAt (fun t => (coefficientJacobian (P - Polynomial.C t) S k).det) 0 := by
  apply AnalyticAt.continuousAt (𝕜 := ℂ)
  apply XXZ.Step22.analytic_det
  intro i j
  have he (U V : ℂ[X]) (t : ℂ) :
      change (P - Polynomial.C t) S U V = change P S U V -
        Polynomial.C t * (2 * U - X * derivative V) := by
    simp only [change, map_sub, derivative_C, sub_zero]
    ring
  simp only [coefficientJacobian, variations, Matrix.of_apply, columnsF, he, coeff_sub, coeff_C_mul]
  exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

/-- Lemma 7.3, the quadratic equations and the pointwise identity of
    the two Jacobians, including all exceptional preimages. -/
theorem centre_jacobian (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hs : S.degree < k)
    (hf : centre P S = nodal univ z) :
    G z (nodeValues z P S) = 0 ∧
    ‖(coefficientJacobian P S k).det‖ =
      ‖res P S‖ * ‖(LinearMap.toMatrix'
        (fderiv ℂ (G z) (nodeValues z P S)).toLinearMap).det‖ := by
  have hd : S.natDegree ≤ k := by
    by_cases h : S = 0
    · simp [h]
    exact ((natDegree_lt_iff_degree_lt h).mpr hs).le
  refine ⟨G_nodeValues_zero hn hz hp.1.le hd hf, ?_⟩
  obtain ⟨y,hy,_,hM,hm⟩ := regular_nearby_nodes hn hk hz hz0 hp hd hf
  let p : ℂ → ℂ[X] := fun t => P - Polynomial.C t
  let u : ℂ → ι → ℂ := fun t => nodeValues (y t) (p t) S
  have he : (fun t => ‖(coefficientJacobian (p t) S k).det‖) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => ‖res (p t) S‖ * ‖(M (y t) (u t) (u t)).det‖) := by
    filter_upwards [hm] with t ht
    obtain ⟨hi,h0,hg,x,hx,hne,hp'⟩ := ht
    unfold u p
    rw [hp'] at hg ⊢
    rw [← matrix_fderiv_G]
    exact coefficient_quadratic_nodal hn hi h0 hx hne hd hg
  have hl : ‖(coefficientJacobian (p 0) S k).det‖ =
      ‖res (p 0) S‖ * ‖(M (y 0) (u 0) (u 0)).det‖ :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuous_coefficient P S k).norm.tendsto.mono_left nhdsWithin_le_nhds)
      (((continuous_resultant hk hp S).norm.mul hM.norm).tendsto.mono_left nhdsWithin_le_nhds) he
  rw [matrix_fderiv_G]
  simpa only [u, p, hy, map_zero, sub_zero] using hl

/-- A common zero of P and S would be a multiple zero of the output. -/
theorem centre_res_ne_zero (hz : Function.Injective z) (hp : P.Monic)
    (hf : centre P S = nodal univ z) : res P S ≠ 0 := by
  rw [res_prod hp]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨a,ha,hs⟩ := Multiset.mem_map.mp h
  have hp0 : P.eval a = 0 := (mem_roots hp.ne_zero).mp ha
  have h0 : (nodal univ z).eval a = 0 := by rw [← hf]; simp [centre, hp0, hs]
  rw [eval_nodal, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i,_,hi⟩ := h0
  apply derivative_node_ne hz i
  rw [← hf, ← sub_eq_zero.mp hi]
  simp [centre, pow_two, derivative_mul, hp0, hs]

/-- For distinct real nodes of one sign every coefficient Jacobian is nonzero.
    This conclusion uses the positive lower bound in lemma 8.4. -/
theorem centre_jacobian_ne_zero {l : ι → ℝ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : P.IsMonicOfDegree k) (hs : S.degree < k)
    (hf : centre P S = nodal univ (fun i => (l i : ℂ))) :
    (coefficientJacobian P S k).det ≠ 0 := by
  let z : ι → ℂ := fun i => l i
  have hi : Function.Injective z := fun _ _ he => hz (Complex.ofReal_injective he)
  have hz0 : ∀ i, z i ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr
    (hl.elim (fun h => (h i).ne') (fun h => (h i).ne))
  have h0 : (nodal univ z).eval 0 ≠ 0 :=
    eval_nodal_not_at_node fun i _ => (hz0 i).symm
  have hsum : 0 < ∑ I ∈ subsets ι k, ‖L z I‖ := by
    apply Finset.sum_pos
    · exact fun I _ => norm_pos_iff.mpr (prod_ne_zero_iff.mpr fun i _ => hz0 i)
    exact powersetCard_nonempty.mpr (by rw [card_univ, hn]; omega)
  have hpos := norm_pos_iff.mpr h0
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  apply norm_pos_iff.mp
  rw [(centre_jacobian hn hk hi hz0 hp hs hf).2]
  refine mul_pos (norm_pos_iff.mpr (centre_res_ne_zero hi hp.2 hf)) ?_
  exact lt_of_lt_of_le (div_pos (mul_pos (Real.sqrt_pos.2 hpos) (pow_pos hfac 2)) hsum)
    (lim_squares hn hk hl hz hp hs hf).2

end XXZ.Paper93B.Centre
end
