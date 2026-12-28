import StringsIX.OppIXOpenWeight

/-! Continuity of the finite boundary weights in the observation point.
Only the two diagonal boundary factors vary with the displacement.
The exchange matrix is evaluated at the observation point throughout.

We use the project proofs of Spin.exchange_apply, Spin.Pass.pass_continuous,
Spin.Exchange.ordered_transpose_unit and Spin.Pass.coefficient_continuous.
The limits and the complex chain and product rules use Mathlib (Apache 2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). -/

noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open Complex Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000

/-- Approach η along η+t for real t>0, where the symmetric space is known
to be invariant. Equality of the two actions persists at t=0. -/
theorem edge_restricts (M N : ℕ) {η : ℂ} (hi : η.re = 0) (r : ℂ) :
    Restricts (ordered (fun i => L M η (descending η r i)) (List.ofFn id).reverse)
      (Exchange.matrix M N η r) := by
  intro G
  rw [Exchange.matrix,LinearMap.toMatrix'_mulVec]
  have he : embed G = fun q : Full M N => expandPair G q.1.val q.2 := by
    funext q
    simp [embed,expandPair]
  rw [he]
  funext q
  rw [ordered_apply]
  have hc (x : Fin N → Bool) :
      Tendsto (fun t : ℝ => swapPass M (η+t) r (expandPair G) q.1.val x)
        (𝓝[>] 0) (𝓝 (swapPass M η r (expandPair G) q.1.val x)) := by
    have h : Continuous (fun t : ℝ => swapPass M (η+t) r (expandPair G) q.1.val x) :=
      pass_continuous (α:=fun t : ℝ => η+t) (w:=fun _ => r) M
        (by fun_prop) continuous_const _ _ _ _
    simpa only [ofReal_zero,add_zero] using
      (h.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique_of_eventuallyEq (hc q.2) (hc (representative (down q.2))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs : sinh (η+t) ≠ 0 := sinh_off (by simpa [hi] using (show 0 < t from ht).ne')
  exact exchange_apply hs r G q.1 q.2

/-- Each transposed local matrix is invertible, also when sinh η vanishes. -/
theorem edge_transpose_unit (M N : ℕ) {η r : ℂ} (hi : η.re = 0) (hr : r.re ≠ 0) :
    IsUnit (transposeA (Exchange.matrix M N η r)) := by
  apply (edge_restricts M N hi r).transpose.unit
  apply ordered_transpose_unit
  · intro i
    exact Spin.transpose_unit M η _ hi (by simp [descending,hi,hr])
  exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)

variable (e : Ends) {u : ℂ} {M : ℕ}

theorem edge_coefficient_continuous (hu : u.re ≠ 0) (j l : Fin (M+1))
    (a q p : DoubleIndex M M) :
    ContinuousAt (fun v => Pass.coefficient (crossed M M e.η (v+e.η) v) j l a q p) u := by
  let S : Set ℂ := {v | v.re ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun Complex.continuous_re continuous_const
  let R := fun v : S => crossed M M e.η (v.val+e.η) v.val
  have hc : Continuous R := by
    apply Pass.matrix_continuous M M continuous_const
    unfold reflected
    fun_prop
  have hi : e.η.re = 0 := by simp [Ends.η]
  have hR (v : S) : IsUnit (transposeA (R v)) := by
    apply edge_transpose_unit M M hi
    simp [reflected,hi]
    exact fun h => v.property (by linarith)
  have h : ContinuousOn (fun v => Pass.coefficient (crossed M M e.η (v+e.η) v) j l a q p) S :=
    continuousOn_iff_continuous_domRestrict.mpr (Pass.coefficient_continuous hc hR j l a q p)
  exact (h u hu).continuousAt (ho.mem_nhds hu)

/-- Differentiation at zero multiplies the derivatives of the two boundary
entries by 1/4 and -1/4 respectively. -/
theorem edge_product_continuous {a b c d : ℂ → ℂ}
    (ha : AnalyticAt ℂ a u) (hb : AnalyticAt ℂ b u)
    (hc : ContinuousAt c u) (hd : ContinuousAt d u) :
    ContinuousAt (fun v => deriv (fun z => c v * a (v+z/4) * b (v-z/4) * d v) 0) u := by
  have h : ContinuousAt (fun v =>
      (c v * (deriv a v * (1/4)) * b v + c v * a v * (deriv b v * (-(1/4)))) * d v) u :=
    (((hc.mul (ha.deriv.continuousAt.mul continuousAt_const)).mul hb.continuousAt).add
      ((hc.mul ha.continuousAt).mul (hb.deriv.continuousAt.mul continuousAt_const))).mul hd
  apply h.congr
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt] with v hva hvb
  have h₁ : HasDerivAt (fun z : ℂ => v+z/4) (1/4) 0 :=
    ((hasDerivAt_id' (0:ℂ)).div_const 4).const_add v
  have h₂ : HasDerivAt (fun z : ℂ => v-z/4) (-(1/4)) 0 :=
    ((hasDerivAt_id' (0:ℂ)).div_const 4).const_sub v
  have hA := hva.differentiableAt.hasDerivAt.comp_of_eq (0:ℂ) h₁ (by simp)
  have hB := hvb.differentiableAt.hasDerivAt.comp_of_eq (0:ℂ) h₂ (by simp)
  simpa only [Function.comp_apply,zero_div,add_zero,sub_zero] using
    (((hA.const_mul (c v)).fun_mul hB).mul_const (d v)).deriv.symm

theorem edgeWeight_continuous (hu : u.re ≠ 0) (i : Terms M M) :
    ContinuousAt (fun v => edgeWeight e M v i 0) u := by
  obtain ⟨i,j,k,l,q,p⟩ := i
  simp only [edgeWeight_zero,Data.weight,Ends.data]
  have hc := ((e.coeff_analytic hu 0).mul (e.coeff_analytic hu (M+1))).continuousAt.inv₀
    (mul_ne_zero (e.coeff_ne hu 0) (e.coeff_ne hu (M+1)))
  exact ((hc.mul (weight_analytic e hu 1 M i j).continuousAt).mul
    (weight_analytic e hu 0 M k l).continuousAt).mul (edge_coefficient_continuous e hu j l (i,k) q p)

theorem edgeWeight_deriv_continuous (hu : u.re ≠ 0) (i : Terms M M) :
    ContinuousAt (fun v => deriv (edgeWeight e M v i) 0) u := by
  obtain ⟨i,j,k,l,q,p⟩ := i
  have hc := ((e.coeff_analytic hu 0).mul (e.coeff_analytic hu (M+1))).continuousAt.inv₀
    (mul_ne_zero (e.coeff_ne hu 0) (e.coeff_ne hu (M+1)))
  have h := edge_product_continuous (weight_analytic e hu 1 M i j) (weight_analytic e hu 0 M k l)
    hc (edge_coefficient_continuous e hu j l (i,k) q p)
  apply h.congr
  filter_upwards with v
  apply congrArg (fun f : ℂ → ℂ => deriv f 0)
  funext z
  rfl

theorem edgeWeight_local (hu : u.re ≠ 0) (M : ℕ) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ i : Terms M M,
      ‖edgeWeight e M v i 0‖ + ‖deriv (edgeWeight e M v i) 0‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := edgeWeight_bound e M u
  refine ⟨C+1,eventually_all.mpr fun i => ?_⟩
  have h := (edgeWeight_continuous e hu i).norm.add (edgeWeight_deriv_continuous e hu i).norm
  exact (h.tendsto.eventually_lt_const ((hC i).trans_lt (lt_add_one _))).mono fun _ hw => hw.le

#print axioms XXZ.StringsIX.Resonance.Opp.edge_restricts
#print axioms XXZ.StringsIX.Resonance.Opp.edge_transpose_unit
#print axioms XXZ.StringsIX.Resonance.Opp.edge_coefficient_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.edge_product_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_deriv_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.edgeWeight_local
end XXZ.StringsIX.Resonance.Opp
end
