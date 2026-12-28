import XXZ.Paper93BGBReal

/-! Proposition 3.6. A Cauchy circle of radius K cancels one power
of K in the estimate for the quadratic map. This keeps a single
inverse distance to the exceptional set in the forward Jacobian. -/
noncomputable section
open Polynomial Metric Real
namespace XXZ.Paper93B.HR
open Step37.FcWronskian Step65.Det Step65.Orbits Step65.Station
open Step61.Chart Step65.Det.Isotropic
variable {n : ℕ} {x : ℂ} {K : ℝ} {w : Index n → ℂ}

theorem input_euclidean {a : ℂ} {u : Fin n → ℂ}
    (ha : ‖a‖ ≤ K) (hu : ∀ i, ‖u i‖ ≤ K) :
    Annulus.euclidean (input n a u) ≤ (n+1:ℝ)*K := by
  have hk := (norm_nonneg _).trans ha
  apply Annulus.euclidean_le (by positivity)
  intro z hz
  induction n with
  | zero => simpa [input] using ha
  | succ n ih =>
    rw [input,eval_add,eval_mul,eval_X,eval_C]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,one_mul,Nat.cast_succ]
    linarith [ih (u:=fun i => u i.succ) (fun i => hu _),hu 0]

set_option maxHeartbeats 700000 in
theorem linear_entries (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K)
    (hw : ∀ i, ‖w i‖ ≤ K) (i j : Fin (n+n)) :
    ‖J (x/2) w i j‖ ≤ 384 * 256^n * K := by
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hk
  let f := mapCoeff n (x/2)
  have hf (p) : AnalyticAt ℂ f p :=
    (equation_analytic n (x,p)).comp
      (show AnalyticAt ℂ (fun q : Index n → ℂ => (x,q)) p from
        analyticAt_const.prod analyticAt_id)
  have hb : ‖fderiv ℂ f w‖ ≤ 384 * 256^n * K := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let g := fun z : ℂ => w+z • v
    have hd : Differentiable ℂ (f ∘ g) :=
      Differentiable.comp (show Differentiable ℂ f from fun p => (hf p).differentiableAt)
        (show Differentiable ℂ g by unfold g;fun_prop)
    have he : HasDerivAt (f ∘ g) (fderiv ℂ f w v) 0 :=
      (hf w).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (Rational.affine_line w v)
        (by simp [g])
    have hc (z : ℂ) (hz : z ∈ sphere (0:ℂ) K) :
        ‖(f ∘ g) z‖ ≤ 384 * 256^n * K^2 := by
      have hu (a) : ‖g z a‖ ≤ 2*K := by
        have h : ‖z • v‖ = K := by
          rw [norm_smul,hv,mul_one]
          simpa [mem_sphere] using hz
        exact (norm_add_le (w a) ((z • v) a)).trans
          (by linarith [hw a,norm_le_pi_norm (z • v) a])
      have hz' : ‖x/2‖ ≤ 3 := by rw [norm_div,Complex.norm_ofNat]; linarith
      rw [show (384:ℝ)*256^n*K^2 = 24*(16^n*(4*K))^2 by
        rw [mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul]
        norm_num
        ring]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro a
      exact Arithmetic.Near.coeff_le_of_circle _ (by positivity)
        (fun y hy => site_bound hz' hy (by linarith : 1 ≤ 4*K)
          (w:=g z) (fun b => by linarith [hu b])) _
    rw [← he.deriv]
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hK hd.diffContOnCl hc).trans ?_
    exact (div_le_iff₀ hK).mpr (by ring_nf;exact le_rfl)
  let v := (Pi.single (finSumFinEquiv.symm j) 1 : Index n → ℂ)
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases h : k = finSumFinEquiv.symm j <;> simp [v,h]
  have h := (norm_le_pi_norm (fderiv ℂ f w v) (finSumFinEquiv.symm i)).trans
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hb hv (by positivity) (by positivity)))
  unfold f at h
  rw [fderiv_mapCoeff,mul_one] at h
  simpa [v,Matrix.mulVec_single,J] using h

end XXZ.Paper93B.HR
