import XXZ.PhaseFourStationCoeff
import XXZ.PhaseFourRegularLines
import XXZ.PhaseFourDetEndpointJacobian

/-! Orthogonality at the real parameter gives the dual rows. The
complex continuation need not be unitary off the real locus. -/
noncomputable section
open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step37
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R K : ℝ} {d : ℕ} {ζ : ℂ}
theorem rows {W M : Matrix ι ι ℂ} {w : ι → ℂ} (ho : Wᵀ * W = 1)
    (hr : ∀ i, M *ᵥ (fun j => W j i) = w i • (fun j => W j i)) (i : ι) :
    (fun j => W j i) ᵥ* M = w i • (fun j => W j i) := by
  have h : M * W = W * Matrix.diagonal w := by
    ext k l
    rw [mul_diagonal]
    exact (congrFun (hr l) k).trans (mul_comm _ _)
  have e : Wᵀ * M = Matrix.diagonal w * Wᵀ := by
    rw [← Matrix.mul_one (Wᵀ * M),←mul_eq_one_comm.mp ho,←Matrix.mul_assoc,Matrix.mul_assoc Wᵀ M,
      h,←Matrix.mul_assoc,ho,Matrix.one_mul]
  funext k
  change (Wᵀ * M) i k = _
  rw [e,Matrix.diagonal_mul]
  rfl

theorem ortho {W : Matrix ι ι ℂ} (ho : Wᵀ * W = 1) (i : ι) :
    (fun j => W j i) ⬝ᵥ (fun j => W j i) = 1 := by
  change (Wᵀ * W) i i = 1
  rw [ho,Matrix.one_apply_eq]

open Step61.Site Step65.Det FcWronskian
variable {n : ℕ} {α : ℂ} {x : ℝ} {O : Step34.Mat n} {H : ℂ → FcMat n}

theorem physical (h : PhysicalFrame x O H) (hx : (x:ℂ) = 2*Complex.cosh α) :
    (along H α)ᵀ * along H α = 1 := by
  rw [Step61.Site.along,←hx,h.at_center]
  exact Step60.Free.orthog_complex h.ortho

theorem action {P : Formula n} (hr : UnscaledRead P) (he : Eligible P α 0)
    {v : Step33.Word n → ℂ} {w : Index n → ℂ}
    (hw : ∀ j, EvalAt α v (fun p => p.w j) (w j)) (j : Index n) :
    recovered P (α,0) j *ᵥ v = w j • v := by
  obtain ⟨M,hM,hv⟩ := hw j
  change applied (P j) α 0 *ᵥ v = _
  rwa [(hr.atCenter he j).eq hM]

end XXZ.Step65.Station
end

/-! Recover an entrywise bound for the right inverse of the physical
Jacobian. The input order is the disjoint sum Fin n ⊕ Fin n; J in the
paper uses one index Fin (n+n). -/
noncomputable section
open Matrix
namespace XXZ.Step65.Station
open Step37 FcWronskian Det
variable {n : ℕ} {x : Index n → ℂ} {z : ℂ} {K : ℝ}

theorem square {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (h : ∀ k, ∃ w, A *ᵥ w = Pi.single k 1 ∧ ∀ j, ‖w j‖ ≤ K) :
    ∃ D : Matrix ι ι ℂ, A * D = 1 ∧ ∀ i j, ‖D i j‖ ≤ K := by
  choose w he hb using h
  refine ⟨Matrix.of fun i j => w j i,?_,fun i j => hb j i⟩
  ext i j
  have hh := congrFun (he j) i
  rw [Matrix.one_apply]
  change (A *ᵥ w j) i = _
  rw [hh]
  by_cases h : i = j <;> simp [h]

theorem right (h : ∀ k : Index n, ∃ w, fderiv ℂ (mapCoeff n z) x w = Pi.single k 1 ∧
    ∀ j, ‖w j‖ ≤ K) :
    ∃ D : Isotropic.Square n, J z x * D = 1 ∧ ∀ i j, ‖D i j‖ ≤ K := by
  simp_rw [fderiv_mapCoeff] at h
  obtain ⟨D,hD,hb⟩ := square _ h
  let e : Matrix (Index n) (Index n) ℂ ≃ₐ[ℂ] Isotropic.Square n :=
    Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
  exact ⟨e D,(map_mul e _ _).symm.trans (by rw [hD,map_one]),
    fun i j => hb (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)⟩

end XXZ.Step65.Station
end

/-! The diagonal of a first-order variation can be taken on a single
physical column. On the transformed family no condition-number estimate
for a simultaneous eigenbasis enters. -/
noncomputable section
open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step37
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R K : ℝ} {d : ℕ} {ζ : ℂ}

omit [DecidableEq ι] in
theorem analytic_entry {A : ℂ → Matrix ι ι ℂ} {x : ℂ}
    (h : AnalyticAt ℂ A x) (i j : ι) : AnalyticAt ℂ (fun z => A z i j) x :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp h

set_option maxHeartbeats 900000 in
theorem diagonal (P : κ → FcExpr κ) (A : ℂ → κ → Matrix ι ι ℂ)
    (i : κ) (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (hR : 0 < R)
    (hA : ∀ j, AnalyticOnNhd ℂ (fun t => A t j) (ball 0 R))
    (hc : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, A (ζ*t) j = A t j)
    (he : ∀ᶠ t : ℂ in 𝓝 0, ∀ j, (P j).matrix (A t) =
      (Pi.single i (-(t^d)) : κ → ℂ) j • (1:Matrix ι ι ℂ))
    (b : κ → ℂ) (l r : ι → ℂ) (hlr : l ⬝ᵥ r = 1)
    (hl : ∀ j, l ᵥ* A 0 j = b j • l) (hr : ∀ j, A 0 j *ᵥ r = b j • r)
    (hK : ∀ j t, t ∈ ball (0:ℂ) R → ‖l ⬝ᵥ (A t j *ᵥ r)‖ ≤ K) :
    ∃ w, fderiv ℂ (fcValues P) b w = Pi.single i 1 ∧ ∀ j, ‖w j‖ ≤ 2*K/R^d := by
  let U : ℂ → Matrix ι ι ℂ := fun _ => 1
  have h0 (j) := hA j 0 (mem_ball_self hR)
  have hB (j) : ∃ B : ℂ → Matrix ι ι ℂ, AnalyticAt ℂ B 0 ∧
      ∀ t, A t j * U t - U t * A 0 j = t^d • B t :=
    Cyclic.descend (A:=fun t => A t j) (U:=U) (G:=U) (H:=fun _ => 0)
      hd hζ analyticAt_const rfl analyticAt_const rfl analyticAt_const
      (fun _ => by simp [U]) (h0 j) (hc.mono fun t ht => by simp [U,ht j])
  choose B hB using hB
  choose D X hD hX heX hcX using fun j => (P j).coefficient h0 hB hl hr
  have hF : HasStrictFDerivAt (fcValues P) (ContinuousLinearMap.pi D) b :=
    hasStrictFDerivAt_pi.mpr hD
  rw [hF.hasFDerivAt.fderiv]
  refine ⟨-(fun j => l ⬝ᵥ (B j 0 *ᵥ r)),?_,?_⟩
  · rw [map_neg]
    funext j
    rw [Pi.neg_apply,ContinuousLinearMap.pi_apply,←hcX]
    have hz : (P j).matrix (A 0) = 0 := by
      rw [he.self_of_nhds j]
      simp [zero_pow hd.ne']
    have hX0 : X j 0 = ((Pi.single i (-1:ℂ) : κ → ℂ) j) • U 0 := by
      have hy : ContinuousAt (fun t => (Pi.single i (-1:ℂ) : κ → ℂ) j • U t) 0 :=
        continuousAt_const
      apply tendsto_nhds_unique_of_eventuallyEq
        ((hX j).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
        (hy.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
      change t ≠ (0:ℂ) at ht'
      apply smul_right_injective _ (pow_ne_zero d ht')
      change t^d • X j t = t^d • ((Pi.single i (-1:ℂ) : κ → ℂ) j • U t)
      rw [←heX,hz,mul_zero,sub_zero,ht j,smul_mul_assoc,one_mul,←mul_smul]
      by_cases hj : j = i <;> simp [hj]
    rw [hX0,smul_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [U,one_mulVec,hlr,mul_one]
    by_cases hj : j = i <;> simp [hj]
  intro j
  rw [Pi.neg_apply,norm_neg]
  have han {F : ℂ → Matrix ι ι ℂ} {z : ℂ} (h : AnalyticAt ℂ F z) :
      AnalyticAt ℂ (fun t => l ⬝ᵥ (F t *ᵥ r)) z := by
    simp only [mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun q _ => (analytic_entry h p q).mul analyticAt_const)
  apply coefficient (f:=fun t => l ⬝ᵥ (A t j *ᵥ r)) (b:=fun t => l ⬝ᵥ (B j t *ᵥ r))
    hR (fun t ht => han (hA j t ht)) (hK j) (han (hB j).1)
  intro t
  have hx : A t j - A 0 j = t^d • B j t := by simpa [U] using (hB j).2 t
  rw [←dotProduct_sub,←sub_mulVec,hx,smul_mulVec,dotProduct_smul,smul_eq_mul]

end XXZ.Step65.Station
end
