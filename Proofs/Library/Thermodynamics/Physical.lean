import XXZ.PhaseFourRayPhysical

/-! Evaluate the actual branch Jacobians at a nonsingular real angle.
Meromorphic representatives need not be defined by continuity at the
centre. Read the eigenvalues by a nonvanishing vector component. -/
noncomputable section
open Filter Polynomial Matrix Complex Finset
open scoped Topology
namespace XXZ.Step65.Physical
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Det Ray Arithmetic
variable {n : ℕ} {α : ℂ} {a : ℝ}


theorem read_analytic {v : ℂ → Word n → ℂ} (h : Eigenline n α v)
    {f : Line n → ℂ} {a : ℂ → ℂ} (hf : Related α v f a)
    {M : ℂ → FcMat n} (hm : AtCenter α f M) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y α ∧ Related α v f y ∧ EvalAt α (v α) f (y α) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.ne
  change v α j ≠ 0 at hj
  let u := fun z => M z *ᵥ v z
  have hu (k) : AnalyticAt ℂ (fun z => u z k) α := by
    simp only [u,Matrix.mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun l _ => (hm.2 k l).mul (h.regular l)
  have hf' := hf
  obtain ⟨_,N,he,hN,ha⟩ := hf
  have heq : ∀ᶠ z in 𝓝[≠] α, u z = a z • v z := by
    have hs : RealAction f N := ⟨he,hN⟩
    filter_upwards [hm.1.unique hs α,ha] with z hz hh
    unfold u
    rw [hz,hh]
  refine ⟨fun z => u z j / v z j,(hu j).div (h.regular j) hj,hf'.congr ?_,M,hm,?_⟩
  · filter_upwards [heq,((h.regular j).continuousAt.eventually_ne hj).filter_mono
      nhdsWithin_le_nhds] with z hz hv
    simp only [hz,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hv]
  ext1 k
  change u α k = u α j / v α j * v α k
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  have hh : (fun z => u z k * v z j) =ᶠ[𝓝[≠] α] (fun z => u z j * v z k) := by
    filter_upwards [heq] with z hz
    simp only [hz,Pi.smul_apply,smul_eq_mul]
    ring
  exact tendsto_nhds_unique
    (((hu k).mul (h.regular j)).continuousAt.continuousWithinAt.congr' hh)
    (((hu j).mul (h.regular k)).continuousAt.continuousWithinAt)

theorem read {v : ℂ → Word n → ℂ} (h : Eigenline n α v)
    {f : Line n → ℂ} {a : ℂ → ℂ} (hf : Related α v f a)
    {M : ℂ → FcMat n} (hm : AtCenter α f M) :
    ∃ y, EvalAt α (v α) f y := by
  obtain ⟨y,_,_,hy⟩ := read_analytic h hf hm
  exact ⟨_,hy⟩

theorem regular_ne (n : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    Jvalue n a ≠ 0 := by
  have hp := pivots n ha hi
  obtain ⟨_,N,_,hN⟩ := hp.operators
  have h := hp.order_J hN.1
  rw [hp.orders,Ray.parameter,rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot ((2*Step70.point a:ℝ):ℂ) from Near.center_ne n _)] at h
  simp only [Nat.cast_zero,WithTop.coe_zero] at h
  obtain ⟨c,hc,ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero
    (meromorphic_det hN.1.1 (atAngle a)) h
  exact (tendsto_nhds_unique (Jvalue_limit hN.1 hp) ht).symm ▸ hc

theorem eval_j {N : ℂ → FcMat n} (hN : AtCenter α jdet N)
    {v : Word n → ℂ} {b : ℂ} (h : EvalAt α v jdet b) : N α *ᵥ v = b • v := by
  obtain ⟨M,hM,he⟩ := h
  rwa [hN.eq hM]

structure Data (n : ℕ) (a : ℝ) where
  O : Step34.Mat n
  H : ℂ → FcMat n
  frame : PhysicalFrame (2*Step70.point a) O H
  w : Word n → Index n → ℂ
  coordinates : ∀ i j, EvalAt (atAngle a) (column H i (atAngle a)) (fun p => p.w j) (w i j)

theorem exists_data (n : ℕ) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) : Nonempty (Data n a) := by
  obtain ⟨O,H,w,hr⟩ := at_real n (Ray.parameter a).symm
  obtain ⟨A,hA⟩ := (pivots n ha hi).coordinates
  choose u hu using fun i j =>
    read ((real_frame hr.physical hr.parameter).2 i) (hr.coordinates i j) (hA j)
  exact ⟨O,H,hr.physical,u,hu⟩

end XXZ.Step65.Physical
end
