import XXZ.PhaseFourDetOrders

/-! None of the continued Sylvester or Jacobian factors vanishes
identically. This point must be checked before subtracting the orders
of two meromorphic products. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ} {α : ℂ} {H : ℂ → FcMat n} {w : Word n → ℂ → Index n → ℂ}

theorem B_real_nonzero {M : ℂ → FcMat n} (hM : RealAction bdet M)
    {η : ℝ} (hη : 0 < η) : (M η).det ≠ 0 := by
  obtain ⟨d,p,hp⟩ := data_lines n hη
  have h (j) : M η *ᵥ d.basis j = (B (d.x j)).det • d.basis j := by
    simpa only [bdet,(hp j).1,(hp j).2.1,(hp j).2.2] using hM.2 (p j)
  have he : (M η).det = d.spinB.det := by
    rw [Data.spinB,(blocks_action _ _).det (W_ne _)]
    apply by_columns (W_ne d.basis)
    simp only [W_apply]
    exact h
  rw [he]
  exact d.det_B_ne hη

theorem order_finite_of_ray {f : ℂ → ℂ} (hf : Meromorphic f)
    (he : ∀ x : ℝ, 0 < x → f x ≠ 0) (α : ℂ) :
    meromorphicOrderAt f α ≠ ⊤ := by
  intro h
  have h1 := meromorphicOrderAt_eq_top_iff.mp
    (hf.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ α) (Set.mem_univ 1) h)
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
      fun e => hx (ofReal_eq_one.mp e))
  have hp : ∀ᶠ x in 𝓝[≠] (1:ℝ), 0<x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  obtain ⟨x,hx,hz⟩ := (hp.and (ht.eventually h1)).exists
  exact he x hx hz

theorem nonzero_near (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (hw : ∀ i, Coordinates α (fun z j => H z j i) (w i)) :
    ∀ᶠ z in 𝓝[≠] α, ∀ i, (B (w i z)).det ≠ 0 ∧ (J (cosh z) (w i z)).det ≠ 0 := by
  obtain ⟨M,hM,hm⟩ := operator_det (f:=bdet) hh (fun i => related_B (hw i))
  obtain ⟨N,hN,hn⟩ := operator_det (f:=jdet) hh (fun i => related_J (hw i))
  have mb := meromorphic_det hM.1
  have mj := meromorphic_det hN.1
  have hb := order_finite_of_ray mb (fun _ h => B_real_nonzero hM h) α
  have hj := order_finite_of_ray mj (fun x h => by
    have h₀ : value n x * (M x).det ≠ 0 :=
      mul_ne_zero (nonvanishing n h) (B_real_nonzero hM h)
    rw [determinant_real hM hN h] at h₀
    exact right_ne_zero_of_mul h₀) α
  filter_upwards [hm,hn,(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mb α)).mp hb,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mj α)).mp hj] with z hmz hnz h₁ h₂
  rw [hmz,Finset.prod_ne_zero_iff] at h₁
  rw [hnz,Finset.prod_ne_zero_iff] at h₂
  exact fun i => ⟨h₁ i (Finset.mem_univ _),h₂ i (Finset.mem_univ _)⟩

end XXZ.Step65.Det
