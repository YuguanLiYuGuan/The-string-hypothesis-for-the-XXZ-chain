import XXZ.PhaseThreePrimitiveSigned

/-! Interpolation in the shifted variable Z = Y+1. If the extra
polynomial K contains Z^m, its first nonzero coefficient and the
coefficient of Z^m in the numerator suffice to read the value at -1.
The numerator coefficient is allowed to vanish. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n h d m : ℕ} {K R : ℂ[X]} {c : ℂ} {S : Set ℂ}

def atEndpoint (P : ℂ[X]) (m : ℕ) : ℂ := (P.comp (X-1)).coeff m

theorem eval_near (P : ℂ[X]) :
    Tendsto (fun z => P.eval z) (𝓝[≠] (-1)) (𝓝 (P.eval (-1))) :=
  tendsto_nhdsWithin_of_tendsto_nhds (P.continuous.tendsto _)

theorem atEndpoint_limit (ht : Tendsto (fun z => R.eval z / (z+1)^m)
    (𝓝[≠] (-1)) (𝓝 c)) : atEndpoint R m = c := by
  induction m generalizing R with
  | zero =>
    have he : atEndpoint R 0 = R.eval (-1) := by
      rw [atEndpoint,coeff_zero_eq_eval_zero,eval_comp]
      simp
    rw [he]
    simp only [pow_zero,div_one] at ht
    exact tendsto_nhds_unique (eval_near R) ht
  | succ m ih =>
    have he : Tendsto (fun z : ℂ => (z+1)^(m+1)) (𝓝[≠] (-1)) (𝓝 0) := by
      have hl : Tendsto (fun z : ℂ => z) (𝓝[≠] (-1)) (𝓝 (-1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hl.add_const 1).pow (m+1)
    have hzero : R.eval (-1) = 0 := by
      have h := ht.mul he
      rw [mul_zero] at h
      apply tendsto_nhds_unique (eval_near R)
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z+1 ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
      exact div_mul_cancel₀ _ (pow_ne_zero _ hne)
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hzero
    rw [hQ] at ht ⊢
    rw [atEndpoint,mul_comp,sub_comp,X_comp,C_comp,map_neg,map_one,sub_neg_eq_add,
      sub_add_cancel,coeff_X_mul]
    apply ih (R := Q)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z+1 ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
    simp only [eval_mul,eval_sub,eval_X,eval_C,sub_neg_eq_add,pow_succ]
    field_simp

theorem deflate (hK : K.coeff 0 = 1) : ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧
    Tendsto (fun z => K.eval z / (z+1)^m) (𝓝[≠] (-1)) (𝓝 c) := by
  have hk : K ≠ 0 := by intro he; simp [he] at hK
  obtain ⟨Q,hQ,hne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd K hk (-1)
  have hn : Q.eval (-1) ≠ 0 := fun e => hne (dvd_iff_isRoot.mpr e)
  refine ⟨K.rootMultiplicity (-1),Q.eval (-1),hn,(eval_near Q).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hx : z+1 ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
  conv_rhs => lhs; rw [hQ,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_neg_eq_add]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hx)).symm

theorem atEndpoint_value (p : Line n) (D : List Factor) (h : ℕ)
    (ht : Tendsto (fun z => K.eval z / (z+1)^m) (𝓝[≠] (-1)) (𝓝 c))
    (hP : ∀ z, GoodPoint p z →
      R.eval z = K.eval z * ((clearPoly p D).eval z * value p (2*h) z)) :
    atEndpoint R m = c * ((clearPoly p D).eval (-1) *
      (2*(p.baxter (-(p.q^(2*h+1))))^2)) := by
  apply atEndpoint_limit
  apply (ht.mul ((eval_near _).mul (value_endpoint p h))).congr'
  filter_upwards [good_near_endpoint p] with z hz
  rw [hP z hz,div_mul_eq_mul_div]

theorem atEndpoint_transfer (ht : Tendsto (fun z => K.eval z / (z+1)^m)
    (𝓝[≠] (-1)) (𝓝 c)) (B : ℂ[X]) :
    atEndpoint (K * B) m = c * B.eval (-1) := by
  apply atEndpoint_limit
  apply (ht.mul (eval_near B)).congr'
  exact Eventually.of_forall fun z => by simp only [eval_mul,div_mul_eq_mul_div]

private theorem translated_degree (P : ℂ[X]) :
    (P.comp (X-1)).natDegree ≤ P.natDegree := by
  rw [natDegree_comp]
  exact le_trans (Nat.mul_le_mul_left _ ((natDegree_sub_le ..).trans
    (max_le (by simp) (by simp) : max (natDegree (X:ℂ[X])) (natDegree 1) ≤ 1)))
    (by rw [mul_one])

theorem atEndpoint_interp {P : ℕ → ℂ[X]} (hS : S.Infinite)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (ht : ∀ z ∈ S, Tendsto (fun i => (P i).eval z) atTop (𝓝 (R.eval z))) (k : ℕ) :
    Tendsto (fun i => atEndpoint (P i) k) atTop (𝓝 (atEndpoint R k)) := by
  have hs := hS.image (show Set.InjOn (fun z => z + 1) S from
    fun _ _ _ _ e => add_right_cancel e)
  apply interp_limit (P := fun i => (P i).comp (X-1)) (Q := R.comp (X-1)) hs
    (hd.mono fun i hi => (translated_degree _).trans hi)
  rintro _ ⟨z,hz,rfl⟩
  simpa only [eval_comp,eval_sub,eval_X,eval_one,add_sub_cancel_right] using ht z hz

theorem atEndpoint_bound {P : ℕ → ℂ[X]} (hS : S.Infinite)
    (hd : ∀ᶠ i in atTop, (P i).natDegree ≤ d)
    (ht : ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(P i).eval z‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖atEndpoint (P i) k‖ ≤ C := by
  have hs := hS.image (show Set.InjOn (fun z => z + 1) S from
    fun _ _ _ _ e => add_right_cancel e)
  apply interp_bound (P := fun i => (P i).comp (X-1)) hs
    (hd.mono fun i hi => (translated_degree _).trans hi)
  rintro _ ⟨z,hz,rfl⟩
  simpa only [eval_comp,eval_sub,eval_X,eval_one,add_sub_cancel_right] using ht z hz

end XXZ.Step61.Fixed.Comparison.Fused
