import XXZ.PhaseThreePrimitivePole

/-! Step 26 §3. At each even lower row the scaled square of the signed
test tends to B(-1)/2. The square identity determines the magnitude.
It does not select one of the signs. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n j H : ℕ} {p : ℕ → Line n} {B : ℂ[X]} {S : Set ℂ}

theorem signed_sq (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hj : Even j) (hH : H ≤ 2*n) (he : 2 ∣ H) (hS : S.Infinite)
    (ht : ∀ z ∈ S, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * value (p i) j z)
      atTop (𝓝 (z^(2*n-H)*B.eval z))) :
    Tendsto (fun i => ((p i).q ^ (-((H/2:ℕ):ℤ)) *
      (p i).baxter (-((p i).q^(j+1))))^2) atTop (𝓝 (B.eval (-1) / 2)) := by
  obtain ⟨h,hj⟩ := hj
  rw [← two_mul] at hj
  subst j
  obtain ⟨D,K,d,P,hK,hP⟩ := uniform_polynomial n (2*h)
  obtain ⟨m,c,hc,hc'⟩ := deflate hK
  let R (i : ℕ) := C ((p i).q ^ (-(H:ℤ))) * P (p i)
  let Q := K * (X^(2*n+offset D-H) * B)
  have hd : ∀ᶠ i in atTop, (R i).natDegree ≤ d :=
    Eventually.of_forall fun i => (natDegree_C_mul_le ..).trans (hP (p i)).1
  have hs := hS.sdiff (show ({0,1,-1} : Set ℂ).Finite by simp)
  have hl : ∀ z ∈ S \ {0,1,-1}, Tendsto (fun i => (R i).eval z) atTop (𝓝 (Q.eval z)) := by
    simpa only [R,Q,eval_mul,eval_C,eval_pow,eval_X] using polynomial_limit hq hP hH ht
  have hm := atEndpoint_interp hs hd hl m
  have ho : (-1:ℂ)^(2*n+offset D-H) = (-1:ℂ)^offset D := by
    obtain ⟨b,hb⟩ := he
    rw [show 2*n+offset D-H = 2*(n-b)+offset D by omega,pow_add,pow_mul]
    simp
  unfold Q at hm
  rw [atEndpoint_transfer hc',eval_mul,eval_pow,eval_X,ho] at hm
  have hden := (clearPoly_limit hq D (-1)).const_mul c
  have hen := mul_ne_zero hc (pow_ne_zero (offset D) (show (-1:ℂ) ≠ 0 by norm_num))
  have hv := hm.div hden hen
  rw [← mul_assoc,mul_div_cancel_left₀ _ hen] at hv
  apply (hv.div_const 2).congr'
  filter_upwards [hden.eventually_ne hen] with i hi
  have e := atEndpoint_value (p i) D h hc' (hP (p i)).2.2
  have hR : atEndpoint (R i) m = (p i).q ^ (-(H:ℤ)) * atEndpoint (P (p i)) m := by
    simp only [atEndpoint,R,mul_comp,C_comp,coeff_C_mul]
  have hq' : ((p i).q ^ (-((H/2:ℕ):ℤ)))^2 = (p i).q ^ (-(H:ℤ)) := by
    rw [← zpow_natCast _ 2,← zpow_mul]
    congr 1
    omega
  rw [Pi.div_apply,hR,e,mul_pow,hq']
  have hn := left_ne_zero_of_mul hi
  have hd' := right_ne_zero_of_mul hi
  field_simp

theorem signed_bounded (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hj : Even j) (hS : S.Infinite)
    (ht : ∀ z ∈ S, ∃ c : ℝ, ∀ᶠ i in atTop, ‖value (p i) j z‖ ≤ c) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖(p i).baxter (-((p i).q^(j+1)))‖ ≤ C := by
  obtain ⟨h,hj⟩ := hj
  rw [← two_mul] at hj
  subst j
  obtain ⟨D,K,d,P,hK,hP⟩ := uniform_polynomial n (2*h)
  obtain ⟨m,c,hc,hc'⟩ := deflate hK
  have hs := hS.sdiff (show ({0,1,-1} : Set ℂ).Finite by simp)
  obtain ⟨b,hb⟩ := atEndpoint_bound (P := fun i => P (p i)) hs
    (Eventually.of_forall fun i => (hP (p i)).1) (polynomial_bound hq hP ht) m
  have hden := ((clearPoly_limit hq D (-1)).const_mul c).mul_const 2
  have hen := mul_ne_zero (mul_ne_zero hc
    (pow_ne_zero (offset D) (show (-1:ℂ) ≠ 0 by norm_num))) two_ne_zero
  have hi := hden.inv₀ hen
  let r := ‖(c * (-1:ℂ)^offset D * 2)⁻¹‖ + 1
  refine ⟨b*r+1,?_⟩
  filter_upwards [hb, hi.norm.eventually (ge_mem_nhds (lt_add_one _)), hden.eventually_ne hen]
    with i hb' hu hn
  let x := (p i).baxter (-((p i).q^(2*h+1)))
  have he : x^2 = atEndpoint (P (p i)) m *
      (c * (clearPoly (p i) D).eval (-1) * 2)⁻¹ := by
    rw [atEndpoint_value (p i) D h hc' (hP (p i)).2.2]
    dsimp only [x]
    rw [← mul_assoc c,← mul_assoc, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  have hx : ‖x‖^2 ≤ b*r := by
    rw [← norm_pow,he,norm_mul]
    exact mul_le_mul hb' hu (norm_nonneg _) ((norm_nonneg _).trans hb')
  change ‖x‖ ≤ b*r+1
  nlinarith [sq_nonneg (‖x‖-1)]

end XXZ.Step61.Fixed.Comparison.Fused
