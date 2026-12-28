import XXZ.PhaseFourGAngleCoefficients
import XXZ.PhaseFourGAngleHyperbolic
import XXZ.PhaseFourGAngleDirichlet

/-! Step 68 §4. The first moment cancels the regularization before integration,
and cancels the linear term once more in the integrated expression. -/
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace XXZ.Step70.Angles

def sinhSum (s : ℕ) (b : ℕ → ℚ) (z : ℝ) : ℝ :=
  ∑ l ∈ Ioo 0 s, (b l : ℝ) * sinh (2*(l:ℝ)*z)

def sinhIntegrand (s : ℕ) (b : ℕ → ℚ) (z : ℝ) : ℝ :=
  sinhSum s b z / (z * sinh (s*z)^2)

private theorem linear_cancel {s : ℕ} {b : ℕ → ℚ}
    (hb : (∑ l ∈ Ioo 0 s, (l:ℚ) * b l) = 0) (z : ℝ) :
    (∑ l ∈ Ioo 0 s, (b l : ℝ) * (2*(l:ℝ)*z)) = 0 := by
  have he : (∑ l ∈ Ioo 0 s, (l:ℝ) * (b l : ℝ)) = 0 := by exact_mod_cast hb
  calc
    _ = (∑ l ∈ Ioo 0 s, (l:ℝ) * (b l : ℝ)) * (2*z) := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [he,zero_mul]

theorem sinhIntegrand_eq {s : ℕ} (hs : 0 < s) {b : ℕ → ℚ}
    (hb : (∑ l ∈ Ioo 0 s, (l:ℚ) * b l) = 0) (z : ℝ) :
    sinhIntegrand s b z = ∑ l ∈ Ioo 0 s, (b l:ℝ) * ((s:ℝ) * regularized ((l:ℝ)/s) (s*z)) := by
  have hs' : (s:ℝ) ≠ 0 := by positivity
  have e (l : ℕ) :
      (s:ℝ)*regularized ((l:ℝ)/s) (s*z) =
        (sinh (2*(l:ℝ)*z) - 2*(l:ℝ)*z) / (z * sinh (s*z)^2) := by
    rw [regularized,show 2*((l:ℝ)/s)*(s*z) = 2*(l:ℝ)*z by field_simp, mul_assoc (s:ℝ) z _,
      ← mul_div_assoc,mul_div_mul_left _ _ hs']
  simp_rw [e,← mul_div_assoc,mul_sub]
  rw [← Finset.sum_div, sum_sub_distrib,linear_cancel hb,sub_zero]
  rfl

theorem sinhIntegrand_eval {s : ℕ} (hs : 0 < s) {b : ℕ → ℚ}
    (hb : (∑ l ∈ Ioo 0 s, (l:ℚ) * b l) = 0) :
    IntegrableOn (sinhIntegrand s b) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi (0:ℝ), sinhIntegrand s b z) =
        ∑ l ∈ Ioo 0 s, (b l : ℝ) * H ((l:ℝ)/s) := by
  let f := fun (l : ℕ) (z : ℝ) => (b l:ℝ) * ((s:ℝ)*regularized ((l:ℝ)/s) (s*z))
  have hi (l : ℕ) (hl : l ∈ Ioo 0 s) :
      Integrable (f l) (volume.restrict (Set.Ioi (0:ℝ))) :=
    (regularized_scaled (mem_Ioo.mp hl)).1.const_mul _
  have h : sinhIntegrand s b = (fun z => ∑ l ∈ Ioo 0 s, f l z) :=
    funext (sinhIntegrand_eq hs hb)
  rw [h]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ l ∈ Ioo 0 s, ((b l : ℝ)*H ((l:ℝ)/s) + (b l:ℝ)*(2*(l:ℝ)*(1/(s:ℝ)))) := by
      apply sum_congr rfl
      intro l hl
      unfold f
      rw [integral_const_mul, (regularized_scaled (mem_Ioo.mp hl)).2]
      ring
    _ = _ := by rw [sum_add_distrib,linear_cancel hb,add_zero]

/-- Step 68, from (7) to (8). No assumption about the origin of the coefficients. -/
theorem sinhIntegrand_clausen {s : ℕ} (hs : 0 < s) {b : ℕ → ℚ}
    (hb : (∑ l ∈ Ioo 0 s, (l:ℚ) * b l) = 0) :
    (∫ z in Set.Ioi (0:ℝ), sinhIntegrand s b z) =
      ∑ l ∈ Ioo 0 s, (b l : ℝ) *
        (-2*((l:ℝ)/s) * log (2*sin (π*((l:ℝ)/s))) - clausen (2*π*((l:ℝ)/s))/π) := by
  rw [(sinhIntegrand_eval hs hb).2]
  apply sum_congr rfl
  intro l hl
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [H_eq_clausen (show (l:ℝ)/s ∈ Set.Ico (0:ℝ) 1 from
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast (mem_Ioo.mp hl).2)⟩)]

/-- Steps 68 (5), (8) and 69 (1), starting from the subtraction formula for N/Y. -/
theorem G_rational_integral {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    IntegrableOn (sinhIntegrand s (bCoeff p s)) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi (0:ℝ), sinhIntegrand s (bCoeff p s) z) = G ((p:ℝ)/s) := by
  rw [G_rational hp hs]
  exact sinhIntegrand_eval (hp.trans hs) (bCoeff_moment hp hs)

/-- If the density calculation gives this quotient of the original numerator,
the value of the integral is fixed with no further analytic assumptions. -/
theorem G_of_numerator {p s : ℕ} (hp : 0 < p) (hs : p < s) {N : ℝ → ℝ}
    (hN : ∀ z : ℝ, 0 < z → N z / sinh (s*z) = sinhSum s (bCoeff p s) z) :
    IntegrableOn (fun z : ℝ => N z / sinh (s*z)^3 / z) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi (0:ℝ), N z / sinh (s*z)^3 / z) = G ((p:ℝ)/s) := by
  have he : sinhIntegrand s (bCoeff p s) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun z => N z / sinh (s*z)^3 / z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [sinhIntegrand,← hN z hz,div_div,div_div]
    ring
  obtain ⟨hi,hv⟩ := G_rational_integral hp hs
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans hv⟩

end XXZ.Step70.Angles
end

/-! Step 68, the two expansions in step68_coefficients.md (1) and
step68_second_sum.md (1). First evaluate a general function F on the
indices reached by the subtractions. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Angles

theorem w_right_one {u : ℕ} (hu : 0 < u) :
    w u 1 = 1 / ((u:ℝ)^2 * ((u:ℝ)+1)^2) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have h : 1 / (u:ℝ) ≤ 1 / 1 :=
    one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast hu)
  rw [w,Nat.cast_one,max_eq_right (sub_nonpos.mpr h),zero_pow (by decide),sub_zero]
  field_simp
  ring

theorem w_left_one {u : ℕ} (hu : 0 < u) :
    w 1 u = (2*(u:ℝ)^2-1) / ((u:ℝ)^2 * ((u:ℝ)+1)^2) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have h := w_pair hu (by decide : 0 < 1)
  rw [w_right_one hu,Nat.cast_one] at h
  rw [eq_sub_of_add_eq' h]
  field_simp

def evalCoeff (F : ℕ → ℝ) (s k u v A B : ℕ) : ℝ :=
  ∑ l ∈ Ioo 0 s, (coefficients k u v A B l : ℝ) * F l

theorem evalCoeff_tie (F : ℕ → ℝ) (s k u v A : ℕ) : evalCoeff F s k u v A A = 0 := by
  cases k <;> simp [evalCoeff,coefficients]

theorem evalCoeff_step (F : ℕ → ℝ) {s A B : ℕ}
    (hA : A < s) (hB : 0 < B) (h : B < A) (k u v : ℕ) :
    evalCoeff F s (k+1) u v A B = w u v * (F A - F B - F (A-B)) +
      evalCoeff F s k (u+v) v (A-B) B := by
  have ha : A ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,hA⟩
  have hb : B ∈ Ioo 0 s := mem_Ioo.mpr ⟨hB,by omega⟩
  have hc : A-B ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,by omega⟩
  simp only [evalCoeff, coefficients, h,ite_true,subtractionCoeff,Rat.cast_add,Rat.cast_sub,
    apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero,cast_rationalWeight,add_mul,sub_mul,ite_mul,
    zero_mul,sum_add_distrib,sum_sub_distrib,sum_ite_eq',ha,hb,hc,mul_sub]

theorem evalCoeff_swap (F : ℕ → ℝ) (s k u v A B : ℕ) :
    evalCoeff F s k u v A B = evalCoeff F s k v u B A := by
  exact sum_congr rfl fun l _ => by rw [coefficients_swap k u v A B l]

private theorem evalCoeff_path (F : ℕ → ℝ) {s n u p k : ℕ}
    (hp : p = 1 ∨ p = 2) (hA : n*p+1 < s) (hB : p < s) (hk : n+(p-1) ≤ k) :
    evalCoeff F s k u 1 (n*p+1) p =
      (∑ i ∈ range n, w (u+i) 1 * (F ((n-i)*p+1) - F p - F ((n-i)*p+1-p))) +
      (if p = 2 then w 1 (u+n) * (F 2 - F 1 - F 1) else 0) := by
  induction n generalizing u k with
  | zero =>
    rcases hp with h | h <;> subst p
    · simp [evalCoeff_tie]
    cases k with
    | zero => omega
    | succ k =>
      simp only [zero_mul,zero_add,range_zero,sum_empty,add_zero,ite_true]
      rw [evalCoeff_swap,evalCoeff_step F hB (by decide) (by decide)]
      simp [evalCoeff_tie]
  | succ n ih =>
    rw [Nat.succ_mul] at hA ⊢
    have hp' : 0 < p := by omega
    cases k with
    | zero => omega
    | succ k =>
      rw [evalCoeff_step F hA hp' (by omega),show n*p+p+1-p = n*p+1 by omega,
        ih (u := u+1) (by omega) (by omega),sum_range_succ']
      have he (i : ℕ) : u+1+i = u+(i+1) := by omega
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.add_zero,he,Nat.succ_mul,
        show n*p+p+1-p = n*p+1 by omega]
      ring

theorem eval_numerator_one (F : ℕ → ℝ) {s : ℕ} (hs : 2 ≤ s) :
    (∑ l ∈ Ioo 0 s, (bCoeff 1 s l : ℝ) * F l) =
      ∑ i ∈ range (s-2), (F (s-(i+1)) - F 1 - F (s-(i+1)-1)) /
        (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2) := by
  have h := evalCoeff_path F (u := 1) (k := s-2) (n := s-2) (p := 1) (Or.inl rfl)
    (s := s) (by omega) (by omega) (by omega)
  rw [show (s-2)*1+1 = s-1 by omega,ite_eq_right (by decide),add_zero] at h
  refine h.trans (sum_congr rfl ?_)
  intro i hi
  rw [w_right_one (by omega),show (s-2-i)*1+1 = s-(i+1) by
    have := mem_range.mp hi
    omega]
  push_cast
  ring

theorem eval_numerator_two (F : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ l ∈ Ioo 0 (2*r+1), (bCoeff 2 (2*r+1) l : ℝ) * F l) =
      (∑ i ∈ range (r-1), (F (2*r+1-2*(i+1)) - F 2 - F (2*r+1-2*(i+1)-2)) /
        (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2)) +
      (2*(r:ℝ)^2-1) / ((r:ℝ)^2 * ((r:ℝ)+1)^2) * (F 2 - F 1 - F 1) := by
  have h := evalCoeff_path F (u := 1) (k := 2*r+1-2) (n := r-1) (p := 2) (Or.inr rfl)
    (s := 2*r+1) (by omega) (by omega) (by omega)
  rw [show (r-1)*2+1 = 2*r+1-2 by omega,ite_eq_left rfl,show 1+(r-1) = r by omega,
    w_left_one hr] at h
  refine h.trans (congrArg (· + _) (sum_congr rfl ?_))
  intro i hi
  rw [w_right_one (by omega),show (r-1-i)*2+1 = 2*r+1-2*(i+1) by
    have := mem_range.mp hi
    omega]
  push_cast
  ring

end XXZ.Step70.Angles
end

/-! Step 68. Hyperbolic products for the two numerator families. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Angles

theorem sinh_subtraction (a b : ℝ) :
    sinh (2*a) - sinh (2*b) - sinh (2*(a-b)) =
      4 * sinh a * sinh b * sinh (a-b) := by
  rw [sinh_two_mul,sinh_two_mul,sinh_two_mul,sinh_sub,cosh_sub]
  linear_combination 2*sinh b*cosh b * cosh_sq_sub_sinh_sq a -
    2*sinh a*cosh a * cosh_sq_sub_sinh_sq b

private theorem sinh_indices {a b : ℕ} (h : b ≤ a) (z : ℝ) :
    sinh (2*(a:ℝ)*z) - sinh (2*(b:ℝ)*z) - sinh (2*((a-b:ℕ):ℝ)*z) =
      4 * sinh (a*z) * sinh (b*z) * sinh ((a-b:ℕ)*z) := by
  rw [Nat.cast_sub h,mul_assoc 2,mul_assoc 2,mul_assoc 2,sub_mul]
  exact sinh_subtraction _ _

theorem sinhSum_one {s : ℕ} (hs : 2 ≤ s) (z : ℝ) :
    sinhSum s (bCoeff 1 s) z =
      ∑ i ∈ range (s-2),
        4 * sinh ((s-(i+1):ℕ)*z) * sinh z * sinh ((s-(i+1)-1:ℕ)*z) /
          (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2) := by
  refine (eval_numerator_one (fun l => sinh (2*(l:ℝ)*z)) hs).trans (sum_congr rfl ?_)
  intro i hi
  have h : 1 ≤ s-(i+1) := by have := mem_range.mp hi; omega
  rw [sinh_indices h,Nat.cast_one,one_mul]

theorem sinhSum_two {r : ℕ} (hr : 1 ≤ r) (z : ℝ) :
    sinhSum (2*r+1) (bCoeff 2 (2*r+1)) z =
      (∑ i ∈ range (r-1),
        4 * sinh ((2*r+1-2*(i+1):ℕ)*z) * sinh (2*z) * sinh ((2*r+1-2*(i+1)-2:ℕ)*z) /
          (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2)) +
      (2*(r:ℝ)^2-1) / ((r:ℝ)^2 * ((r:ℝ)+1)^2) * (4 * sinh (2*z) * sinh z ^ 2) := by
  refine (eval_numerator_two (fun l => sinh (2*(l:ℝ)*z)) hr).trans ?_
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h : 2 ≤ 2*r+1-2*(i+1) := by have := mem_range.mp hi; omega
    rw [sinh_indices h,Nat.cast_ofNat]
  · have h := sinh_indices (show 1 ≤ (2:ℕ) by decide) z
    rw [show (2:ℕ)-1 = 1 by decide,Nat.cast_one,one_mul,Nat.cast_ofNat] at h
    rw [Nat.cast_one,Nat.cast_ofNat,h]
    ring

theorem G_numerator_one {s : ℕ} (hs : 2 ≤ s) :
    G (1/s) = ∑ i ∈ range (s-2),
      D (((s-(i+1):ℕ):ℝ)/s) (1/s) / (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2) := by
  have hg := G_rational (p := 1) (s := s) (by decide) hs
  rw [Nat.cast_one] at hg
  refine (hg.trans (eval_numerator_one (fun l => H ((l:ℝ)/s)) hs)).trans (sum_congr rfl ?_)
  intro i hi
  have h : 1 ≤ s-(i+1) := by have := mem_range.mp hi; omega
  rw [D,Nat.cast_sub h,Nat.cast_one,← sub_div]

theorem G_numerator_two {r : ℕ} (hr : 1 ≤ r) :
    G (2/(2*(r:ℝ)+1)) =
      (∑ i ∈ range (r-1), D (((2*r+1-2*(i+1):ℕ):ℝ)/(2*(r:ℝ)+1)) (2/(2*(r:ℝ)+1)) /
        (((i:ℝ)+1)^2 * ((i:ℝ)+2)^2)) +
      (2*(r:ℝ)^2-1) / ((r:ℝ)^2 * ((r:ℝ)+1)^2) * D (2/(2*(r:ℝ)+1)) (1/(2*(r:ℝ)+1)) := by
  have hg := (G_rational (p := 2) (s := 2*r+1) (by decide) (by omega)).trans
    (eval_numerator_two (fun l => H ((l:ℝ)/((2*r+1:ℕ):ℝ))) hr)
  push_cast at hg
  rw [hg]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h : 2 ≤ 2*r+1-2*(i+1) := by have := mem_range.mp hi; omega
    rw [D,Nat.cast_sub h,Nat.cast_ofNat,← sub_div]
  · rw [D,show (2:ℝ)/(2*(r:ℝ)+1)-1/(2*(r:ℝ)+1) = 1/(2*(r:ℝ)+1) by ring]

end XXZ.Step70.Angles
end

/-! Step 68 (4)–(5) at p/s = 1/3. The three strings have lengths 1,2,1.
The nonzero R entries are R₀ = S₂, R₁ = R₅ = S₁/3, R₃ = 4S₁/3.
Only the length-two string has an interior term. -/
noncomputable section
open Real MeasureTheory Filter Set
namespace XXZ.Step70.Angles

def thirdU0 (z : ℝ) :=
  sinh (2*z)*cosh (3*z) + 2*(sinh z/3)*cosh (2*z) + 4*sinh z/3

def thirdU1 (z : ℝ) :=
  sinh (2*z)*cosh (2*z) + (sinh z/3)*(cosh (3*z)+cosh z) + (4*sinh z/3)*cosh z

def thirdU3 (z : ℝ) :=
  sinh (2*z) + 2*(sinh z/3)*cosh z + (4*sinh z/3)*cosh (3*z)

def thirdL0 (z : ℝ) := 4*sinh (3*z)*cosh (3*z) - 2*thirdU1 z

def thirdL2 (z : ℝ) := 4*sinh (3*z)*cosh z - thirdU1 z - thirdU3 z

def thirdNumerator (z : ℝ) :=
  2*sinh (3*z)^2*cosh z - 2*sinh (3*z)*thirdU1 z +
    (sinh (2*z)*thirdU0 z + 2*(sinh z/3)*thirdU1 z + (4*sinh z/3)*thirdU3 z)/2 -
    (sinh z/3)*(thirdL2 z - thirdL0 z)/2 - 2/3*sinh z*cosh z*sinh (3*z)

private theorem C3 (z : ℝ) : cosh (3*z) = cosh z*(1+4*sinh z^2) := by
  rw [cosh_three_mul,pow_succ (cosh z) 2,cosh_sq]
  ring

theorem thirdU0_eq (z : ℝ) : thirdU0 z = 2/3 * (2+3*sinh z^2) * sinh (3*z) := by
  rw [thirdU0,sinh_two_mul,C3,cosh_two_mul,cosh_sq,sinh_three_mul]
  linear_combination 2*sinh z*(1+4*sinh z^2) * cosh_sq_sub_sinh_sq z

theorem thirdU1_eq (z : ℝ) : thirdU1 z = 4/3 * cosh z * sinh (3*z) := by
  rw [thirdU1,sinh_two_mul,C3,cosh_two_mul,cosh_sq,sinh_three_mul]
  ring

theorem thirdU3_eq (z : ℝ) : thirdU3 z = 4/3 * cosh z * sinh (3*z) := by
  rw [thirdU3,sinh_two_mul,C3,sinh_three_mul]
  ring

theorem thirdNumerator_eq (z : ℝ) :
    thirdNumerator z = 2*sinh z^3*cosh z*sinh (3*z) := by
  rw [thirdNumerator,thirdL2,thirdL0,thirdU0_eq,thirdU1_eq,thirdU3_eq,
    sinh_two_mul,C3,sinh_three_mul]
  ring

theorem thirdQuotient {z : ℝ} (hz : 0 < z) :
    thirdNumerator z / sinh (3*z) = (sinh (4*z)-2*sinh (2*z))/4 := by
  have hn := (sinh_pos_iff.mpr (show 0 < 3*z by positivity)).ne'
  rw [thirdNumerator_eq,mul_div_cancel_right₀ _ hn,show 4*z = 2*(2*z) by ring,
    sinh_two_mul (2*z),sinh_two_mul z,cosh_two_mul,cosh_sq]
  ring

theorem thirdIntegral :
    IntegrableOn (fun z : ℝ => thirdNumerator z / sinh (3*z)^3 / z) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), thirdNumerator z / sinh (3*z)^3 / z) = G (1/3) := by
  have h := G_of_numerator (N := thirdNumerator) (p := 1) (s := 3) (by decide) (by decide)
  push_cast at h
  apply h
  intro z hz
  rw [thirdQuotient hz,sinhSum,show Finset.Ioo 0 3 = {1,2} by decide,
    Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num [bCoeff,coefficients,subtractionCoeff,rationalWeight,max_def]
  ring

/-- The multiplier B from Step 67 §2. -/
def thirdB (z : ℝ) : ℝ := 3 / (4*cosh z^2-1)

theorem thirdB_eq {z : ℝ} (hz : 0 < z) : thirdB z = 3*sinh z / sinh (3*z) := by
  have h := sinh_pos_iff.mpr hz
  rw [thirdB,cosh_sq,sinh_three_mul,show 4*(sinh z^2+1)-1 = 3+4*sinh z^2 by ring]
  field_simp
  ring

theorem thirdB_combination {z : ℝ} (hz : 0 < z) :
    (thirdB z^2+3*thirdB z)*tanh z = 18*(thirdNumerator z / sinh (3*z)^3) := by
  have hy := sinh_pos_iff.mpr (show 0 < 3*z by positivity)
  have hc := cosh_pos z
  rw [thirdB_eq hz,tanh_eq_sinh_div_cosh,thirdNumerator_eq]
  field_simp
  rw [cosh_sq,sinh_three_mul]
  ring

theorem thirdB_integral :
    IntegrableOn (fun z => (thirdB z^2+3*thirdB z)*tanh z/z) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), (thirdB z^2+3*thirdB z)*tanh z/z) = 18*G (1/3) := by
  have he : (fun z : ℝ => 18*(thirdNumerator z / sinh (3*z)^3 / z))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun z => (thirdB z^2+3*thirdB z)*tanh z/z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [thirdB_combination hz,mul_div_assoc]
  refine ⟨(thirdIntegral.1.const_mul 18).congr he,?_⟩
  rw [← integral_congr_ae he,integral_const_mul,thirdIntegral.2]

end XXZ.Step70.Angles
