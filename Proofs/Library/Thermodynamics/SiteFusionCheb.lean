import XXZ.PhaseFourSiteFusionBounds

/-! Step65_station §1.2. Use rescaled Chebyshev polynomials on
|z| = 16. For degree j ≥ 1 the two Fourier coefficients have
absolute values 1 and 16⁻²ʲ, respectively. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion
namespace Fourier

def chi (z : ℂ) := (z+z⁻¹-2)/4
def base : ℕ → ℂ[X]
  | 0 => C 2
  | 1 => C 4 * X + C 2
  | j+2 => C 4 * (X * base (j+1)) + C 2 * base (j+1) - base j

def mode (j : ℕ) : ℂ[X] := if j = 0 then 1 else C ((16^j)⁻¹) * base j

theorem base_eval (z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    (base j).eval (chi z) = z^j + z⁻¹^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp only [base,eval_C,pow_zero];ring
  | one => simp only [base,eval_C,eval_add,eval_mul,eval_X,chi,pow_one];ring
  | more j h₀ h₁ =>
    simp only [base,eval_sub,eval_add,eval_mul,eval_C,eval_X,h₀,h₁]
    unfold chi
    rw [pow_succ z (j+1),pow_succ z⁻¹ (j+1),pow_succ,pow_succ]
    field_simp
    ring

theorem base_coeff (j : ℕ) :
    (∀ k > j, (base j).coeff k = 0) ∧ (base j).coeff j ≠ 0 ∧
      ∀ k, ‖(base j).coeff k‖ ≤ 2*(16:ℝ)^j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [base,pow_zero,mul_one]
    refine ⟨fun k hk => coeff_C_of_ne_zero hk.ne',by simp,?_⟩
    intro k
    by_cases hk : k = 0 <;> simp [hk,coeff_C]
  | one =>
    refine ⟨?_,by simp [base],?_⟩
    · intro k hk
      simp [base,coeff_C_mul,coeff_X,coeff_C,show 1 ≠ k by omega,
        show k ≠ 0 by omega]
    intro k
    rcases k with _|_|k <;> norm_num [base,coeff_C_mul,coeff_X,coeff_C]
  | more j h₀ h₁ =>
    refine ⟨?_,?_,?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [base,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,
          h₀.1 _ (by omega),h₁.1 _ (by omega),h₁.1 _ (by omega)]
        ring
    · rw [base,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,
        h₀.1 _ (by omega),h₁.1 (j+2) (by omega),mul_zero,add_zero,sub_zero]
      exact mul_ne_zero (by norm_num) h₁.2.1
    intro k
    have hX : ‖(X * base (j+1)).coeff k‖ ≤ 2*(16:ℝ)^(j+1) := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul];exact h₁.2.2 _
    rw [base,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul,norm_mul,norm_ofNat,norm_ofNat]
    have hp : 0 ≤ (16:ℝ)^j := by positivity
    have ht := h₁.2.2 k
    rw [pow_succ] at hX ht
    rw [pow_succ,pow_succ]
    linarith [h₀.2.2 k]

theorem mode_coeff (j : ℕ) :
    (mode j).natDegree ≤ j ∧ (mode j).coeff j ≠ 0 ∧ ∀ k, ‖(mode j).coeff k‖ ≤ 2 := by
  by_cases hj : j = 0
  · subst j
    refine ⟨by simp [mode],by simp [mode],?_⟩
    intro k
    by_cases hk : k = 0 <;> norm_num [hk,mode,coeff_one]
  rw [mode,ite_eq_right hj,coeff_C_mul]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
    (base_coeff j).2.1,?_⟩
  · intro k hk
    rw [coeff_C_mul,(base_coeff j).1 k hk,mul_zero]
  intro k
  rw [coeff_C_mul,norm_mul,norm_inv,norm_pow,norm_ofNat,inv_mul_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact (base_coeff j).2.2 k

theorem expand {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    ∃ c : ℕ → ℂ, p = ∑ j ∈ range (n+1), C (c j) * mode j := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0,?_⟩
    simpa [mode] using
      (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp))
  | succ n ih =>
    let b := p.coeff (n+1) / (mode (n+1)).coeff (n+1)
    have hq : (p - C b * mode (n+1)).natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [coeff_sub,coeff_C_mul]
      by_cases he : k = n+1
      · unfold b;rw [he,div_mul_cancel₀ _ (mode_coeff _).2.1,sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((mode_coeff _).1.trans_lt (by omega)),mul_zero,sub_self]
    obtain ⟨c,hc⟩ := ih hq
    refine ⟨Function.update c (n+1) b,?_⟩
    rw [sum_range_succ,Function.update_self,←sub_eq_iff_eq_add,hc]
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_range.mp hj).ne]

end Fourier
end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1.2 and step65_fusion §2. On a circle of radius
16 the sum of all negative frequencies is controlled independently
of n, even when a negative frequency aliases a positive one. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion.Fourier

variable {n : ℕ} {z : ℂ} {c : ℕ → ℂ} {p : ℂ[X]} {B : ℝ}

def front (z : ℂ) (j : ℕ) := (z/16)^j
def back (z : ℂ) (j : ℕ) := (z⁻¹/16)^j

theorem front_abs (hz : ‖z‖ = 16) (j : ℕ) : ‖front z j‖ = 1 := by
  rw [front,norm_pow,norm_div,hz,norm_ofNat]
  norm_num

theorem back_abs (hz : ‖z‖ = 16) (j : ℕ) : ‖back z j‖ = (1/256:ℝ)^j := by
  rw [back,norm_pow,norm_div,norm_inv,hz,norm_ofNat]
  norm_num

theorem mode_eval (hz : ‖z‖ = 16) (j : ℕ) :
    (mode j).eval (chi z) = front z j + if j = 0 then 0 else back z j := by
  by_cases hj : j = 0
  · simp [hj,mode,front]
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  rw [mode,ite_eq_right hj,ite_eq_right hj,eval_mul,eval_C,base_eval z hn,front,back,div_pow,div_pow]
  ring

theorem back_total (n : ℕ) :
    ∑ j ∈ range n, (1/256:ℝ)^(j+1) ≤ 1/4 := by
  have he : ∑ j ∈ range n, (1/256:ℝ)^(j+1) = (∑ j ∈ range n, (1/256:ℝ)^j) * (1/256) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => pow_succ _ _
  rw [he,geom_sum_eq (by norm_num : (1/256:ℝ) ≠ 1)]
  rw [div_eq_mul_inv,show ((1/256:ℝ)-1)⁻¹ = -256/255 by norm_num]
  linarith [show 0 ≤ (1/256:ℝ)^n by positivity]

theorem mode_abs (hz : ‖z‖ = 16) (j : ℕ) : ‖(mode j).eval (chi z)‖ ≤ 2 := by
  rw [mode_eval hz]
  apply (norm_add_le _ _).trans
  rw [front_abs hz]
  split
  · norm_num
  rw [back_abs hz]
  linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/256) (by norm_num) (n:=j)]

theorem back_error (he : p = ∑ j ∈ range (n+1), C (c j) * mode j)
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B) (hz : ‖z‖ = 16) :
    ‖p.eval (chi z) - ∑ j ∈ range (n+1), c j * front z j‖ ≤ B / 4 := by
  have hb := (norm_nonneg _).trans (hc 0 (by omega))
  rw [he,eval_finsetSum]
  simp only [eval_mul,eval_C,mode_eval hz,mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [sum_range_succ']
  simp only [ite_true,mul_zero,add_zero,show ∀ j : ℕ, j+1 ≠ 0 from Nat.succ_ne_zero,
    ite_false]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range n, B * (1/256:ℝ)^(j+1) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,back_abs hz]
      exact mul_le_mul_of_nonneg_right (hc _ (mem_range.mp hj)) (by positivity)
    _ = B * ∑ j ∈ range n, (1/256:ℝ)^(j+1) := (mul_sum _ _ _).symm
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (back_total n) hb]

theorem coeff_control (he : p = ∑ j ∈ range (n+1), C (c j) * mode j)
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B) (k : ℕ) : ‖p.coeff k‖ ≤ (n+1:ℝ)*(B*2) := by
  have hb := (norm_nonneg _).trans (hc 0 (by omega))
  rw [he,finsetSum_coeff]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n+1), B*2 := by
      refine sum_le_sum fun j hj => ?_
      rw [coeff_C_mul,norm_mul]
      exact mul_le_mul (hc j (Nat.le_of_lt_succ (mem_range.mp hj))) ((mode_coeff _).2.2 k)
        (norm_nonneg _) hb
    _ = _ := by simp

theorem eval_control (he : p = ∑ j ∈ range (n+1), C (c j) * mode j)
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B) (hz : ‖z‖ = 16) :
    ‖p.eval (chi z)‖ ≤ (n+1:ℝ)*(B*2) := by
  have hb := (norm_nonneg _).trans (hc 0 (by omega))
  rw [he,eval_finsetSum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n+1), B*2 := by
      refine sum_le_sum fun j hj => ?_
      rw [eval_mul,eval_C,norm_mul]
      exact mul_le_mul (hc j (Nat.le_of_lt_succ (mem_range.mp hj))) (mode_abs hz j)
        (norm_nonneg _) hb
    _ = _ := by simp

end XXZ.Step61.Site.Fusion.Fourier

end

/-! Step65_fusion §2. Finite geometric averages over a pure rotation.
It suffices to separate its first n+1 powers, with no separation
condition between positive and negative frequencies. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Fourier

structure Grid (n : ℕ) (d : ℝ) (q : ℂ) : Prop where
  unit : ‖q‖ = 1
  gap : 0 < d
  spaced : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → d ≤ ‖q^j-q^i‖

variable {n N i j : ℕ} {q z : ℂ} {d B : ℝ} {c : ℕ → ℂ}

def geom (N : ℕ) (q : ℂ) (i j : ℕ) := ∑ m ∈ range N, (q^j/q^i)^m

theorem Grid.ne (h : Grid n d q) : q ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.unit];norm_num)

theorem Grid.same (h : Grid n d q) (N i : ℕ) : geom N q i i = N := by
  simp [geom,div_self (pow_ne_zero i h.ne)]

theorem Grid.diff (h : Grid n d q) (N : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    ‖geom N q i j‖ ≤ 2/d := by
  have hu : ‖q^j/q^i‖ = 1 := by rw [norm_div,norm_pow,norm_pow,h.unit];simp
  have hs : d ≤ ‖q^j/q^i-1‖ := by
    rw [div_sub_one (pow_ne_zero i h.ne),norm_div,norm_pow,h.unit,one_pow,div_one]
    exact h.spaced i hi j hj hne
  rw [le_div_iff₀ h.gap]
  apply (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
  rw [←norm_mul,geom,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,hu,one_pow,norm_one]
  norm_num

theorem sampled (q z : ℂ) (n N i : ℕ) (c : ℕ → ℂ) :
    (∑ m ∈ range N, (∑ j ∈ range (n+1), c j * front (z*q^m) j) / (q^i)^m) =
    ∑ j ∈ range (n+1), c j * front z j * geom N q i j := by
  simp_rw [sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [geom,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [front,front,show z*q^m/16 = z/16*q^m by ring,mul_pow,div_pow,
    ←pow_mul,←pow_mul,mul_comm m j]
  ring

theorem Grid.extract (h : Grid n d q) (hz : ‖z‖ = 16)
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B) (N : ℕ) (hi : i ≤ n) :
    ‖∑ j ∈ range (n+1), c j * front z j * geom N q i j -
       c i * front z i * N‖ ≤ (n+1:ℝ)*(B*(2/d)) := by
  let a (j : ℕ) := c j * front z j * geom N q i j
  have he : (∑ j ∈ range (n+1), a j) - c i * front z i * N =
      ∑ j ∈ range (n+1), if i = j then 0 else a j := by
    have hs : c i * front z i * N =
        ∑ j ∈ range (n+1), if i = j then a j else 0 := by
      simp [a,mem_range.mpr (Nat.lt_succ_of_le hi),h.same]
    rw [hs,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  have hb := (norm_nonneg _).trans (hc i hi)
  have hd := h.gap
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n+1), B*(2/d) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      split
      · rw [norm_zero];positivity
      next hne =>
        unfold a;rw [norm_mul,norm_mul,front_abs hz,mul_one]
        exact mul_le_mul (hc j hj') (h.diff N hi hj' hne) (norm_nonneg _) hb
    _ = _ := by simp

end XXZ.Step61.Site.Fusion.Fourier

end

/-! The first n+1 powers need only a prefix of length 8(n+1)/d.
No interpolation denominator is raised to the power n. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion.Fourier

variable {n N i : ℕ} {q z : ℂ} {d B b : ℝ} {c : ℕ → ℂ} {p : ℂ[X]}

theorem Grid.upper (h : Grid n d q) (hz : ‖z‖ = 16)
    (he : p = ∑ j ∈ range (n+1), C (c j) * mode j)
    (hc : ∀ j ≤ n, ‖c j‖ ≤ B)
    (hp : ∀ m < N, ‖p.eval (chi (z*q^m))‖ ≤ b) (i : ℕ) :
    ‖∑ j ∈ range (n+1), c j * front z j * geom N q i j‖ ≤ N*(b+B/4) := by
  rw [←sampled]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ range N, (b+B/4) := by
      refine sum_le_sum fun m hm => ?_
      have hz' : ‖z*q^m‖ = 16 := by rw [norm_mul,norm_pow,h.unit,hz,one_pow,mul_one]
      rw [norm_div,norm_pow,norm_pow,h.unit,one_pow,one_pow,div_one]
      have hg := back_error he hc hz'
      rw [norm_sub_rev] at hg
      have ht := norm_sub_norm_le (∑ j ∈ range (n+1), c j * front (z*q^m) j)
        (p.eval (chi (z*q^m)))
      linarith [hp m (mem_range.mp hm)]
    _ = _ := by simp [mul_add]

theorem Grid.inverse (h : Grid n d q) (hz : ‖z‖ = 16)
    (he : p = ∑ j ∈ range (n+1), C (c j) * mode j)
    (hN : 8*(n+1:ℝ) ≤ N*d) (hp : ∀ m < N, ‖p.eval (chi (z*q^m))‖ ≤ b) :
    ∀ j ≤ n, ‖c j‖ ≤ 2*b := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (n+1)) (fun j => ‖c j‖)
    ⟨0,mem_range.mpr (by omega)⟩
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc (j : ℕ) (hj : j ≤ n) := hm j (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₁ := h.extract hz hc N hi'
  have h₂ := h.upper hz he hc hp i
  have h₃ : (n+1:ℝ)*(‖c i‖*(2/d)) ≤ N*‖c i‖/4 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ h.gap]
    nlinarith [mul_le_mul_of_nonneg_right hN (norm_nonneg (c i))]
  have h₄ := norm_sub_norm_le (c i * front z i * N)
    (∑ j ∈ range (n+1), c j * front z j * geom N q i j)
  rw [norm_sub_rev,norm_mul,norm_mul,front_abs hz,norm_natCast,mul_one] at h₄
  have h₅ : 0 < (N:ℝ) := by
    by_contra! h₀
    have := mul_nonpos_of_nonpos_of_nonneg h₀ h.gap.le
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro j hj
  apply (hc j hj).trans
  exact (mul_le_mul_iff_right₀ h₅).mp (by linarith)

end XXZ.Step61.Site.Fusion.Fourier

end
