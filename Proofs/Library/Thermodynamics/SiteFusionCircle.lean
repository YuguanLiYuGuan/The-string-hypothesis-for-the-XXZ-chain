import Mathlib.Analysis.Complex.ExponentialBounds
import XXZ.PhaseFourSiteFusionCheb

/-! Step65_station §1.2. For pure imaginary anisotropy, all the
shifted rapidities have the same real part. A uniform estimate on
the deviation of tanh from 1 gives a lower bound on every prefix
sum, including arbitrarily late prefixes. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Step37.FcWronskian XXZ.Step61.Site.Fusion.Fourier

variable {η u : ℂ}

theorem pure_pow (hi : η.re = 0) (j : ℕ) : ‖exp (j * η)‖ = 1 := by
  simp [norm_exp,mul_re,hi]

theorem center_bounds (hu : ‖exp u‖ = 4) : 1 ≤ u.re ∧ u.re ≤ 2 := by
  rw [norm_exp] at hu
  constructor
  · apply Real.exp_le_exp.mp
    linarith [Real.exp_one_lt_three]
  apply Real.exp_le_exp.mp
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_two]

theorem pure_center (hi : η.re = 0) (hu : ‖exp u‖ = 4) (j : ℕ) :
    ‖exp (shift η u j)‖ = 4 := by
  rw [shift,exp_add,norm_mul,hu,pure_pow hi, mul_one]

theorem weight_near (hu : ‖exp u‖ = 4) (η : ℂ) : ‖weight η u - 2*sinh η‖ ≤ ‖sinh η‖ := by
  have ha : ‖exp (-u)‖ = 1/4 := by rw [exp_neg,norm_inv,hu];norm_num
  have hb : 1/2 ≤ ‖cosh u‖ := by
    rw [cosh,norm_div,norm_ofNat]
    have hh := norm_sub_norm_le (exp u) (-exp (-u))
    rw [norm_neg,sub_neg_eq_add] at hh
    linarith
  have hc : ‖sinh u-cosh u‖ = 1/4 := by
    rw [sinh,cosh,show (exp u-exp (-u))/2-(exp u+exp (-u))/2 = -exp (-u) by ring,
      norm_neg,ha]
  have hd : cosh u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he : weight η u-2*sinh η = 2*sinh η*(sinh u-cosh u)/cosh u := by
    rw [weight]
    field_simp
  rw [he,norm_div,norm_mul,hc,norm_mul,norm_ofNat,div_le_iff₀
    (show 0 < ‖cosh u‖ by linarith)]
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (sinh η))]

theorem total_abs (hi : η.re = 0) (hu : ‖exp u‖ = 4) (j : ℕ) :
    j*‖sinh η‖ ≤ ‖total η u j‖ ∧ ‖total η u j‖ ≤ 3*j*‖sinh η‖ := by
  have hd : ‖total η u j - j*(2*sinh η)‖ ≤ j*‖sinh η‖ := by
    have he : (j:ℂ)*(2*sinh η) = ∑ _k ∈ range j, (2*sinh η) := by simp
    rw [total,he,←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ range j, ‖sinh η‖ := sum_le_sum fun k _ => weight_near (pure_center hi hu k) η
      _ = _ := by simp
  have hp : ‖(j:ℂ)*(2*sinh η)‖ = j*(2*‖sinh η‖) := by
    rw [norm_mul,norm_natCast,norm_mul,norm_ofNat]
  have h₁ := norm_sub_norm_le (j*(2*sinh η)) (total η u j)
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le (total η u j) (j*(2*sinh η))
  constructor <;> linarith

def rotation (η : ℂ) := exp (2*η)
def start (η u : ℂ) := exp (2*(u-η/2))

theorem rotation_abs (hi : η.re = 0) : ‖rotation η‖ = 1 := by simp [rotation,norm_exp,hi]

theorem start_abs (hi : η.re = 0) (hu : ‖exp u‖ = 4) : ‖start η u‖ = 16 := by
  rw [norm_exp] at hu
  rw [start,norm_exp,two_mul,add_re,sub_re,div_ofNat_re,hi,zero_div,sub_zero,
    Real.exp_add,hu]
  norm_num

theorem exp_chi (v : ℂ) : s v = chi (exp (2*v)) := by
  rw [s,sinh,chi,two_mul,exp_add,exp_neg]
  have h := exp_ne_zero v
  field_simp;ring

theorem xi_circle (η u : ℂ) (j : ℕ) : xi η u j = chi (start η u * rotation η ^ j) := by
  rw [xi,exp_chi,start,rotation,←exp_nat_mul,←exp_add,shift]
  congr 2
  ring

theorem rotation_grid {n : ℕ} {δ : ℝ} (hi : η.re = 0) (hd : 0 < δ)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → δ ≤ ‖sinh (j*η)‖) : Grid n δ (rotation η) := by
  have hh (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) : δ ≤ ‖rotation η ^ j - 1‖ := by
    have he : rotation η ^ j - 1 = 2 * sinh (j*η) * exp (j*η) := by
      rw [rotation,←exp_nat_mul,show (j:ℂ)*(2*η) = j*η+j*η by ring,exp_add,sinh,exp_neg]
      have := exp_ne_zero (j*η)
      field_simp
    rw [he,norm_mul,norm_mul,pure_pow hi,norm_ofNat]
    linarith [hp j hj hn]
  have hg (i j : ℕ) (hij : i < j) (hj : j ≤ n) : δ ≤ ‖rotation η ^ j - rotation η ^ i‖ := by
    have he : rotation η ^ j - rotation η ^ i = (rotation η ^ (j-i)-1)*rotation η ^ i := by
      rw [sub_mul,one_mul,←pow_add,Nat.sub_add_cancel hij.le]
    rw [he,norm_mul,norm_pow,rotation_abs hi,one_pow,mul_one]
    exact hh _ (by omega) (by omega)
  refine ⟨rotation_abs hi,hd,?_⟩
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hg _ _ h hj
  rw [norm_sub_rev]
  exact hg _ _ h hi

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1.2. A rotation prefix can start at any index.
In particular, if one polynomial is multiplied by a linearly growing
weight, a sufficiently late prefix removes the bounded second term. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion.Fourier

variable {n N i : ℕ} {q z : ℂ} {d B : ℝ} {p : ℂ[X]}

def CircleBound (n : ℕ) (p : ℂ[X]) (B : ℝ) :=
  (∀ k, ‖p.coeff k‖ ≤ 4*(n+1:ℝ)*B) ∧
  ∀ z : ℂ, ‖z‖ = 16 → ‖p.eval (chi z)‖ ≤ 4*(n+1:ℝ)*B

theorem Grid.control (h : Grid n d q) (hz : ‖z‖ = 16)
    (hdeg : p.natDegree ≤ n) (hN : 8*(n+1:ℝ) ≤ N*d)
    (hp : ∀ m < N, ‖p.eval (chi (z*q^(i+m)))‖ ≤ B) :
    CircleBound n p B := by
  obtain ⟨c,he⟩ := expand hdeg
  have hz' : ‖z*q^i‖ = 16 := by rw [norm_mul,hz,norm_pow,h.unit,one_pow,mul_one]
  have hc := h.inverse hz' he hN (b:=B) (fun m hm => by rw [mul_assoc,←pow_add];exact hp m hm)
  unfold CircleBound
  rw [show 4*(n+1:ℝ)*B = (n+1:ℝ)*(2*B*2) by ring]
  exact ⟨coeff_control he hc, fun _ hw => eval_control he hc hw⟩

theorem some_bound (hp : p.natDegree ≤ n) :
    ∃ B : ℝ, ∀ z : ℂ, ‖z‖ = 16 → ‖p.eval (chi z)‖ ≤ B := by
  obtain ⟨c,he⟩ := expand hp
  obtain ⟨i,_,hm⟩ := exists_max_image (range (n+1)) (fun j => ‖c j‖)
    ⟨0,mem_range.mpr (by omega)⟩
  exact ⟨_,fun _ hz => eval_control he
    (fun j hj => hm j (mem_range.mpr (Nat.lt_succ_of_le hj))) hz⟩

theorem samples (n : ℕ) (hd : 0 < d) (hle : d ≤ 1) :
    ∃ N : ℕ, 8*(n+1:ℝ) ≤ N*d ∧ (N+1:ℝ)*d ≤ 10*(n+1:ℝ) := by
  let N := ⌈8*(n+1:ℝ)/d⌉₊
  have hn : 0 ≤ 8*(n+1:ℝ)/d := by positivity
  have h₁ : 8*(n+1:ℝ)/d ≤ N := Nat.le_ceil _
  have h₂ : (N:ℝ) < 8*(n+1:ℝ)/d+1 := Nat.ceil_lt_add_one hn
  have h₃ := (lt_div_iff₀ hd).mp (show (N:ℝ)-1 < 8*(n+1:ℝ)/d by linarith)
  exact ⟨N,(div_le_iff₀ hd).mp h₁,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

end XXZ.Step61.Site.Fusion.Fourier

end

/-! Step65_station §1.2, step65_fusion §§1–2. At a fixed chain
and fixed angle the second polynomial is bounded on the sampling
circle. An arbitrarily late finite prefix bounds the first polynomial
without knowing that bound. For the second polynomial a prefix
starting at 2 suffices. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step61.Site.Fusion
open XXZ.Step61.Site.Fusion.Fourier

variable {n N : ℕ} {η u : ℂ} {δ E : ℝ} {A B : ℂ[X]}

structure Data (n : ℕ) (η u : ℂ) (δ E : ℝ) (A B : ℂ[X]) : Prop where
  grid : Grid n δ (rotation η)
  imag : η.re = 0
  circle : ‖exp u‖ = 4
  regular : 0 < ‖sinh η‖
  pos : 0 < E
  left : A.natDegree ≤ n
  right : B.natDegree ≤ n
  samples : ∀ j : ℕ, 2 ≤ j →
    ‖total η u j * A.eval (xi η u j) + B.eval (xi η u j)‖ ≤ j * ‖sinh η‖ * E

theorem pure_sinh_le (hi : η.re = 0) : ‖sinh η‖ ≤ 1 := by
  rw [sinh,norm_div,norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (norm_sub_le _ _).trans
  rw [norm_exp,norm_exp,neg_re,hi,neg_zero,Real.exp_zero]
  norm_num

theorem Data.first (h : Data n η u δ E A B) (hN : 8*(n+1:ℝ) ≤ N*δ) :
    CircleBound n A (2*E) := by
  obtain ⟨C,hC⟩ := some_bound h.right
  have he := mul_pos h.regular h.pos
  obtain ⟨i,hi⟩ := exists_nat_gt (C/(‖sinh η‖*E))
  apply h.grid.control (start_abs h.imag h.circle) h.left hN (i:=i+2)
  intro m _
  let j := i+2+m
  rw [←xi_circle]
  have hj : 2 ≤ j := by unfold j;omega
  have hc : C ≤ (j:ℝ)*‖sinh η‖*E := by
    rw [mul_assoc]
    have hij : (i:ℝ) ≤ j := Nat.cast_le.mpr (by unfold j;omega)
    exact (div_le_iff₀ he).mp (hi.le.trans hij)
  have hv : ‖B.eval (xi η u j)‖ ≤ C := by
    rw [xi_circle]
    exact hC _ (by rw [norm_mul,norm_pow,rotation_abs h.imag,one_pow,mul_one,
      start_abs h.imag h.circle])
  have ht := h.samples j hj
  have h₀ := norm_sub_le (total η u j * A.eval (xi η u j) + B.eval (xi η u j))
    (B.eval (xi η u j))
  rw [add_sub_cancel_right,norm_mul] at h₀
  have hp : 0 < (j:ℝ)*‖sinh η‖ := mul_pos (Nat.cast_pos.mpr (by omega)) h.regular
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (mul_le_mul_of_nonneg_right (total_abs h.imag h.circle j).1 (norm_nonneg _)).trans
  linarith

theorem Data.second (h : Data n η u δ E A B) (hN : 8*(n+1:ℝ) ≤ N*δ)
    (hu : (N+1:ℝ)*δ ≤ 10*(n+1:ℝ)) :
    CircleBound n B (250*(n+1:ℝ)^2*E/δ) := by
  have hA := h.first hN
  apply h.grid.control (start_abs h.imag h.circle) h.right hN (i:=2)
  intro m hm
  let j := 2+m
  rw [←xi_circle]
  have hj : 2 ≤ j := by unfold j;omega
  have hv : ‖A.eval (xi η u j)‖ ≤ 4*(n+1:ℝ)*(2*E) := by
    rw [xi_circle]
    exact hA.2 _ (by rw [norm_mul,norm_pow,rotation_abs h.imag,one_pow,mul_one,
      start_abs h.imag h.circle])
  have ht := (h.samples j hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg j) (pure_sinh_le h.imag)) h.pos.le)
  have h₀ := norm_sub_le (total η u j * A.eval (xi η u j) + B.eval (xi η u j))
    (total η u j * A.eval (xi η u j))
  rw [add_sub_cancel_left,norm_mul] at h₀
  have h₁ := ((total_abs h.imag h.circle j).2.trans
    (mul_le_of_le_one_right (by positivity) (pure_sinh_le h.imag)))
  have h₂ := mul_le_mul h₁ hv (norm_nonneg _) (by positivity)
  have he := h.pos
  have hd := h.grid.gap
  calc
    _ ≤ 25*(n+1:ℝ)*E*j := by
      have hp : 0 ≤ (j:ℝ)*n*E := by positivity
      linarith
    _ ≤ 25*(n+1:ℝ)*E*(N+1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (show j ≤ N+1 by unfold j;omega)
    _ ≤ 250*(n+1:ℝ)^2*E/δ := by
      rw [le_div_iff₀ hd]
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 25*(n+1:ℝ)*E by positivity)]

end XXZ.Step61.Site.Fusion

end
