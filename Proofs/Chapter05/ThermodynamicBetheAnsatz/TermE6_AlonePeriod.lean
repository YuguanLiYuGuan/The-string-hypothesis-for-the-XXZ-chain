import AnnalsGibbs.ClaudeTBATermE5

/-!
The extra site without temperature pairs: the value of (5.24) at b = 0 (12_endpoints.tex:250-257).

For n = 0 the auxiliary trace over V_{D-1} contains only the D - 1 diagonal factors of the extra site.  With r = w - y,
w = x₀ + iπ, it is

  N_D(ε, ζ; y) = Σ_{j=0}^{D-1} e^{ζ(j-(D-1)/2)} ∏_{i=1}^{D-1} φ(r - (D-2i)η - ε 1{i+j ≥ D}).

These functions and 𝒯_D = χ_D(z) satisfy all the identities in `TermData`, so the list has no contradiction.  Directly from the
definition δ_* log 𝒯_2(0) = -½ tanh(z/2) tanh(x₀/2).  The comparison of the chain with the integral equations then gives the
right side of (5.24) at b = 0: it is -½ tanh(z/2) tanh(X/2) for every real X.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus Tay Taylor

namespace Term

/-! ### The trace of the diagonal weights -/

section Weights

/-- Σ_{j<D} e^{ζ(j-(D-1)/2)} ∏_{k<j} μ(r + (D-2-2k)η). -/
def tw (η : ℂ) (μ : ℂ → ℂ) (ζ : ℂ) (D : ℕ) (r : ℂ) : ℂ :=
  ∑ j ∈ Finset.range D, Complex.exp (ζ * (j - ((D:ℂ) - 1) / 2)) * ∏ k ∈ Finset.range j, μ (r + ((D:ℂ) - 2 - 2 * (k:ℂ)) * η)

variable (η : ℂ) (μ : ℂ → ℂ) (ζ r : ℂ)

theorem tw_one : tw η μ ζ 1 r = 1 := by unfold tw; simp

theorem tw_two : tw η μ ζ 2 r = Complex.exp (-(ζ/2)) + Complex.exp (ζ/2) * μ r := by
  unfold tw
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.prod_range_zero, Finset.prod_range_one, mul_one]
  rw [show ζ * (((0:ℕ):ℂ) - (((2:ℕ):ℂ) - 1) / 2) = -(ζ/2) by push_cast; ring,
    show ζ * (((1:ℕ):ℂ) - (((2:ℕ):ℂ) - 1) / 2) = ζ/2 by push_cast; ring,
    show r + (((2:ℕ):ℂ) - 2 - 2 * ((0:ℕ):ℂ)) * η = r by push_cast; ring]

/-- The three-term relation with the multiplier μ(r - dη), d = D - 1. -/
theorem tw_three (d : ℕ) : tw η μ ζ (d+1) (r + η) * tw η μ ζ 2 (r - d * η) =
    tw η μ ζ (d+2) r + μ (r - d * η) * tw η μ ζ d (r + 2 * η) := by
  set A : ℕ → ℂ := fun j => ∏ k ∈ Finset.range j, μ (r + ((d:ℂ) - 2 * (k:ℂ)) * η) with hA
  have e1 : tw η μ ζ (d+1) (r + η) = ∑ j ∈ Finset.range (d+1), Complex.exp (ζ * (j - (d:ℂ) / 2)) * A j := by
    unfold tw
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ζ * ((j:ℂ) - (((d+1:ℕ):ℂ) - 1) / 2) = ζ * (j - (d:ℂ) / 2) by push_cast; ring]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg μ ?_)
    push_cast; ring
  have e2 : tw η μ ζ (d+2) r = ∑ j ∈ Finset.range (d+1), Complex.exp (ζ * (j - ((d:ℂ) + 1) / 2)) * A j +
      Complex.exp (ζ * (((d:ℂ) + 1) / 2)) * (A d * μ (r - d * η)) := by
    unfold tw
    rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [show ζ * ((j:ℂ) - (((d+2:ℕ):ℂ) - 1) / 2) = ζ * (j - ((d:ℂ) + 1) / 2) by push_cast; ring]
      refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg μ ?_)
      push_cast; ring
    · rw [show ζ * (((d+1:ℕ):ℂ) - (((d+2:ℕ):ℂ) - 1) / 2) = ζ * (((d:ℂ) + 1) / 2) by push_cast; ring, Finset.prod_range_succ]
      refine congrArg _ (congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => congrArg μ ?_) (congrArg μ ?_))
      · push_cast; ring
      · push_cast; ring
  have e3 : tw η μ ζ d (r + 2 * η) = ∑ j ∈ Finset.range d, Complex.exp (ζ * (j - ((d:ℂ) - 1) / 2)) * A j := by
    unfold tw
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg μ ?_)
    ring
  have f1 : (∑ j ∈ Finset.range (d+1), Complex.exp (ζ * (j - (d:ℂ) / 2)) * A j) * Complex.exp (-(ζ/2)) =
      ∑ j ∈ Finset.range (d+1), Complex.exp (ζ * (j - ((d:ℂ) + 1) / 2)) * A j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; ring
  have f2 : (∑ j ∈ Finset.range (d+1), Complex.exp (ζ * (j - (d:ℂ) / 2)) * A j) * Complex.exp (ζ/2) =
      ∑ j ∈ Finset.range d, Complex.exp (ζ * (j - ((d:ℂ) - 1) / 2)) * A j + Complex.exp (ζ * (((d:ℂ) + 1) / 2)) * A d := by
    rw [Finset.sum_mul, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [mul_right_comm, ← Complex.exp_add]
      congr 2; ring
    · rw [mul_right_comm, ← Complex.exp_add]
      congr 2; ring
  rw [tw_two, e1, e2, e3]
  linear_combination f1 + μ (r - d * η) * f2

/-- The relation for D = s + 1, s = d + 2: the two ends of the trace and the interior. -/
theorem tw_last (d : ℕ) : tw η μ ζ (d+3) r = μ (r + ((d:ℂ) + 1) * η) * tw η μ ζ (d+1) r +
    (Complex.exp (-(ζ * (((d:ℂ) + 2) / 2))) + Complex.exp (ζ * (((d:ℂ) + 2) / 2)) *
      ∏ k ∈ Finset.range (d+2), μ (r + ((d:ℂ) + 1 - 2 * (k:ℂ)) * η)) := by
  have e1 : tw η μ ζ (d+3) r = ∑ j ∈ Finset.range (d+3), Complex.exp (ζ * (j - ((d:ℂ) + 2) / 2)) *
      ∏ k ∈ Finset.range j, μ (r + ((d:ℂ) + 1 - 2 * (k:ℂ)) * η) := by
    unfold tw
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ζ * ((j:ℂ) - (((d+3:ℕ):ℂ) - 1) / 2) = ζ * (j - ((d:ℂ) + 2) / 2) by push_cast; ring]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => congrArg μ ?_)
    push_cast; ring
  have e2 : μ (r + ((d:ℂ) + 1) * η) * tw η μ ζ (d+1) r = ∑ j ∈ Finset.range (d+1),
      Complex.exp (ζ * (((j+1:ℕ):ℂ) - ((d:ℂ) + 2) / 2)) * ∏ k ∈ Finset.range (j+1), μ (r + ((d:ℂ) + 1 - 2 * (k:ℂ)) * η) := by
    unfold tw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_range_succ', show ζ * (((j+1:ℕ):ℂ) - ((d:ℂ) + 2) / 2) = ζ * (j - (((d+1:ℕ):ℂ) - 1) / 2) by push_cast; ring,
      show r + ((d:ℂ) + 1 - 2 * ((0:ℕ):ℂ)) * η = r + ((d:ℂ) + 1) * η by push_cast; ring]
    have e3 : ∏ k ∈ Finset.range j, μ (r + (((d+1:ℕ):ℂ) - 2 - 2 * (k:ℂ)) * η) =
        ∏ k ∈ Finset.range j, μ (r + ((d:ℂ) + 1 - 2 * ((k+1:ℕ):ℂ)) * η) :=
      Finset.prod_congr rfl fun k _ => congrArg μ (by push_cast; ring)
    rw [e3]; ring
  rw [e1, Finset.sum_range_succ, Finset.sum_range_succ', e2, Finset.prod_range_zero, mul_one,
    show ζ * (((0:ℕ):ℂ) - ((d:ℂ) + 2) / 2) = -(ζ * (((d:ℂ) + 2) / 2)) by push_cast; ring,
    show ζ * (((d+2:ℕ):ℂ) - ((d:ℂ) + 2) / 2) = ζ * (((d:ℂ) + 2) / 2) by push_cast; ring]
  ring

/-- The product at the end of the trace is F(r-ε)/F(r). -/
theorem prod_mulR (s : ℕ) (ε : ℂ) :
    ∏ k ∈ Finset.range s, mulR (r + ((s:ℂ) - 1 - 2 * (k:ℂ)) * η) ε = FF s η (r - ε) / FF s η r := by
  unfold mulR FF
  rw [Finset.prod_div_distrib, ← Finset.prod_range_reflect (fun j => Raw.phiH (r - ε + (2 * (j:ℂ) + 1 - s) * η)),
    ← Finset.prod_range_reflect (fun j => Raw.phiH (r + (2 * (j:ℂ) + 1 - s) * η))]
  have h : ∀ k ∈ Finset.range s, ((s - 1 - k : ℕ) : ℂ) = (s:ℂ) - 1 - k := fun k hk => by
    have := Finset.mem_range.1 hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun k hk => congrArg _ ?_) (Finset.prod_congr rfl fun k hk => congrArg _ ?_)
  · rw [h k hk]; ring
  · rw [h k hk]; ring

/-- Σ_{j<D} e^{z(j-(D-1)/2)} = χ_D(z). -/
theorem sum_exp_chi (z : ℝ) : ∀ D : ℕ, ∑ j ∈ Finset.range D, Complex.exp (z * (j - ((D:ℂ) - 1) / 2)) = ((chi z D : ℝ) : ℂ)
  | 0 => by simp [chi_zero]
  | D+1 => by
    rw [Finset.sum_range_succ', chi_succ_exp]
    push_cast
    rw [← sum_exp_chi z D, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [← Complex.exp_add]
      congr 1; ring
    · congr 1; ring

end Weights

/-! ### Laurent polynomials in e^{y/2} -/

/-- A finite sum of terms c(ε) e^{my/2} with |m| ≤ K has the form used in `TermData`. -/
theorem coef_of_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ → ℂ) (m : ι → ℤ) {K : ℤ} (hm : ∀ i ∈ S, m i ∈ Finset.Icc (-K) K)
    (hc : ∀ i ∈ S, DifferentiableAt ℂ (c i) 0) : ∃ C : ℤ → ℂ → ℂ, (∀ k, DifferentiableAt ℂ (C k) 0) ∧ ∀ ε y : ℂ,
      ∑ i ∈ S, c i ε * Complex.exp (m i * y / 2) = ∑ k ∈ Finset.Icc (-K) K, C k ε * Complex.exp (k * y / 2) := by
  classical
  refine ⟨fun k ε => ∑ i ∈ S with m i = k, c i ε, fun k => DifferentiableAt.fun_sum fun i hi => hc i (Finset.mem_filter.1 hi).1,
    fun ε y => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- φ(a - y) = ½ e^{a/2} e^{-y/2} - ½ e^{-a/2} e^{y/2}. -/
theorem phiH_split (a y : ℂ) : Raw.phiH (a - y) =
    Complex.exp (a/2) / 2 * Complex.exp (-(y/2)) + -(Complex.exp (-(a/2)) / 2) * Complex.exp (y/2) := by
  unfold Raw.phiH Complex.sinh
  rw [show (a - y)/2 = a/2 + -(y/2) by ring, Complex.exp_add, show -(a/2 + -(y/2)) = -(a/2) + y/2 by ring, Complex.exp_add]
  ring

/-! ### The extra site alone -/

section Alone
variable {α : ℝ} {J p : ℕ} {z x₀ : ℝ}

/-- The trace over V_{D-1} of the diagonal factors of the extra site at w = x₀ + iπ, without temperature pairs. -/
def wN (α x₀ : ℝ) (D : ℕ) (_ : Fin 0 → ℂ) (ε : ℂ) (ζ : ℝ) (y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range D, Complex.exp (ζ * (j - ((D:ℂ) - 1) / 2)) * ∏ i ∈ Finset.Icc 1 (D-1),
    Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (i:ℂ)) * etaP α - if D ≤ i + j then ε else 0)

/-- 𝒯_D of the extra site alone is the trace of the ratios φ(·-ε)/φ(·). -/
theorem calT_wN {y : ℂ} (h : offW α x₀ y) {D : ℕ} (hD : 1 ≤ D) (lam : Fin 0 → ℂ) (ζ : ℝ) (ε : ℂ) :
    calT α x₀ (wN α x₀) D lam ζ ε y = tw (etaP α) (fun r => mulR r ε) ζ D (x₀ + π * Complex.I - y) := by
  unfold calT wN exD tw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  refine congrArg _ ?_
  have h1 : ∀ i ∈ Finset.Icc 1 (D-1),
      Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (i:ℂ)) * etaP α - if D ≤ i + j then ε else 0) /
        Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (i:ℂ)) * etaP α) =
      if D ≤ i + j then mulR (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (i:ℂ)) * etaP α) ε else 1 := fun i _ => by
    split_ifs with h2
    · rfl
    · have h3 := h (D - 2 * i)
      push_cast at h3
      rw [sub_zero, div_self h3]
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_nbij' (fun i => D - 1 - i) (fun k => D - 1 - k) (fun i hi => ?_) (fun k hk => ?_) (fun i hi => ?_)
    (fun k hk => ?_) (fun i hi => ?_)
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
    have := Finset.mem_Icc.1 h4
    exact Finset.mem_range.2 (by omega)
  · have := Finset.mem_range.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), by omega⟩
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
    have := Finset.mem_Icc.1 h4
    change D - 1 - (D - 1 - i) = i
    omega
  · have := Finset.mem_range.1 hk
    change D - 1 - (D - 1 - k) = k
    omega
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
    have h6 := Finset.mem_Icc.1 h4
    have h7 : ((D - 1 - i : ℕ) : ℂ) = (D:ℂ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    change mulR _ ε = mulR (x₀ + π * Complex.I - y + ((D:ℂ) - 2 - 2 * ((D - 1 - i : ℕ) : ℂ)) * etaP α) ε
    rw [h7]
    congr 1; ring

/-- The identities (3.20)-(3.23) and (4.29) for the column without sites: 𝒯_D = χ_D(z). -/
theorem alone_base (hJ : 1 ≤ J) : FusionP α J p z (fun _ : Fin 0 => 1) (fun _ => 0) univ
    (fun D _ _ => ((chi z D : ℝ) : ℂ)) (fun D _ _ => ((chi z D : ℝ) : ℂ)) where
  nhds := univ_mem
  first lam _ y := by simp [remS, chi_one]
  fusion lam _ D hD y := by
    obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
    have h := chi_sq_sub z E 1
    rw [Nat.add_sub_cancel, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    linarith
  closing lam _ y := by
    have h2 := dimD_two (α := α) hJ
    obtain ⟨d, hd⟩ : ∃ d, dimD α J = d + 1 := ⟨dimD α J - 1, by omega⟩
    have h3 := chi_succ_cosh z (d+1)
    have h4 := chi_rec z d
    have e1 : epsS α p (fun _ : Fin 0 => 1) = 1 := by simp [epsS, downS]
    change ((chi z (dimD α J + 1) : ℝ) : ℂ) = ((chi z (dimD α J - 1) : ℝ) : ℂ) +
      2 * epsS α p (fun _ : Fin 0 => 1) * ((Real.cosh (dimD α J * z / 2) : ℝ) : ℂ) * ((chi z 1 : ℝ) : ℂ)
    rw [e1, hd, Nat.add_sub_cancel, chi_one, Complex.ofReal_one, mul_one, mul_one]
    have h5 : chi z (d+1+1) = chi z d + 2 * Real.cosh (((d+1:ℕ):ℝ) * z / 2) := by linarith
    rw [h5]
    push_cast; ring
  period _ _ _ := rfl
  reduced lam _ D _ y := by simp [remS]
  entire _ _ D _ := differentiable_const _
  vacuum D _ y := by simp
  degree D _ := by
    refine ⟨fun _ _ => ((chi z D : ℝ) : ℂ), fun _ => continuousAt_const, fun lam _ => ⟨rfl, rfl, fun y => ?_⟩⟩
    simp [downS]

/-- The numerators are Laurent polynomials in e^{y/2} of degree D - 1 with coefficients that are differentiable in ε. -/
theorem wN_degree (α x₀ ζ : ℝ) (D : ℕ) : ∃ C : ℤ → ℂ → ℂ, (∀ m, DifferentiableAt ℂ (C m) 0) ∧ ∀ (lam : Fin 0 → ℂ) (ε y : ℂ),
    wN α x₀ D lam ε ζ y = ∑ m ∈ Finset.Icc (-(D - 1 : ℕ) : ℤ) (D - 1 : ℕ), C m ε * Complex.exp (m * y / 2) := by
  classical
  set a : ℕ → ℕ → ℂ → ℂ := fun j i ε => x₀ + π * Complex.I - ((D:ℂ) - 2 * (i:ℂ)) * etaP α - if D ≤ i + j then ε else 0 with ha
  have hd : ∀ j i, Differentiable ℂ (a j i) := fun j i => by
    simp only [ha]
    split_ifs
    · fun_prop
    · fun_prop
  set S := Finset.Icc 1 (D-1) with hS
  have hcard : S.card = D - 1 := by rw [hS, Nat.card_Icc]; omega
  obtain ⟨C, h1, h2⟩ := coef_of_sum (Finset.range D ×ˢ S.powerset)
    (fun q ε => Complex.exp (ζ * (q.1 - ((D:ℂ) - 1) / 2)) *
      ((∏ i ∈ q.2, Complex.exp (a q.1 i ε / 2) / 2) * ∏ i ∈ S \ q.2, -(Complex.exp (-(a q.1 i ε / 2)) / 2)))
    (fun q => ((S \ q.2).card : ℤ) - q.2.card) (K := ((D - 1 : ℕ) : ℤ)) (fun q hq => by
      have h3 := Finset.mem_powerset.1 (Finset.mem_product.1 hq).2
      have h4 := Finset.card_le_card h3
      have h5 := Finset.card_sdiff_add_card_eq_card h3
      rw [hcard] at h4 h5
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩) (fun q _ => by
      refine (differentiableAt_const _).mul (DifferentiableAt.mul ?_ ?_)
      · exact DifferentiableAt.fun_finsetProd fun i _ => (((hd q.1 i).div_const 2).cexp.div_const 2) 0
      · exact DifferentiableAt.fun_finsetProd fun i _ => ((((hd q.1 i).div_const 2).neg.cexp.div_const 2).neg) 0)
  refine ⟨C, h1, fun lam ε y => ?_⟩
  rw [← h2, Finset.sum_product]
  unfold wN
  refine Finset.sum_congr rfl fun j _ => ?_
  have h6 : ∀ i ∈ S, Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (i:ℂ)) * etaP α - if D ≤ i + j then ε else 0) =
      Complex.exp (a j i ε / 2) / 2 * Complex.exp (-(y/2)) + -(Complex.exp (-(a j i ε / 2)) / 2) * Complex.exp (y/2) := by
    intro i _
    rw [← phiH_split]
    congr 1
    simp only [ha]; ring
  rw [Finset.prod_congr rfl h6, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  have h7 : Complex.exp ((((S \ t).card : ℤ) - (t.card : ℤ) : ℤ) * y / 2) =
      Complex.exp (t.card * -(y/2)) * Complex.exp ((S \ t).card * (y/2)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [h7]
  ring

/-- At ε = 0 the ratios are 1 and the trace is the character. -/
theorem alone_even {ζ : ℝ} (hζ : ζ = z ∨ ζ = -z) {D : ℕ} (hD : 1 ≤ D) {y : ℂ} (hy : offW α x₀ y) (lam : Fin 0 → ℂ) :
    calT α x₀ (wN α x₀) D lam ζ 0 y = ((chi z D : ℝ) : ℂ) := by
  rw [calT_wN hy hD]
  have h1 : ((chi z D : ℝ) : ℂ) = ((chi ζ D : ℝ) : ℂ) := by
    rcases hζ with rfl | rfl
    · rfl
    · rw [chi_neg]
  rw [h1, ← sum_exp_chi]
  unfold tw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_one fun k _ => ?_, mul_one]
  refine mulR_zero ?_
  have h2 := hy (-(D - 2 - 2 * k))
  push_cast at h2
  have h3 : x₀ + π * Complex.I - y - -((D:ℂ) - 2 - 2 * (k:ℂ)) * etaP α =
      x₀ + π * Complex.I - y + ((D:ℂ) - 2 - 2 * (k:ℂ)) * etaP α := by ring
  rwa [h3] at h2

theorem alone_three (ζ : ℝ) {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : offW α x₀ y) (lam : Fin 0 → ℂ) (ε : ℂ) :
    calT α x₀ (wN α x₀) (d+1) lam ζ ε (y - etaP α) * calT α x₀ (wN α x₀) 2 lam ζ ε (y + d * etaP α) =
      calT α x₀ (wN α x₀) (d+2) lam ζ ε y + mulR (x₀ + π * Complex.I - y - d * etaP α) ε *
        calT α x₀ (wN α x₀) d lam ζ ε (y - 2 * etaP α) := by
  have m1 : offW α x₀ (y - etaP α) := by
    have := hy.shift (-1); push_cast at this; rwa [neg_one_mul, ← sub_eq_add_neg] at this
  have m2 : offW α x₀ (y + d * etaP α) := by exact_mod_cast hy.shift d
  have m4 : offW α x₀ (y - 2 * etaP α) := by
    have := hy.shift (-2); push_cast at this; rwa [neg_mul, ← sub_eq_add_neg] at this
  rw [calT_wN m1 (by omega), calT_wN m2 (by omega), calT_wN hy (by omega), calT_wN m4 hd]
  have h1 := tw_three (etaP α) (fun r => mulR r ε) ζ (x₀ + π * Complex.I - y) d
  rw [show x₀ + π * Complex.I - (y - etaP α) = x₀ + π * Complex.I - y + etaP α by ring,
    show x₀ + π * Complex.I - (y + d * etaP α) = x₀ + π * Complex.I - y - d * etaP α by ring,
    show x₀ + π * Complex.I - (y - 2 * etaP α) = x₀ + π * Complex.I - y + 2 * etaP α by ring]
  exact h1

theorem alone_first (ζ : ℝ) (y : ℂ) (lam : Fin 0 → ℂ) (ε : ℂ) : wN α x₀ 1 lam ε ζ y = 1 := by simp [wN]

theorem alone_one (ζ : ℝ) (y : ℂ) (lam : Fin 0 → ℂ) (ε : ℂ) : calT α x₀ (wN α x₀) 1 lam ζ ε y = 1 := by
  unfold calT
  rw [exD_one, div_one, alone_first]

theorem alone_last (ζ : ℝ) (d : ℕ) {y : ℂ} (hy : offW α x₀ y) (lam : Fin 0 → ℂ) (ε : ℂ) :
    calT α x₀ (wN α x₀) (d+3) lam ζ ε y = mulR (x₀ + π * Complex.I - y + ((d:ℂ) + 1) * etaP α) ε *
      calT α x₀ (wN α x₀) (d+1) lam ζ ε y +
        endW (d+2) (etaP α) (ζ * (((d:ℂ) + 2) / 2)) (x₀ + π * Complex.I - y) ε := by
  rw [calT_wN hy (by omega), calT_wN hy (by omega)]
  have h1 := tw_last (etaP α) (fun r => mulR r ε) ζ (x₀ + π * Complex.I - y) d
  have h3 := prod_mulR (etaP α) (x₀ + π * Complex.I - y) (d+2) ε
  have h4 : ∏ k ∈ Finset.range (d+2), mulR (x₀ + π * Complex.I - y + (((d+2:ℕ):ℂ) - 1 - 2 * (k:ℂ)) * etaP α) ε =
      ∏ k ∈ Finset.range (d+2), mulR (x₀ + π * Complex.I - y + ((d:ℂ) + 1 - 2 * (k:ℂ)) * etaP α) ε :=
    Finset.prod_congr rfl fun k _ => by congr 1; push_cast; ring
  rw [h1, ← h4, h3]
  rfl

theorem alone_period (ζ : ℝ) {y : ℂ} (hy : offW α x₀ y) (lam : Fin 0 → ℂ) (ε : ℂ) :
    calT α x₀ (wN α x₀) 2 lam ζ ε (y + 2 * π * Complex.I) = calT α x₀ (wN α x₀) 2 lam ζ ε y := by
  rw [calT_wN hy.period (by omega), calT_wN hy (by omega), tw_two, tw_two]
  have h1 : ∀ r : ℂ, Raw.phiH (r - 2 * π * Complex.I) = -Raw.phiH r := fun r => by
    have := phiH_per (r - 2 * π * Complex.I)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  have h2 : mulR (x₀ + π * Complex.I - (y + 2 * π * Complex.I)) ε = mulR (x₀ + π * Complex.I - y) ε := by
    unfold mulR
    rw [show x₀ + π * Complex.I - (y + 2 * π * Complex.I) - ε = x₀ + π * Complex.I - y - ε - 2 * π * Complex.I by ring,
      show x₀ + π * Complex.I - (y + 2 * π * Complex.I) = x₀ + π * Complex.I - y - 2 * π * Complex.I by ring, h1, h1,
      neg_div_neg_eq]
  rw [h2]

/-- **The scalar identities hold for the extra site alone**, for each α, each real field z and each x₀ (12_endpoints.tex:145-196
with k = 0): the conditions in `TermData` are consistent. -/
theorem alone (hJ : 1 ≤ J) : TermData α J p z x₀ 0 univ (fun D _ _ => ((chi z D : ℝ) : ℂ)) (fun D _ _ => ((chi z D : ℝ) : ℂ))
    (wN α x₀) where
  base := alone_base hJ
  first lam _ ε ζ y := by
    change wN α x₀ 1 lam ε ζ y = ((chi z 1 : ℝ) : ℂ)
    rw [chi_one, Complex.ofReal_one, alone_first]
  even lam _ ζ hζ D hD y hy := alone_even hζ (by omega) hy lam
  three lam _ ζ _ D hD y hy := Eventually.of_forall fun ε => by
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have h1 := alone_three ζ (show 1 ≤ d by omega) hy lam ε
    have h2 : (((d+1:ℕ):ℂ) - 1) = d := by push_cast; ring
    rw [alone_one, alone_one, mul_one, mul_one, h2, Nat.add_sub_cancel]
    exact h1
  last lam _ ζ _ y hy := Eventually.of_forall fun ε => by
    have h2 := dimD_two (α := α) hJ
    obtain ⟨d, hd⟩ : ∃ d, dimD α J = d + 2 := ⟨dimD α J - 2, by omega⟩
    have e1 : epsS α p (fun _ : Fin 0 => 1) = 1 := by simp [epsS, downS]
    have h1 := alone_last ζ d hy lam ε
    have h5 : ((((d+2:ℕ):ℝ) * ζ / 2 : ℝ) : ℂ) = (ζ:ℂ) * (((d:ℂ) + 2) / 2) := by push_cast; ring
    have h6 : (((d+2:ℕ):ℂ) - 1) = (d:ℂ) + 1 := by push_cast; ring
    rw [e1, chi_one, Complex.ofReal_one, mul_one, one_mul, hd, h5, h6]
    exact h1
  period lam _ ζ _ y hy := Eventually.of_forall fun ε => alone_period ζ hy lam ε
  degree lam _ ζ _ D _ := by
    obtain ⟨C, h1, h2⟩ := wN_degree α x₀ ζ D
    refine ⟨C, h1, Eventually.of_forall fun ε y => ?_⟩
    rw [h2 lam ε y]
    simp

/-! ### The value at b = 0 -/

theorem FF_single (r : ℂ) : FF 1 0 r = Raw.phiH r := by unfold FF; simp

/-- coth((X + iπ)/2) = tanh(X/2). -/
theorem coth_half (X : ℝ) : Complex.cosh ((X + π * Complex.I) / 2) / Complex.sinh ((X + π * Complex.I) / 2) =
    ((Real.tanh (X/2) : ℝ) : ℂ) := by
  have e : ((X:ℂ) + π * Complex.I) / 2 = (X/2 : ℝ) + ((π:ℂ)/2) * Complex.I := by push_cast; ring
  rw [e, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two, mul_zero, zero_add, mul_zero, zero_add, one_mul, mul_div_mul_right _ _ Complex.I_ne_zero,
    Complex.ofReal_tanh, Complex.tanh_eq_sinh_div_cosh]

/-- **The left side of (5.25) for k = 0**: for the extra site alone δ_* log 𝒯_2(0) = -½ tanh(z/2) tanh(x₀/2), the value found
from the one-site return in 12_endpoints.tex:250-255. -/
theorem dlogT_alone (hx₀ : x₀ ≠ 0) (lam : Fin 0 → ℂ) :
    dlogT α x₀ z (wN α x₀) lam = ((-(1/2) * Real.tanh (z/2) * Real.tanh (x₀/2) : ℝ) : ℂ) := by
  have hy : offW α x₀ 0 := offW.of_re (by rw [Complex.zero_re]; exact hx₀.symm)
  have hw : FF 1 0 (x₀ + π * Complex.I) ≠ 0 := by
    have := hy 0
    rw [Int.cast_zero, zero_mul, sub_zero, sub_zero] at this
    rwa [FF_single]
  have h1 : ∀ ζ : ℝ, (fun ε => calT α x₀ (wN α x₀) 2 lam ζ ε 0) = endW 1 0 ((ζ/2 : ℝ) : ℂ) (x₀ + π * Complex.I) := fun ζ => by
    funext ε
    rw [calT_wN hy (by omega), tw_two, sub_zero]
    unfold endW mulR
    rw [FF_single, FF_single]
    push_cast; rfl
  have hr : IsPrimitiveRoot (Complex.exp (2 * (0:ℂ))) 1 := by rw [mul_zero, Complex.exp_zero]; exact IsPrimitiveRoot.one
  have h2 := endW_odd one_pos hr hw ((z/2 : ℝ) : ℂ)
  have e1 : ((-z/2 : ℝ) : ℂ) = -((z/2 : ℝ) : ℂ) := by push_cast; ring
  unfold dlogT
  rw [h1, h1, logDeriv_apply, logDeriv_apply, e1, endW_zero hw, endW_zero hw, Complex.cosh_neg, ← sub_div, h2]
  unfold JJ
  rw [show ((1:ℕ):ℂ) * (x₀ + π * Complex.I + (((1:ℕ):ℂ) - 1) * 0) / 2 = (x₀ + π * Complex.I) / 2 by push_cast; ring, coth_half]
  have h3 : Complex.cosh ((z/2 : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh (z/2)]
  push_cast at h3 ⊢
  field_simp

/-- **(5.24) at b = 0** (12_endpoints.tex:250-255): the right side of (5.24) is -½ tanh(z/2) tanh(X/2) for every real X.  The
proof compares the extra site alone with the integral equations. -/
theorem oddP_at_zero (hC : Complete α J) (z X : ℝ) :
    oddP α J 0 z X = ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) := by
  have hs := per_pos α J
  have hcont : Continuous fun X : ℝ => oddP α J 0 z X := by
    refine (oddP_holo hC.isLen 0 z).continuousOn.comp_continuous Complex.continuous_ofReal fun x => ?_
    change |(x:ℂ).im| < _
    rw [Complex.ofReal_im, abs_zero]
    exact div_pos Real.pi_pos hs
  have hcont' : Continuous fun X : ℝ => ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (tanh_cont.comp (continuous_id.div_const 2)))
  have hd : Dense {x : ℝ | x ≠ 0} := dense_compl_singleton 0
  refine congrFun (hcont.ext_on hd hcont' fun x₀ hx₀ => ?_) X
  obtain ⟨-, p, h1, -, -⟩ := hC.rational
  have hD : (0:ℝ) < dimD α J := by have := v_pos α J; exact_mod_cast (show 0 < dimD α J by unfold dimD; omega)
  have h2 : (dimD α J : ℝ) * α = p := by
    have h3 : α * dimD α J = p := (eq_div_iff hD.ne').1 h1
    rw [mul_comm]; exact h3
  have h4 : (0:ℝ) < p := by rw [← h2]; exact mul_pos hD hC.pos
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, (Int.toNat_of_nonneg (by exact_mod_cast h4.le)).symm⟩
  have hp : (dimD α J : ℝ) * α = q := by rw [h2, hq]; rfl
  choose dl dh hsys _ _ using fun b => terminal_response hC b z x₀
  have h5 := (alone (α := α) (p := q) (z := z) (x₀ := x₀) hC.one_le).taylor hC hp hx₀ (dl := dl) (dh := dh)
    (Eventually.of_forall hsys)
  rw [iteratedDeriv_zero, ← oddP_response hC 0 z x₀ (hsys 0)] at h5
  exact h5.symm.trans (dlogT_alone hx₀ _)

end Alone

#print axioms alone
#print axioms dlogT_alone
#print axioms oddP_at_zero
end Term
end XXZ.AnnalsGibbs.TBA.Plane
end
