import AnnalsGibbs.ClaudeTBATermE3
import AnnalsGibbs.ClaudeTBAGapC10

/-!
The column of the extra site without temperature pairs (12_endpoints.tex:38-65, 146-171, 183-196).

At b = 0 the column consists of the extra site alone.  With r = w - y and M(r) = φ(r-ε)/φ(r) put
  𝒯_D = Σ_{k<D} e^{-(D-1-2k)ζ/2} ∏_{i<k} M(r + (D-2-2i)η),   𝒯_2 = e^{-ζ/2} + e^{ζ/2} M(r).
These sums are the eigenvalues of l. 55-63 on the highest weight vector; this identification with the matrices is not proved here.
These functions satisfy the identities `Term.TermData` for n = 0 (`Term.noPairs`): (3.24) with the multiplier M, the relation for
𝒯_{s+1} with the end weights e^{-γ} and e^{γ} F(r-ε)/F(r), the period 2πi and the degrees.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus
open Raw (phiH)

namespace Term

/-! ### The fused sums of one site -/

section Sum
variable {q q' : ℂ}

/-- Σ_{k<n} q^{n-1-k} q'^k m_0 ⋯ m_{k-1}. -/
def Sq (q q' : ℂ) (m : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, q ^ (n-1-k) * q' ^ k * ∏ i ∈ Finset.range k, m i

theorem Sq_zero (m : ℕ → ℂ) : Sq q q' m 0 = 0 := rfl

theorem Sq_succ (m : ℕ → ℂ) (n : ℕ) : Sq q q' m (n+1) = q * Sq q q' m n + q' ^ n * ∏ i ∈ Finset.range n, m i := by
  unfold Sq
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ]; ring
  · rw [show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul]

theorem Sq_one (m : ℕ → ℂ) : Sq q q' m 1 = 1 := by rw [Sq_succ, Sq_zero]; simp

theorem Sq_two (m : ℕ → ℂ) : Sq q q' m 2 = q + q' * m 0 := by rw [Sq_succ, Sq_one]; simp

/-- The three-term relation S_D (q + q' m_{D-1}) = S_{D+1} + m_{D-1} S_{D-1}. -/
theorem Sq_three (hq : q * q' = 1) (m : ℕ → ℂ) {D : ℕ} (hD : 1 ≤ D) :
    Sq q q' m D * (q + q' * m (D-1)) = Sq q q' m (D+1) + m (D-1) * Sq q q' m (D-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel, Sq_succ m (n+1), Finset.prod_range_succ, Sq_succ m n, pow_succ]
  linear_combination m n * Sq q q' m n * hq

/-- The first and the last term separated: S_{n+2}(m) = q^{n+1} + m_0 S_n(m_{·+1}) + q'^{n+1} m_0 ⋯ m_n. -/
theorem Sq_last (hq : q * q' = 1) (m : ℕ → ℂ) (n : ℕ) : Sq q q' m (n+2) =
    m 0 * Sq q q' (fun i => m (i+1)) n + (q ^ (n+1) + q' ^ (n+1) * ∏ i ∈ Finset.range (n+1), m i) := by
  unfold Sq
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
  have e : ∀ k ∈ Finset.range n, q ^ (n + 2 - 1 - (k+1)) * q' ^ (k+1) * ∏ i ∈ Finset.range (k+1), m i =
      m 0 * (q ^ (n - 1 - k) * q' ^ k * ∏ i ∈ Finset.range k, m (i+1)) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    rw [Finset.prod_range_succ', show n + 2 - 1 - (k+1) = (n - 1 - k) + 1 by omega, pow_succ, pow_succ]
    linear_combination (q ^ (n-1-k) * q' ^ k * (∏ i ∈ Finset.range k, m (i+1)) * m 0) * hq
  rw [Finset.sum_congr rfl e, show n + 2 - 1 - (n+1) = 0 by omega, show n + 2 - 1 - 0 = n + 1 by omega]
  simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul]
  ring

/-- For m = 1 the sum is the character χ_n(z), with q + q' = 2 cosh(z/2). -/
theorem Sq_chi (hq : q * q' = 1) {z : ℝ} (hs : q + q' = (2 * Real.cosh (z/2) : ℝ)) :
    ∀ n, Sq q q' (fun _ => 1) n = chi z n := by
  have h : ∀ n, Sq q q' (fun _ => 1) n = chi z n ∧ Sq q q' (fun _ => 1) (n+1) = chi z (n+1) := fun n => by
    induction n with
    | zero => rw [Sq_zero, Sq_one, chi_zero, chi_one]; exact ⟨Complex.ofReal_zero.symm, Complex.ofReal_one.symm⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := Sq_three hq (fun _ => (1:ℂ)) (D := n+1) (by omega)
      rw [Nat.add_sub_cancel, ih.1, ih.2, mul_one, hs, one_mul] at h1
      have h2 := congrArg (fun t : ℝ => (t:ℂ)) (chi_rec z n)
      push_cast at h1 h2 ⊢
      rw [show n + 1 + 1 = n + 2 by omega] at h1 ⊢
      rw [h2]
      linear_combination -h1
  exact fun n => (h n).1

end Sum

/-! ### The numerators -/

/-- e^{-ζ/2} and e^{ζ/2}. -/
def qm (ζ : ℝ) : ℂ := Complex.exp (-((ζ:ℂ)/2))
def qp (ζ : ℝ) : ℂ := Complex.exp ((ζ:ℂ)/2)

theorem qm_mul (ζ : ℝ) : qm ζ * qp ζ = 1 := by unfold qm qp; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem qm_add (ζ : ℝ) : qm ζ + qp ζ = (2 * Real.cosh (ζ/2) : ℝ) := by
  unfold qm qp
  push_cast
  rw [Complex.cosh]; ring

/-- The argument r + (D-2-2i)η, r = w - y, w = x₀ + iπ. -/
def ag (α x₀ : ℝ) (D i : ℕ) (y : ℂ) : ℂ := x₀ + π * Complex.I - y + ((D:ℂ) - 2 - 2 * i) * etaP α

/-- The numerator Σ_{k<D} e^{-(D-1-2k)ζ/2} ∏_{i<k} φ(r+(D-2-2i)η-ε) ∏_{k≤i<D-1} φ(r+(D-2-2i)η). -/
def numN (α x₀ : ℝ) (D : ℕ) (_ : Fin 0 → ℂ) (ε : ℂ) (ζ : ℝ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range D, qm ζ ^ (D-1-k) * qp ζ ^ k *
    ∏ i ∈ Finset.range (D-1), phiH (ag α x₀ D i y - (if i < k then 1 else 0) * ε)

theorem exD_ag (α x₀ : ℝ) (D : ℕ) (y : ℂ) : exD α x₀ D y = ∏ i ∈ Finset.range (D-1), phiH (ag α x₀ D i y) := by
  unfold exD
  rw [← Finset.prod_range_reflect (fun i => phiH (ag α x₀ D i y)) (D-1), Finset.range_eq_Ico,
    Finset.prod_Ico_eq_prod_range, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by congr 1) fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  unfold ag
  congr 1
  have e : ((D - 1 - 1 - (0 + j) : ℕ) : ℂ) = (D:ℂ) - 2 - j := by
    rw [show D - 1 - 1 - (0 + j) = D - (2 + j) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  push_cast
  ring

theorem ag_ne {α x₀ : ℝ} {y : ℂ} (h : offW α x₀ y) (D i : ℕ) : phiH (ag α x₀ D i y) ≠ 0 := by
  have h1 := h (-((D:ℤ) - 2 - 2 * i))
  unfold ag
  rwa [show (x₀:ℂ) + π * Complex.I - y - ((-((D:ℤ) - 2 - 2 * i) : ℤ) : ℂ) * etaP α =
    x₀ + π * Complex.I - y + ((D:ℂ) - 2 - 2 * i) * etaP α by push_cast; ring] at h1

theorem prod_shift {a : ℕ → ℂ} (ha : ∀ i, phiH (a i) ≠ 0) (ε : ℂ) {k n : ℕ} (hk : k ≤ n) :
    (∏ i ∈ Finset.range n, phiH (a i - (if i < k then 1 else 0) * ε)) / ∏ i ∈ Finset.range n, phiH (a i) =
      ∏ i ∈ Finset.range k, mulR (a i) ε := by
  have h1 : ∀ i ∈ Finset.range n, phiH (a i - (if i < k then 1 else 0) * ε) / phiH (a i) =
      if i ∈ Finset.range k then mulR (a i) ε else 1 := fun i _ => by
    by_cases h : i < k
    · rw [ite_eq_left h, ite_eq_left (Finset.mem_range.2 h), one_mul, mulR]
    · rw [ite_eq_right h, ite_eq_right (fun h2 => h (Finset.mem_range.1 h2)), zero_mul, sub_zero, div_self (ha i)]
  rw [← Finset.prod_div_distrib, Finset.prod_congr rfl h1, Finset.prod_ite_mem,
    Finset.inter_eq_right.2 (Finset.range_mono hk)]

/-- 𝒯_D = Σ_{k<D} e^{-(D-1-2k)ζ/2} ∏_{i<k} M(r+(D-2-2i)η). -/
theorem calT_num {α x₀ : ℝ} {y : ℂ} (h : offW α x₀ y) (D : ℕ) (lam : Fin 0 → ℂ) (ζ : ℝ) (ε : ℂ) :
    calT α x₀ (numN α x₀) D lam ζ ε y = Sq (qm ζ) (qp ζ) (fun i => mulR (ag α x₀ D i y) ε) D := by
  unfold calT numN Sq
  rw [exD_ag, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [mul_div_assoc, prod_shift (ag_ne h D) ε (show k ≤ D - 1 by omega)]

/-! ### The degrees -/

/-- A sum of e^{my/2}, |m| ≤ n, with coefficients that are differentiable at ε = 0. -/
def Dg (n : ℕ) (f : ℂ → ℂ → ℂ) : Prop := ∃ C : ℤ → ℂ → ℂ, (∀ m, DifferentiableAt ℂ (C m) 0) ∧
  ∀ ε y, f ε y = ∑ m ∈ Finset.Icc (-(n:ℤ)) n, C m ε * Complex.exp (m * y / 2)

theorem Dg.one : Dg 0 fun _ _ => 1 :=
  ⟨fun _ _ => 1, fun _ => differentiableAt_const _, fun ε y => by simp⟩

theorem Dg.sum {ι : Type*} (S : Finset ι) {n : ℕ} {f : ι → ℂ → ℂ → ℂ} (c : ι → ℂ) (h : ∀ k ∈ S, Dg n (f k)) :
    Dg n fun ε y => ∑ k ∈ S, c k * f k ε y := by
  choose! C h1 h2 using h
  refine ⟨fun m ε => ∑ k ∈ S, c k * C k m ε, fun m => ?_, fun ε y => ?_⟩
  · exact DifferentiableAt.fun_sum fun k hk => (h1 k hk m).const_mul _
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h2 k hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

/-- The shift of the exponent by e. -/
theorem shift_sum {n : ℕ} (e : ℤ) (he : |e| ≤ 1) (g : ℤ → ℂ) (y : ℂ) :
    ∑ m ∈ Finset.Icc (-((n+1 : ℕ) : ℤ)) (n+1 : ℕ),
      (if m - e ∈ Finset.Icc (-(n:ℤ)) n then g (m-e) else 0) * Complex.exp (m * y / 2) =
      (∑ m ∈ Finset.Icc (-(n:ℤ)) n, g m * Complex.exp (m * y / 2)) * Complex.exp (e * y / 2) := by
  have he' := abs_le.1 he
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_nbij' (fun m => m - e) (fun m => m + e) (fun m hm => (Finset.mem_filter.1 hm).2) (fun m hm => ?_)
    (fun m _ => sub_add_cancel _ _) (fun m _ => add_sub_cancel_right _ _) fun m _ => ?_
  · have h := Finset.mem_Icc.1 hm
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩, ?_⟩
    rwa [add_sub_cancel_right]
  · rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring

theorem Dg.mul_phi {n : ℕ} {f : ℂ → ℂ → ℂ} (h : Dg n f) (a c : ℂ) : Dg (n+1) fun ε y => f ε y * phiH (a - y - c * ε) := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨fun m ε => (if m - (-1) ∈ Finset.Icc (-(n:ℤ)) n then C (m - (-1)) ε * (Complex.exp ((a - c * ε)/2) / 2) else 0) +
    (if m - 1 ∈ Finset.Icc (-(n:ℤ)) n then C (m - 1) ε * (-Complex.exp (-((a - c * ε)/2)) / 2) else 0),
    fun m => ?_, fun ε y => ?_⟩
  · have d1 : DifferentiableAt ℂ (fun ε : ℂ => Complex.exp ((a - c * ε)/2) / 2) 0 := by fun_prop
    have d2 : DifferentiableAt ℂ (fun ε : ℂ => -Complex.exp (-((a - c * ε)/2)) / 2) 0 := by fun_prop
    refine DifferentiableAt.fun_add ?_ ?_
    · split_ifs
      · exact (h1 _).mul d1
      · exact differentiableAt_const _
    · split_ifs
      · exact (h1 _).mul d2
      · exact differentiableAt_const _
  · simp only [add_mul]
    rw [Finset.sum_add_distrib, shift_sum (n := n) (-1) (by norm_num) (fun m => C m ε * (Complex.exp ((a - c * ε)/2) / 2)) y,
      shift_sum (n := n) 1 (by norm_num) (fun m => C m ε * (-Complex.exp (-((a - c * ε)/2)) / 2)) y, h2]
    have e1 : phiH (a - y - c * ε) = Complex.exp ((a - c * ε)/2) / 2 * Complex.exp (((-1 : ℤ) : ℂ) * y / 2) +
        -Complex.exp (-((a - c * ε)/2)) / 2 * Complex.exp (((1 : ℤ) : ℂ) * y / 2) := by
      unfold Raw.phiH
      rw [Complex.sinh, show Complex.exp ((a - c * ε)/2) / 2 * Complex.exp (((-1 : ℤ) : ℂ) * y / 2) =
          Complex.exp ((a - c * ε)/2) * Complex.exp (((-1 : ℤ) : ℂ) * y / 2) / 2 by ring,
        show -Complex.exp (-((a - c * ε)/2)) / 2 * Complex.exp (((1 : ℤ) : ℂ) * y / 2) =
          -(Complex.exp (-((a - c * ε)/2)) * Complex.exp (((1 : ℤ) : ℂ) * y / 2)) / 2 by ring, ← Complex.exp_add,
        ← Complex.exp_add]
      rw [show (a - c * ε)/2 + ((-1 : ℤ) : ℂ) * y / 2 = (a - y - c * ε)/2 by push_cast; ring,
        show -((a - c * ε)/2) + ((1 : ℤ) : ℂ) * y / 2 = -((a - y - c * ε)/2) by push_cast; ring]
      ring
    rw [e1, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by ring
    · exact Finset.sum_congr rfl fun m _ => by ring

theorem Dg.prod (a c : ℕ → ℂ) : ∀ n : ℕ, Dg n fun ε y => ∏ i ∈ Finset.range n, phiH (a i - y - c i * ε)
  | 0 => by simpa using Dg.one
  | n+1 => by
    simp only [Finset.prod_range_succ]
    exact (Dg.prod a c n).mul_phi (a n) (c n)

theorem numN_dg (α x₀ : ℝ) (D : ℕ) (lam : Fin 0 → ℂ) (ζ : ℝ) : Dg (D-1) fun ε y => numN α x₀ D lam ε ζ y := by
  unfold numN
  refine Dg.sum (Finset.range D) (fun k => qm ζ ^ (D-1-k) * qp ζ ^ k) fun k _ => ?_
  have h := Dg.prod (fun i => x₀ + π * Complex.I + ((D:ℂ) - 2 - 2 * i) * etaP α) (fun i => if i < k then 1 else 0) (D-1)
  refine (iff_of_eq (congrArg (Dg (D-1)) ?_)).1 h
  funext ε y
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold ag
  congr 1; ring

/-! ### The identities of the chain without temperature pairs -/

section Data
variable {α : ℝ} {J : ℕ}

/-- Without pairs the eigenvalues of the column are the characters χ_D(z), and (3.20)-(3.23) and (4.29) hold. -/
theorem base_zero (α : ℝ) (J p : ℕ) (z : ℝ) : FusionP α J p z (fun _ : Fin 0 => 1) (fun _ => 0) univ
    (fun D _ _ => (chi z D : ℂ)) (fun D _ _ => (chi z D : ℂ)) where
  nhds := univ_mem
  first lam _ y := by simp [remS, chi_one]
  fusion lam _ D hD y := by
    obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
    have h := congrArg (fun t : ℝ => (t:ℂ)) (chi_sq_sub z n 1)
    rw [chi_one, show n + 2 * 1 = n + 1 + 1 by ring] at h
    push_cast at h
    rw [Nat.add_sub_cancel, chi_one, Complex.ofReal_one]
    linear_combination h
  closing lam _ y := by
    have hs : 1 ≤ dimD α J := by have := v_pos α J; unfold dimD; omega
    have h := congrArg (fun t : ℝ => (t:ℂ)) (Imp.chi_diff z hs)
    push_cast at h ⊢
    simp only [epsS, downS, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, chi_one, Complex.ofReal_one, mul_one]
    linear_combination h
  period _ _ _ := rfl
  reduced lam _ D _ y := by simp [remS]
  entire _ _ _ _ := differentiable_const _
  vacuum D _ y := by simp
  degree D _ := by
    refine ⟨fun m _ => if m = 0 then (chi z D : ℂ) else 0, fun m => continuousAt_const, fun lam _ => ⟨rfl, rfl, fun y => ?_⟩⟩
    simp [downS]

theorem calT_one {α x₀ : ℝ} (lam : Fin 0 → ℂ) (ζ : ℝ) (ε y : ℂ) : calT α x₀ (numN α x₀) 1 lam ζ ε y = 1 := by
  unfold calT
  rw [exD_one, div_one]
  simp [numN]

theorem ag_succ (α x₀ : ℝ) (D i : ℕ) (y : ℂ) : ag α x₀ (D+2) (i+1) y = ag α x₀ D i y := by
  unfold ag; push_cast; ring

theorem cosh_sgn {ζ z : ℝ} (h : ζ = z ∨ ζ = -z) : Real.cosh (ζ/2) = Real.cosh (z/2) := by
  rcases h with rfl | rfl
  · rfl
  · rw [neg_div, Real.cosh_neg]

/-- (3.24) with the multiplier M(r-(D-1)η) for the explicit sums. -/
theorem np_three {x₀ : ℝ} (ζ : ℝ) (lam : Fin 0 → ℂ) {n : ℕ} {y : ℂ} (hy : offW α x₀ y) (ε : ℂ) :
    calT α x₀ (numN α x₀) (n+1) lam ζ ε (y - etaP α) * calT α x₀ (numN α x₀) 2 lam ζ ε (y + (((n+1 : ℕ) : ℂ) - 1) * etaP α) =
      calT α x₀ (numN α x₀) (n+2) lam ζ ε y +
        mulR (x₀ + π * Complex.I - y - (((n+1 : ℕ) : ℂ) - 1) * etaP α) ε * calT α x₀ (numN α x₀) n lam ζ ε (y - 2 * etaP α) := by
  have h1 := hy.shift (-1)
  have h2 := hy.shift n
  have h3 := hy.shift (-2)
  push_cast at h1 h2 h3
  rw [show y + -1 * etaP α = y - etaP α by ring] at h1
  rw [show y + -2 * etaP α = y - 2 * etaP α by ring] at h3
  rw [show (((n+1 : ℕ) : ℂ) - 1) = n by push_cast; ring]
  have e1 : ∀ i, ag α x₀ (n+1) i (y - etaP α) = ag α x₀ (n+2) i y := fun i => by unfold ag; push_cast; ring
  have e2 : ag α x₀ 2 0 (y + n * etaP α) = ag α x₀ (n+2) n y := by unfold ag; push_cast; ring
  have e3 : ∀ i, ag α x₀ n i (y - 2 * etaP α) = ag α x₀ (n+2) i y := fun i => by unfold ag; push_cast; ring
  have e4 : (x₀:ℂ) + π * Complex.I - y - n * etaP α = ag α x₀ (n+2) n y := by unfold ag; push_cast; ring
  have g1 : (fun i => mulR (ag α x₀ (n+1) i (y - etaP α)) ε) = fun i => mulR (ag α x₀ (n+2) i y) ε := funext fun i => by rw [e1]
  have g3 : (fun i => mulR (ag α x₀ n i (y - 2 * etaP α)) ε) = fun i => mulR (ag α x₀ (n+2) i y) ε := funext fun i => by rw [e3]
  rw [calT_num h1, calT_num h2, calT_num hy, calT_num h3, Sq_two, e4, e2, g1, g3]
  exact Sq_three (qm_mul ζ) (fun i => mulR (ag α x₀ (n+2) i y) ε) (D := n+1) (by omega)

/-- The end weights e^{-γ} + e^{γ} F(r-ε)/F(r) as a product. -/
theorem np_end {x₀ : ℝ} (ζ : ℝ) (n : ℕ) (y ε : ℂ) :
    endW (n+1) (etaP α) ((((n+1 : ℕ) : ℝ) * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I - y) ε =
      qm ζ ^ (n+1) + qp ζ ^ (n+1) * ∏ i ∈ Finset.range (n+1), mulR (ag α x₀ (n+2) i y) ε := by
  have a1 : Complex.exp (-((((n+1 : ℕ) : ℝ) * ζ / 2 : ℝ) : ℂ)) = qm ζ ^ (n+1) := by
    unfold qm
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have a2 : Complex.exp ((((n+1 : ℕ) : ℝ) * ζ / 2 : ℝ) : ℂ) = qp ζ ^ (n+1) := by
    unfold qp
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have a3 : FF (n+1) (etaP α) (x₀ + π * Complex.I - y - ε) / FF (n+1) (etaP α) (x₀ + π * Complex.I - y) =
      ∏ i ∈ Finset.range (n+1), mulR (ag α x₀ (n+2) i y) ε := by
    unfold FF
    rw [← Finset.prod_div_distrib, ← Finset.prod_range_reflect _ (n+1)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e3 : ((n + 1 - 1 - i : ℕ) : ℂ) = n - i := by rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
    have e4 : (x₀:ℂ) + π * Complex.I - y + (2 * ((n:ℂ) - i) + 1 - ((n+1 : ℕ) : ℂ)) * etaP α = ag α x₀ (n+2) i y := by
      unfold ag; push_cast; ring
    have e5 : (x₀:ℂ) + π * Complex.I - y - ε + (2 * ((n:ℂ) - i) + 1 - ((n+1 : ℕ) : ℂ)) * etaP α = ag α x₀ (n+2) i y - ε := by
      rw [← e4]; ring
    rw [e3, e4, e5]
    rfl
  unfold endW
  rw [a1, a2, a3]

/-- The relation for 𝒯_{s+1}. -/
theorem np_last {x₀ : ℝ} (ζ : ℝ) (lam : Fin 0 → ℂ) (n : ℕ) {y : ℂ} (hy : offW α x₀ y) (ε : ℂ) :
    calT α x₀ (numN α x₀) (n+2) lam ζ ε y =
      mulR (x₀ + π * Complex.I - y + (((n+1 : ℕ) : ℂ) - 1) * etaP α) ε * calT α x₀ (numN α x₀) n lam ζ ε y +
        endW (n+1) (etaP α) ((((n+1 : ℕ) : ℝ) * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I - y) ε := by
  have e1 : (x₀:ℂ) + π * Complex.I - y + (((n+1 : ℕ) : ℂ) - 1) * etaP α = ag α x₀ (n+2) 0 y := by
    unfold ag; push_cast; ring
  have g : (fun i => mulR (ag α x₀ (n+2) (i+1) y) ε) = fun i => mulR (ag α x₀ n i y) ε := funext fun i => by rw [ag_succ]
  rw [e1, np_end, calT_num hy, calT_num hy, Sq_last (qm_mul ζ), g]

/-- The period 2πi of 𝒯_2. -/
theorem np_period {x₀ : ℝ} (ζ : ℝ) (lam : Fin 0 → ℂ) {y : ℂ} (hy : offW α x₀ y) (ε : ℂ) :
    calT α x₀ (numN α x₀) 2 lam ζ ε (y + 2 * π * Complex.I) = calT α x₀ (numN α x₀) 2 lam ζ ε y := by
  have h : ∀ c : ℂ, phiH (ag α x₀ 2 0 (y + 2 * π * Complex.I) - c) = -phiH (ag α x₀ 2 0 y - c) := fun c => by
    have h1 := phiH_per (ag α x₀ 2 0 (y + 2 * π * Complex.I) - c)
    rw [show ag α x₀ 2 0 (y + 2 * π * Complex.I) - c + 2 * π * Complex.I = ag α x₀ 2 0 y - c by unfold ag; ring] at h1
    rw [h1, neg_neg]
  have h0 := h 0
  rw [sub_zero, sub_zero] at h0
  have h2 : mulR (ag α x₀ 2 0 (y + 2 * π * Complex.I)) ε = mulR (ag α x₀ 2 0 y) ε := by
    unfold mulR
    rw [h, h0, neg_div_neg_eq]
  rw [calT_num hy.period, calT_num hy, Sq_two, Sq_two, h2]

theorem epsS_none (p : ℕ) : epsS α p (fun _ : Fin 0 => 1) = 1 := by simp [epsS, downS]

/-- **The column of the extra site alone** (12_endpoints.tex:55-65, 146-171, 183-196, 213-215, without temperature pairs): the
characters χ_D(z) and the explicit numerators `numN` satisfy all the identities `TermData` with n = 0, for every table and
every x₀. -/
theorem noPairs (α : ℝ) (J p : ℕ) (z x₀ : ℝ) : TermData α J p z x₀ 0 univ (fun D _ _ => (chi z D : ℂ))
    (fun D _ _ => (chi z D : ℂ)) (numN α x₀) where
  base := base_zero α J p z
  first lam _ ε ζ y := by simp [numN, chi_one]
  even lam _ ζ hζ D _ y hy := by
    rw [calT_num hy, funext fun i => mulR_zero (ag_ne hy D i)]
    exact Sq_chi (qm_mul ζ) (by rw [qm_add, cosh_sgn hζ]) D
  three lam _ ζ _ D hD y hy := Eventually.of_forall fun ε => by
    obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
    rw [calT_one, calT_one, mul_one, mul_one, Nat.add_sub_cancel]
    exact np_three ζ lam hy ε
  last lam _ ζ _ y hy := Eventually.of_forall fun ε => by
    have hs : 1 ≤ dimD α J := by have := v_pos α J; unfold dimD; omega
    obtain ⟨n, hn⟩ : ∃ n, dimD α J = n + 1 := ⟨dimD α J - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, epsS_none, one_mul, chi_one, Complex.ofReal_one, mul_one]
    exact np_last ζ lam n hy ε
  period lam _ ζ _ y hy := Eventually.of_forall fun ε => np_period ζ lam hy ε
  degree lam _ ζ _ D _ := by
    obtain ⟨C, h1, h2⟩ := numN_dg α x₀ D lam ζ
    refine ⟨C, h1, Eventually.of_forall fun ε y => ?_⟩
    rw [show 2 * 0 + D - 1 = D - 1 by omega]
    exact h2 ε y

end Data

#print axioms noPairs
end Term
end XXZ.AnnalsGibbs.TBA.Plane
end
