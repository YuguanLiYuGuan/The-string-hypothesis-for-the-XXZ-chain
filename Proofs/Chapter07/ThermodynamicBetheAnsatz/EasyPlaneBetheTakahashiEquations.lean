import AnnalsGibbs.ClaudeTBAMainE3
import AnnalsGibbs.ClaudeTBAThm71

/-!
Statement file for Theorem 7.1 (thermal/14o_scattering.tex, l. 10-64) at Δ = cos πα, 0 < α ≤ 1/2: the kernels (7.2)-(7.4) of the
two-body scattering phases and the equations (7.5)-(7.7) of the equilibrium densities.

The types i, j are the recorded triples of Definition 1.1, i.e. the numbers j with `Listed α j`; in the last row J of a finite
list the types + and - have the numbers J and J+1.  `entry α j` = (u_j, A_j, σ_j) and `phase α j` = φ_j of (1.5).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### The kernels -/

/-- (7.4): a(n,φ;x) = sin θ/(2π(cosh x - cos θ)) with θ = φ + nπα.  It is 0 for θ ∈ 2πℤ, also at x = 0, where the denominator
vanishes and the quotient is 0 by the convention 0/0 = 0. -/
def scatA (α : ℝ) (n : ℕ) (φ x : ℝ) : ℝ :=
  Real.sin (φ + n * (π*α)) / (2 * π * (Real.cosh x - Real.cos (φ + n * (π*α))))

/-- a_i = a(u_i, φ_i; ·) for the i-th recorded type. -/
def scatOne (α : ℝ) (i : ℕ) (x : ℝ) : ℝ := scatA α (entry α i).u (phase α i) x

/-- (7.3): B_ij = Σ_{l=0}^m w_{m,l} a(|u_i-u_j|+2l, φ_i+φ_j; ·), m = min(u_i,u_j), where w_{m,0} = w_{m,m} = 1 and w_{m,l} = 2
for 0 < l < m.  Here |u_i-u_j| = max(u_i,u_j) - min(u_i,u_j). -/
def scatTwo (α : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (min (entry α i).u (entry α j).u + 1),
    (if l = 0 ∨ l = min (entry α i).u (entry α j).u then 1 else 2) *
      scatA α (max (entry α i).u (entry α j).u - min (entry α i).u (entry α j).u + 2 * l) (phase α i + phase α j) x

/-- (B_ij * f)(x) = ∫ B_ij(x-y) f(y) dy. -/
def scatConv (α : ℝ) (i j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, scatTwo α i j (x - y) * f y

/-- ℓ_i = log((T_i - ρ_i)/ρ_i). -/
def ellP (T ρ : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := Real.log ((T i x - ρ i x) / ρ i x)

/-- R_i = log(1 + e^{-ℓ_i}). -/
def softP (T ρ : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := Real.log (1 + Real.exp (-ellP T ρ i x))

variable {α : ℝ}

/-- (7.2) and (7.4) (eq:rawak, eq:rawtheta, l. 13-16 and 33-42) for φ(w) = sinh(w/2), η = iπα and a phase φ ∈ πℤ:
a(n,φ;x) = -(1/2πi) d/dx log[φ(x+iφ+nη)/φ(x+iφ-nη)] = sin θ/(2π(cosh x - cos θ)), θ = φ + nπα. -/
theorem eq_7_2_easyPlane (α : ℝ) (n : ℕ) (m : ℤ) (x : ℝ) : (scatA α n (m * π) x : ℂ) = -(1 / (2 * π * Complex.I)) *
    logDeriv (fun w : ℂ => Complex.sinh ((w + (m * π : ℝ) * Complex.I + n * ((π * α : ℝ) * Complex.I)) / 2) /
      Complex.sinh ((w + (m * π : ℝ) * Complex.I - n * ((π * α : ℝ) * Complex.I)) / 2)) x := by
  have h1 := aLog_eq_aK α n m x
  unfold Scat.aLog aK at h1
  unfold scatA
  simp only [Int.cast_natCast] at h1
  exact h1.symm

/-- a(n,φ;·) is the kernel K_y with y = 1 - θ/π, where θ is taken in [0,2π). -/
theorem scatA_eq_K (α : ℝ) (n : ℕ) {φ θ : ℝ} (m : ℤ) (hθ : φ + n * (π*α) = θ + 2 * π * m) :
    scatA α n φ = KK₀ (1 - θ/π) := by
  funext x
  have e1 : π * (1 - θ/π) = π - θ := by field_simp
  have e2 : φ + n * (π*α) = θ + m * (2 * π) := by rw [hθ]; ring
  unfold scatA KK₀
  rw [e1, e2, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_pi_sub, Real.cos_pi_sub, ← sub_eq_add_neg]

theorem ci_scatA (α : ℝ) (n : ℕ) (φ : ℝ) : CI (scatA α n φ) := by
  have hp := Real.pi_pos
  let t := (φ + n * (π*α)) / (2 * π)
  have h1 := Int.fract_nonneg t
  have h2 := (Int.fract_lt_one t).le
  have h3 : φ + n * (π*α) = 2 * π * Int.fract t + 2 * π * (⌊t⌋ : ℤ) := by
    rw [← mul_add, Int.fract_add_floor]; change _ = 2 * π * ((φ + n * (π*α)) / (2 * π)); field_simp
  rw [scatA_eq_K α n ⌊t⌋ h3, KK₀_eq]
  have h4 : 2 * π * Int.fract t / π = 2 * Int.fract t := by field_simp
  rw [h4]
  exact ci_KK (abs_le.2 ⟨by linarith, by linarith⟩)

theorem ci_scatTwo (α : ℝ) (i j : ℕ) : CI (scatTwo α i j) :=
  CI.sum _ fun _ _ => (ci_scatA α _ _).smul _

theorem scatConv_int (α : ℝ) (i j : ℕ) {f : ℝ → ℝ} (hf : Integrable f) : Integrable (scatConv α i j f) := by
  refine (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (ci_scatTwo α i j).int).congr
    (Eventually.of_forall fun x => ?_)
  unfold scatConv convolution
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [ContinuousLinearMap.mul_apply']; ring)

theorem scatOne_int (α : ℝ) (i : ℕ) {f : ℝ → ℝ} (hf : LL f) : Integrable fun x => scatOne α i x * f x :=
  (LL.int_ci (ci_scatA α (entry α i).u (phase α i)) hf 0).congr (Eventually.of_forall fun y => by
    change scatA α (entry α i).u (phase α i) (0 - y) * f y = _
    unfold scatOne scatA; rw [zero_sub, Real.cosh_neg])

/-- The second part of (7.4): with θ ∈ [0,2π), θ = φ + nπα modulo 2π, the transform ∫e^{ikx}a(n,φ;x)dx is
sinh((1-θ/π)πk)/sinh(πk), equal to 1 - θ/π at k = 0, if θ > 0, and a(n,φ;·) = 0 if θ = 0. -/
theorem eq_7_4_easyPlane (α : ℝ) (n : ℕ) {φ θ : ℝ} (m : ℤ) (hθ : φ + n * (π*α) = θ + 2 * π * m) (h1 : 0 ≤ θ)
    (h2 : θ < 2 * π) : (0 < θ → ∀ k : ℝ, ∫ x : ℝ, Complex.exp (k*x*Complex.I) * scatA α n φ x =
      ((if k = 0 then 1 - θ/π else Real.sinh (π*(1 - θ/π)*k) / Real.sinh (π*k) : ℝ) : ℂ)) ∧
    (θ = 0 → ∀ x, scatA α n φ x = 0) := by
  have hp := Real.pi_pos
  rw [scatA_eq_K α n m hθ]
  refine ⟨fun h3 k => (kernels_4_21 k).2.1 _ (abs_lt.2 ⟨?_, ?_⟩), fun h3 x => ?_⟩
  · have : θ / π < 2 := by rwa [div_lt_iff₀ hp]
    linarith
  · have : 0 < θ / π := div_pos h3 hp
    linarith
  · unfold KK₀; rw [h3, zero_div, sub_zero, mul_one, Real.sin_pi, zero_div]

/-- The phases (1.5) of the recorded types lie in πℤ, so that (7.2) applies to a_i and B_ij. -/
theorem phase_mem {j : ℕ} (hj : Listed α j) : ∃ m : ℤ, phase α j = m * π := by
  rw [phase_eq hj]; exact (kind α j).phase_int

theorem scatOne_eq {j : ℕ} (hj : Listed α j) : scatOne α j = Species.a α (kind α j) := by
  funext x
  unfold scatOne scatA Species.a aK
  rw [(entry_eq hj).1, phase_eq hj, Int.cast_natCast]

theorem scatTwo_eq {i j : ℕ} (hi : Listed α i) (hj : Listed α j) :
    scatTwo α i j = Species.B α (kind α i) (kind α j) := by
  funext x
  unfold scatTwo Species.B bK
  rw [(entry_eq hi).1, (entry_eq hj).1, phase_eq hi, phase_eq hj]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : ((if l = 0 ∨ l = min ((kind α i).len α) ((kind α j).len α) then 1 else 2 : ℝ)) =
      (Scat.w (min ((kind α i).len α) ((kind α j).len α)) l : ℕ) := by
    unfold Scat.w; split_ifs <;> norm_num
  have e2 : (((max ((kind α i).len α) ((kind α j).len α) - min ((kind α i).len α) ((kind α j).len α) + 2 * l : ℕ) : ℤ)) =
      |(((kind α i).len α : ℕ) : ℤ) - ((kind α j).len α : ℕ)| + 2 * l := by
    rcases le_total ((kind α i).len α) ((kind α j).len α) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by omega)]; omega
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by omega)]; omega
  rw [e1]
  unfold scatA aK
  rw [← e2, Int.cast_natCast]

theorem scatConv_eq {i j : ℕ} (hi : Listed α i) (hj : Listed α j) (f : ℝ → ℝ) (x : ℝ) :
    scatConv α i j f x = Plane.conv (Species.B α (kind α i) (kind α j)) f x := by
  unfold scatConv Plane.conv; rw [scatTwo_eq hi hj]

theorem one_le_len {j : ℕ} (hj : Listed α j) : 1 ≤ (entry α j).u := by
  rw [(entry_eq hj).1]
  unfold kind
  split_ifs with hr
  · exact u_pos α j hj.1
  · exact v_pos α (j-1)

/-- (7.3) (eq:rawB, l. 17-31) for φ(w) = sinh(w/2) and η = iπα.  For recorded types with u_i ≥ u_j and x ≠ 0 the kernel B_ij is
-(1/2πi) d/dx log of the product over the members r = 1, …, u_i and k = 1, …, u_j of the two-body factors
[2r-2k-u_i+u_j+2]/[2r-2k-u_i+u_j-2], where [l] = φ(x + i(φ_i-φ_j) + lη). -/
theorem eq_7_3_easyPlane {i j : ℕ} (hi : Listed α i) (hj : Listed α j) (hij : (entry α j).u ≤ (entry α i).u) {x : ℝ}
    (hx : x ≠ 0) :
    (scatTwo α i j x : ℂ) = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun w : ℂ => ∏ r ∈ Finset.Icc 1 (entry α i).u, ∏ k ∈ Finset.Icc 1 (entry α j).u,
        (Complex.sinh ((w + (phase α i - phase α j : ℝ) * Complex.I +
            (2 * r - 2 * k - (entry α i).u + (entry α j).u + 2) * ((π * α : ℝ) * Complex.I)) / 2) /
          Complex.sinh ((w + (phase α i - phase α j : ℝ) * Complex.I +
            (2 * r - 2 * k - (entry α i).u + (entry α j).u - 2) * ((π * α : ℝ) * Complex.I)) / 2))) x := by
  have h1 := one_le_len hj
  rw [(entry_eq hj).1] at h1 hij
  rw [(entry_eq hi).1] at hij
  have h2 := Raw.rawS_plane α h1 hij hx
  rw [scatTwo_eq hi hj, ← h2, (entry_eq hi).1, (entry_eq hj).1, phase_eq hi, phase_eq hj]
  unfold Raw.rawS Raw.phiH
  refine congrArg (fun F : ℂ → ℂ => -(1 / (2 * π * Complex.I)) * logDeriv F x) (funext fun w => ?_)
  rw [Finset.prod_comm, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun r _ => ?_
  push_cast
  rw [add_comm (1:ℂ) (r:ℂ), add_comm (1:ℂ) (k:ℂ)]

/-! ### Comparison with the library -/

section Compare
variable (h0 : 0 < α) (h : α ≤ 1/2)
include h0 h

theorem hasSum_types {F : {j // Listed α j} → ℝ} {G : Sp (len α) → ℝ} (e : ∀ j : {j // Listed α j}, F j = G (listEquiv h0 h j))
    {S : ℝ} : HasSum F S ↔ HasSum G S := by
  rw [funext e]; exact (listEquiv h0 h).hasSum_iff (f := G)

theorem summable_types {F : {j // Listed α j} → ℝ} {G : Sp (len α) → ℝ}
    (e : ∀ j : {j // Listed α j}, F j = G (listEquiv h0 h j)) : Summable F ↔ Summable G := by
  rw [funext e]; exact (listEquiv h0 h).summable_iff (f := G)

theorem tsum_types {F : {j // Listed α j} → ℝ} {G : Sp (len α) → ℝ}
    (e : ∀ j : {j // Listed α j}, F j = G (listEquiv h0 h j)) : ∑' j, F j = ∑' j, G j := by
  rw [funext e]; exact (listEquiv h0 h).tsum_eq G

variable {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H)
include hS

theorem totP_lib {j : ℕ} (hj : Listed α j) : totP α T j = TS α b z (kind α j) := by
  have h1 := listed_mem h0 h hj
  rw [totP_eq h0 h hj]
  generalize kind α j = i at h1
  cases i with
  | U i => exact (hS.eq_lib h0 h h1.1 h1.2).2.1
  | V i => exact (hS.eq_lib h0 h h1.1 h1.2.le).2.1

theorem rhoP_lib {j : ℕ} (hj : Listed α j) : rhoP α z l T j = rS (len α) α b z (kind α j) := by
  have h1 := listed_mem h0 h hj
  rw [rhoP_eq h0 h hS hj]
  generalize kind α j = i at h1
  cases i with
  | U i => rfl
  | V i =>
    have h2 : (len α).toNat = i := by rw [← h1.2, ENat.toNat_natCast]
    funext x
    change (tot α b z (len α).toNat).fn x * thm α z (len α).toNat (lE α b z (len α).toNat x) = _
    rw [h2]; rfl

theorem ellP_lib {j : ℕ} (hj : Listed α j) :
    ellP (totP α T) (rhoP α z l T) j = ellD (TS α b z) (rS (len α) α b z) (kind α j) := by
  funext x; unfold ellP ellD; rw [totP_lib h0 h hS hj, rhoP_lib h0 h hS hj]

theorem softP_lib {j : ℕ} (hj : Listed α j) : softP (totP α T) (rhoP α z l T) j =
    fun x => Real.log (1 + Real.exp (-ellD (TS α b z) (rS (len α) α b z) (kind α j) x)) := by
  funext x; unfold softP; rw [ellP_lib h0 h hS hj]

end Compare

/-! ### Theorem 7.1, the equations -/

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex, l. 47-64) at Δ = cos πα, 0 < α ≤ 1/2, the equations.
Let z ≤ 0 and let l, T, H be the solution of (4.22) and ρ_i = T_iϑ_i the equilibrium densities, T_+ = T_- = T_J in the last row.
Then T_i, ρ_i are integrable and 0 < ρ_i < T_i, so that ℓ_i = log((T_i - ρ_i)/ρ_i) is defined.  At every point x
(7.5) σ_iT_i = a_i - Σ_j B_ij * ρ_j,  (7.6) ℓ_i = 4πb sin(πα) a_i - zu_i + Σ_j σ_jB_ij * R_j,  (7.7) P = -z/2 + Σ_j σ_j∫a_jR_j,
with the sums over all recorded types.  For each fixed i the series converge absolutely in L¹, L^∞ and ℝ, respectively.
P is the function (4.27) of the solution.  The list is finite for rational and infinite for irrational α. -/
theorem thm_7_1_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} (hz : z ≤ 0) {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    (∀ i, Listed α i → Integrable (totP α T i) ∧ Integrable (rhoP α z l T i) ∧
      ∀ x, 0 < rhoP α z l T i x ∧ rhoP α z l T i x < totP α T i x) ∧
    -- the convolutions are absolutely convergent integrals at every point
    (∀ i j, Listed α i → Listed α j → ∀ x, Integrable (fun y => scatTwo α i j (x - y) * rhoP α z l T j y) ∧
      Integrable fun y => scatTwo α i j (x - y) * softP (totP α T) (rhoP α z l T) j y) ∧
    -- (7.5), with convergence in L¹
    (∀ i, Listed α i → (∀ j, Listed α j → Integrable (scatConv α i j (rhoP α z l T j))) ∧
      (Summable fun j : {j // Listed α j} => ∫ x, |scatConv α i j (rhoP α z l T j) x|) ∧
      ∀ x, (Summable fun j : {j // Listed α j} => scatConv α i j (rhoP α z l T j) x) ∧
        (entry α i).σ * totP α T i x = scatOne α i x - ∑' j : {j // Listed α j}, scatConv α i j (rhoP α z l T j) x) ∧
    -- (7.6), with convergence in L^∞
    (∀ i, Listed α i → (∃ m : {j // Listed α j} → ℝ, Summable m ∧
        ∀ (j : {j // Listed α j}) x, |(entry α j).σ * scatConv α i j (softP (totP α T) (rhoP α z l T) j) x| ≤ m j) ∧
      ∀ x, ellP (totP α T) (rhoP α z l T) i x = 4 * π * b * Real.sin (π * α) * scatOne α i x - z * (entry α i).u +
        ∑' j : {j // Listed α j}, (entry α j).σ * scatConv α i j (softP (totP α T) (rhoP α z l T) j) x) ∧
    -- (7.7)
    (∀ j, Listed α j → Integrable fun x => scatOne α j x * softP (totP α T) (rhoP α z l T) j x) ∧
    (Summable fun j : {j // Listed α j} => |(entry α j).σ * ∫ x, scatOne α j x * softP (totP α T) (rhoP α z l T) j x|) ∧
    pressP α b z l = -z / 2 +
      ∑' j : {j // Listed α j}, (entry α j).σ * ∫ x, scatOne α j x * softP (totP α T) (rhoP α z l T) j x := by
  have hL := isLen_len h0 h
  have S := scattering hL b hz
  have eT := fun {j : ℕ} (hj : Listed α j) => totP_lib h0 h hS hj
  have eR := fun {j : ℕ} (hj : Listed α j) => rhoP_lib h0 h hS hj
  have eS := fun {j : ℕ} (hj : Listed α j) => softP_lib h0 h hS hj
  have eL := fun {j : ℕ} (hj : Listed α j) => ellP_lib h0 h hS hj
  let sp := fun {j : ℕ} (hj : Listed α j) => (⟨kind α j, listed_mem h0 h hj⟩ : Sp (len α))
  have hll : ∀ {j : ℕ} (_ : Listed α j), LL (rhoP α z l T j) ∧ LL (softP (totP α T) (rhoP α z l T) j) := fun {j} hj => by
    refine ⟨?_, ?_⟩
    · rw [eR hj]; exact LL.of_int (S.in_class.1 (sp hj)).2
    · rw [eS hj]; exact S.in_class.2.ll_soft (sp hj)
  refine ⟨fun i hi => ?_, fun i j hi hj x =>
    ⟨LL.int_ci (ci_scatTwo α i j) (hll hj).1 x, LL.int_ci (ci_scatTwo α i j) (hll hj).2 x⟩,
    fun i hi => ⟨fun j hj => ?_, ?_, fun x => ?_⟩, fun i hi => ⟨?_, fun x => ?_⟩, fun j hj => ?_, ?_, ?_⟩
  · rw [eT hi, eR hi]
    exact ⟨(S.in_class.1 (sp hi)).1, (S.in_class.1 (sp hi)).2, S.pos (sp hi)⟩
  · rw [eR hj]
    exact scatConv_int α i j (S.in_class.1 (sp hj)).2
  · exact (summable_types h0 h (G := fun j => ∫ x, |Plane.conv (Species.B α (kind α i) j) (rS (len α) α b z j) x|)
      fun j => by simp only [scatConv_eq hi j.2, eR j.2]; rfl).2 (S.density_abs (sp hi))
  · have k := (hasSum_types h0 h (F := fun j : {j // Listed α j} => scatConv α i j (rhoP α z l T j) x)
      (G := fun j => Plane.conv (Species.B α (kind α i) j) (rS (len α) α b z j) x)
      fun j => by simp only [scatConv_eq hi j.2, eR j.2]; rfl).2 (S.density (sp hi) x)
    refine ⟨k.summable, ?_⟩
    rw [k.tsum_eq, eT hi, scatOne_eq hi, (entry_eq hi).2.2]; ring
  · obtain ⟨M, hM, hM'⟩ := S.potential_abs (sp hi)
    refine ⟨fun j => M (listEquiv h0 h j), (listEquiv h0 h).summable_iff.2 hM, fun j x => ?_⟩
    rw [scatConv_eq hi j.2, eS j.2, (entry_eq j.2).2.2]
    exact hM' (listEquiv h0 h j) x
  · have k := (hasSum_types h0 h
      (F := fun j : {j // Listed α j} => (entry α j).σ * scatConv α i j (softP (totP α T) (rhoP α z l T) j) x)
      (G := fun j => j.1.sg α * Plane.conv (Species.B α (kind α i) j)
        (fun y => Real.log (1 + Real.exp (-ellD (TS α b z) (rS (len α) α b z) j y))) x)
      fun j => by simp only [scatConv_eq hi j.2, eS j.2, (entry_eq j.2).2.2]; rfl).2 (S.potential (sp hi) x)
    rw [k.tsum_eq, eL hi, scatOne_eq hi, (entry_eq hi).1]; ring
  · exact scatOne_int α j (hll hj).2
  · exact (summable_types h0 h (G := fun j => |j.1.sg α * ∫ x, j.1.a α x *
      Real.log (1 + Real.exp (-ellD (TS α b z) (rS (len α) α b z) j x))|)
      fun j => by simp only [scatOne_eq j.2, eS j.2, (entry_eq j.2).2.2]; rfl).2 S.pressure_abs
  · have k := (hasSum_types h0 h
      (F := fun j : {j // Listed α j} => (entry α j).σ * ∫ x, scatOne α j x * softP (totP α T) (rhoP α z l T) j x)
      (G := fun j => j.1.sg α * ∫ x, j.1.a α x * Real.log (1 + Real.exp (-ellD (TS α b z) (rS (len α) α b z) j x)))
      fun j => by simp only [scatOne_eq j.2, eS j.2, (entry_eq j.2).2.2]; rfl).2 S.pressure
    rw [k.tsum_eq, pressP_eq h0 h hS]; ring

#print axioms eq_7_2_easyPlane
#print axioms eq_7_3_easyPlane
#print axioms eq_7_4_easyPlane
#print axioms thm_7_1_easyPlane
end XXZ.AnnalsGibbs.TBA.Main
end
