import AnnalsGibbs.ClaudeTBAMainB
import AnnalsGibbs.ClaudeTBAThm71

/-!
Statement file for Theorem 7.1 at Δ ≥ 1 (thermal/14o_scattering.tex:10-64): the equations (4.2), (4.3) in terms of the
two-body scattering kernels (7.2), (7.3).

For Δ ≥ 1 the species are the rows i = 1, 2, …, with u_i = i, φ_i = 0 and σ_i = 1.  The kernel a_i of (7.2) is the density
a_i of (4.1) for i ≥ 1, and a_0 = 0.  The kernels, the equations (4.2), (4.3) and the class (4.4) are those of
`ClaudeTBAMainA`; P is the function (4.8) of `ClaudeTBAMainB`.  Row j of the paper is the term j - 1 of a series over ℕ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The kernels (7.2), (7.3) and the potentials -/

section Definitions
variable {X : Type*}

/-- (7.3) with φ_i = 0: B_ij = Σ_{l=0}^m w_{m,l} a_{|i-j|+2l}, m = min(i,j), where w_{m,0} = w_{m,m} = 1 and w_{m,l} = 2 for
0 < l < m.  Here |i-j| = max(i,j) - min(i,j). -/
def scatB (a : ℕ → X → ℝ) (i j : ℕ) (x : X) : ℝ :=
  ∑ l ∈ Finset.range (min i j + 1), (if l = 0 ∨ l = min i j then 1 else 2) * a (max i j - min i j + 2 * l) x

/-- (B_ij * f_j)(x) = ∫ B_ij(x-y) f_j(y) dy. -/
def scatC [AddCommGroup X] [MeasureSpace X] (a f : ℕ → X → ℝ) (i j : ℕ) (x : X) : ℝ := ∫ y, scatB a i j (x - y) * f j y

/-- ℓ_i = log((T_i - ρ_i)/ρ_i). -/
def potL (T ρ : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ := Real.log ((T i x - ρ i x) / ρ i x)

/-- R_i = log(1 + e^{-ℓ_i}). -/
def potR (T ρ : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ := Real.log (1 + Real.exp (-potL T ρ i x))

end Definitions

/-- (7.2) (eq:rawak, thermal/14o_scattering.tex:13-16) at Δ = 1, where φ(w) = w/2 and η = i:
a_n(x) = -(1/2πi) d/dx log[φ(x+nη)/φ(x-nη)]. -/
theorem eq_7_2_isotropic (n : ℕ) (x : ℝ) : (aLin n x : ℂ) = -(1 / (2 * π * Complex.I)) *
    logDeriv (fun w : ℂ => ((w + n * Complex.I) / 2) / ((w - n * Complex.I) / 2)) x := by
  have h := Raw.rawA_line n x
  unfold Raw.rawA Raw.phiR at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, Int.cast_natCast] at h
  exact h.symm

/-- (7.2) (eq:rawak, thermal/14o_scattering.tex:13-16) for Δ > 1, where φ(w) = sin(w/2) and η = it, t = arcosh Δ:
a_n(x) = -(1/2πi) d/dx log[φ(x+nη)/φ(x-nη)]. -/
theorem eq_7_2_easyAxis {t : ℝ} (ht : 0 < t) (n : ℕ) (x : ℝ) :
    (aCir t n (x : AddCircle (2 * π)) : ℂ) = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun w : ℂ => Complex.sin ((w + n * (t * Complex.I)) / 2) /
        Complex.sin ((w - n * (t * Complex.I)) / 2)) x := by
  have h := Raw.rawA_circle ht n x
  unfold Raw.rawA Raw.phiT at h
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Int.cast_natCast] at h
  exact h.symm

/-- B_ij = B_ji. -/
theorem scatB_comm {X : Type*} (a : ℕ → X → ℝ) (i j : ℕ) : scatB a i j = scatB a j i := by
  unfold scatB
  rw [min_comm, max_comm]

/-! ### Reduction to the statement of the library -/

section Reduction
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant] (M : Model X volume)

/-- The kernel (7.3) is the kernel B_ij of the library. -/
theorem scatB_eq (h0 : ∀ x, M.a 0 x = 0) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : scatB M.a i j = Axis.Bk M i j := by
  funext x
  rw [Axis.Bk_eq M hi hj]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : max i j - min i j = Axis.gap i j := by unfold Axis.gap; omega
  have e1 : ∀ n, Axis.a0 M n x = M.a n x := fun n => by
    rcases n with - | n
    · rw [Axis.a0_zero, h0]
    · rw [Axis.a0_succ]
  rw [e1, e, Scat.w, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat]

theorem scatC_eq (h0 : ∀ x, M.a 0 x = 0) (f : ℕ → X → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (x : X) :
    scatC M.a f i j x = conv volume (Axis.Bk M i j) (f j) x := by
  rw [conv_eq, scatC, scatB_eq M h0 hi hj]

variable {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} (hs : s = M.S.s) (ha : a = M.a) (hg : g = M.g) (h0 : ∀ x, a 0 x = 0)
  {b z : ℝ} (hz : z ≤ 0)
include hs ha hg h0 hz

theorem equations_all {l T ρ : ℕ → X → ℝ} (hl : Class44 z l) (h42 : Eq42 s g b l) (hT : BddRows T) (h43 : Eq43 s l T)
    (hρ : ∀ i x, ρ i x = T i x - hole l T i x) :
    (∀ i, 1 ≤ i → Integrable (T i) ∧ Integrable (ρ i) ∧ ∀ x, 0 < ρ i x ∧ ρ i x < T i x ∧ potL T ρ i x = l i x) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → ∀ x, Integrable (fun y => scatB a i j (x - y) * ρ j y) ∧
      Integrable fun y => scatB a i j (x - y) * potR T ρ j y) ∧
    (∀ i, 1 ≤ i → (∀ j, 1 ≤ j → Integrable (scatC a ρ i j)) ∧
      (Summable fun j : ℕ => ∫ x, |scatC a ρ i (j+1) x|) ∧
      ∀ x, (Summable fun j : ℕ => scatC a ρ i (j+1) x) ∧ T i x = a i x - ∑' j : ℕ, scatC a ρ i (j+1) x) ∧
    (∀ i, 1 ≤ i → (∃ m : ℕ → ℝ, Summable m ∧ ∀ (j : ℕ) x, |scatC a (potR T ρ) i (j+1) x| ≤ m j) ∧
      ∀ x, potL T ρ i x = 4 * π * b * g * a i x - z * i + ∑' j : ℕ, scatC a (potR T ρ) i (j+1) x) ∧
    (∀ j, 1 ≤ j → Integrable fun x => a j x * potR T ρ j x) ∧
    (Summable fun j : ℕ => |∫ x, a (j+1) x * potR T ρ (j+1) x|) ∧
    pressureP s a g b l = -z / 2 + ∑' j : ℕ, ∫ x, a (j+1) x * potR T ρ (j+1) x := by
  subst hs ha hg
  have nl := nonlinear_iff.2 ⟨hl, h42⟩
  have lt := linear_iff.2 ⟨hT, h43⟩
  obtain rfl : ρ = Axis.rho l T := funext fun i => funext fun x => hρ i x
  obtain ⟨⟨h1, h2⟩, h3, -, -, -⟩ := M.scattering hz nl lt
  have hk := fun i j => Axis.ker_Bk M i j
  obtain ⟨E, -, hR1, hR2⟩ := Axis.PotClass.R h2
  have lR : ∀ j, 1 ≤ j → Axis.LX volume (potR T (Axis.rho l T) j) := fun j hj => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact Axis.LX.of_ae (hR1 _ hj) (hR2 n)
  have la : ∀ j, 1 ≤ j → Axis.Ker volume (M.a j) := fun j hj => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact Axis.ker_a M n
  have eC := fun (f : ℕ → X → ℝ) i (hi : 1 ≤ i) (j : ℕ) x => scatC_eq M h0 f hi (show 1 ≤ j + 1 by omega) x
  rw [pressureP_eq]
  refine ⟨fun i hi => ⟨(h1 i hi).1, (h1 i hi).2.1, fun x => ⟨((h1 i hi).2.2 x).1, ((h1 i hi).2.2 x).2,
    Axis.ell_eq M nl lt hi x⟩⟩, fun i j hi hj x => ?_, fun i hi => ⟨fun j hj => ?_, ?_, fun x => ⟨?_, ?_⟩⟩,
    fun i hi => ⟨?_, fun x => ?_⟩, fun j hj => ?_, h3.pressure_abs, ?_⟩
  · rw [scatB_eq M h0 hi hj]
    exact ⟨(Axis.LX.of_int (h1 j hj).2.1).int (hk i j) x, (lR j hj).int (hk i j) x⟩
  · rw [show scatC M.a (Axis.rho l T) i j = _ from funext (scatC_eq M h0 _ hi hj)]
    exact Axis.conv_int (hk i j) (h1 j hj).2.1
  · simp only [eC _ i hi]
    exact h3.density_abs i hi
  · simp only [eC _ i hi]
    exact (h3.density i hi x).summable
  · simp only [eC _ i hi]
    rw [(h3.density i hi x).tsum_eq]; ring
  · simp only [eC _ i hi]
    exact h3.potential_abs i hi
  · simp only [eC _ i hi]
    have := (h3.potential i hi x).tsum_eq
    change ∑' j, conv volume (Axis.Bk M i (j+1)) (potR T (Axis.rho l T) (j+1)) x = potL T (Axis.rho l T) i x - _ at this
    rw [this]; ring
  · refine ((lR j hj).int (la j hj) 0).congr (Eventually.of_forall fun x => ?_)
    change M.a j (0 - x) * _ = M.a j x * _
    rw [zero_sub, M.a_even]
  · have := h3.pressure.tsum_eq
    change ∑' j, ∫ x, M.a (j+1) x * potR T (Axis.rho l T) (j+1) x = _ at this
    rw [this]; ring

/-- The equations of Theorem 7.1, with ρ_i = T_i - H_i in the rows i ≥ 1. -/
theorem equations_of {l T ρ : ℕ → X → ℝ} (hl : Class44 z l) (h42 : Eq42 s g b l) (hT : BddRows T) (h43 : Eq43 s l T)
    (hρ : ∀ i, 1 ≤ i → ∀ x, ρ i x = T i x - hole l T i x) :
    (∀ i, 1 ≤ i → Integrable (T i) ∧ Integrable (ρ i) ∧ ∀ x, 0 < ρ i x ∧ ρ i x < T i x ∧ potL T ρ i x = l i x) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → ∀ x, Integrable (fun y => scatB a i j (x - y) * ρ j y) ∧
      Integrable fun y => scatB a i j (x - y) * potR T ρ j y) ∧
    (∀ i, 1 ≤ i → (∀ j, 1 ≤ j → Integrable (scatC a ρ i j)) ∧
      (Summable fun j : ℕ => ∫ x, |scatC a ρ i (j+1) x|) ∧
      ∀ x, (Summable fun j : ℕ => scatC a ρ i (j+1) x) ∧ T i x = a i x - ∑' j : ℕ, scatC a ρ i (j+1) x) ∧
    (∀ i, 1 ≤ i → (∃ m : ℕ → ℝ, Summable m ∧ ∀ (j : ℕ) x, |scatC a (potR T ρ) i (j+1) x| ≤ m j) ∧
      ∀ x, potL T ρ i x = 4 * π * b * g * a i x - z * i + ∑' j : ℕ, scatC a (potR T ρ) i (j+1) x) ∧
    (∀ j, 1 ≤ j → Integrable fun x => a j x * potR T ρ j x) ∧
    (Summable fun j : ℕ => |∫ x, a (j+1) x * potR T ρ (j+1) x|) ∧
    pressureP s a g b l = -z / 2 + ∑' j : ℕ, ∫ x, a (j+1) x * potR T ρ (j+1) x := by
  have h := equations_all M hs ha hg h0 hz hl h42 hT h43 (ρ := fun i x => T i x - hole l T i x) fun _ _ => rfl
  set ρ' : ℕ → X → ℝ := fun i x => T i x - hole l T i x with hρ'
  have e : ∀ i, 1 ≤ i → ρ i = ρ' i := fun i hi => funext (hρ i hi)
  have eL : ∀ i, 1 ≤ i → potL T ρ i = potL T ρ' i := fun i hi => by unfold potL; rw [e i hi]
  have eR : ∀ i, 1 ≤ i → potR T ρ i = potR T ρ' i := fun i hi => by unfold potR; rw [eL i hi]
  have c1 : ∀ i j, 1 ≤ j → scatC a ρ i j = scatC a ρ' i j := fun i j hj => by unfold scatC; rw [e j hj]
  have c2 : ∀ i j, 1 ≤ j → scatC a (potR T ρ) i j = scatC a (potR T ρ') i j := fun i j hj => by
    unfold scatC; rw [eR j hj]
  have d1 : ∀ i (j : ℕ), scatC a ρ i (j+1) = scatC a ρ' i (j+1) := fun i j => c1 i _ (by omega)
  have d2 : ∀ i (j : ℕ), scatC a (potR T ρ) i (j+1) = scatC a (potR T ρ') i (j+1) := fun i j => c2 i _ (by omega)
  have d3 : ∀ j : ℕ, potR T ρ (j+1) = potR T ρ' (j+1) := fun j => eR _ (by omega)
  simp only [d1, d2, d3]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun i hi => ?_, fun i j hi hj x => ?_, fun i hi => ⟨fun j hj => ?_, (h3 i hi).2⟩, fun i hi => ⟨(h4 i hi).1, ?_⟩,
    fun j hj => ?_, h6, h7⟩
  · rw [e i hi, eL i hi]; exact h1 i hi
  · rw [e j hj, eR j hj]; exact h2 i j hi hj x
  · rw [c1 i j hj]; exact (h3 i hi).1 j hj
  · rw [eL i hi]; exact (h4 i hi).2
  · rw [eR j hj]; exact h5 j hj

end Reduction

/-! ### (7.3) as a logarithmic derivative -/

theorem aLin_zero (x : ℝ) : aLin 0 x = 0 := by simp [aLin]

theorem aCir_zero (t : ℝ) (x : AddCircle (2 * π)) : aCir t 0 x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H x => rw [aCir_coe]; simp

/-- The product over the members r = 1, …, i and k = 1, …, j of two strings, for the shift η = it. -/
theorem prod_members (φ : ℂ → ℂ) (t : ℝ) (i j : ℕ) (x : ℝ) : Raw.rawS φ t i j 0 0 x = -(1 / (2 * π * Complex.I)) *
    logDeriv (fun w : ℂ => ∏ r ∈ Finset.Icc 1 i, ∏ k ∈ Finset.Icc 1 j,
      (φ (w + (2 * r - 2 * k - i + j + 2) * (t * Complex.I)) / φ (w + (2 * r - 2 * k - i + j - 2) * (t * Complex.I)))) x := by
  unfold Raw.rawS
  congr 2
  funext w
  have e : ∀ (f : ℕ → ℂ) (n : ℕ), ∏ r ∈ Finset.Icc 1 n, f r = ∏ r ∈ Finset.range n, f (r+1) := fun f n => by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 n 1]
    rfl
  rw [Finset.prod_comm, e]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [e]
  refine Finset.prod_congr rfl fun k _ => ?_
  push_cast
  simp only [sub_self, zero_mul, add_zero]

/-- (7.3) (eq:rawB, thermal/14o_scattering.tex:17-31) at Δ = 1, where φ(w) = w/2 and η = i.  For i ≥ j and x ≠ 0 the kernel
B_ij is -(1/2πi) d/dx log of the product over r = 1, …, i and k = 1, …, j of the two-body factors
φ(x+(2r-2k-i+j+2)η)/φ(x+(2r-2k-i+j-2)η). -/
theorem eq_7_3_isotropic {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) {x : ℝ} (hx : x ≠ 0) :
    (scatB aLin i j x : ℂ) = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun w : ℂ => ∏ r ∈ Finset.Icc 1 i, ∏ k ∈ Finset.Icc 1 j,
        ((w + (2 * r - 2 * k - i + j + 2) * Complex.I) / 2 / ((w + (2 * r - 2 * k - i + j - 2) * Complex.I) / 2))) x := by
  have h := prod_members Raw.phiR 1 i j x
  rw [Raw.rawS_line hj hij hx, ← scatB_eq lineModel aLin_zero (hj.trans hij) hj] at h
  simp only [Raw.phiR, Complex.ofReal_one, one_mul] at h
  exact h

/-- (7.3) (eq:rawB, thermal/14o_scattering.tex:17-31) for Δ > 1, where φ(w) = sin(w/2) and η = it, t = arcosh Δ.  For i ≥ j
and x ∉ 2πℤ the kernel B_ij is -(1/2πi) d/dx log of the product over r = 1, …, i and k = 1, …, j of the two-body factors
φ(x+(2r-2k-i+j+2)η)/φ(x+(2r-2k-i+j-2)η). -/
theorem eq_7_3_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) {x : ℝ}
    (hx : (x : AddCircle (2 * π)) ≠ 0) :
    (scatB (aCir t) i j (x : AddCircle (2 * π)) : ℂ) = -(1 / (2 * π * Complex.I)) *
      logDeriv (fun w : ℂ => ∏ r ∈ Finset.Icc 1 i, ∏ k ∈ Finset.Icc 1 j,
        (Complex.sin ((w + (2 * r - 2 * k - i + j + 2) * (t * Complex.I)) / 2) /
          Complex.sin ((w + (2 * r - 2 * k - i + j - 2) * (t * Complex.I)) / 2))) x := by
  subst ht
  have h := prod_members Raw.phiT (Real.arcosh Δ) i j x
  rw [Raw.rawS_circle hΔ hj hij hx, ← scatB_eq (circleModel Δ hΔ) (aCir_zero _) (hj.trans hij) hj] at h
  exact h

/-! ### Theorem 7.1 -/

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex:47-64) at Δ = 1, the equations.
Let z ≤ 0 and let l, T be the solutions of Lemma 4.1 and ρ_i = T_i - H_i the equilibrium densities.  Then T_i, ρ_i are
integrable and 0 < ρ_i < T_i, so that ℓ_i = log((T_i - ρ_i)/ρ_i) is defined; it equals l_i.  At every point x
(7.5) T_i = a_i - Σ_j B_ij * ρ_j,  (7.6) ℓ_i = 4πb a_i - zi + Σ_j B_ij * R_j,  (7.7) P = -z/2 + Σ_j ∫ a_j R_j,
and the series converge absolutely in L¹, L^∞ and ℝ for each fixed row i.  P is the function (4.8) of the solution. -/
theorem thm_7_1_isotropic {b z : ℝ} (hz : z ≤ 0) {l T ρ : ℕ → ℝ → ℝ} (hl : Class44 z l) (h42 : Eq42 sLin 1 b l)
    (hT : BddRows T) (h43 : Eq43 sLin l T) (hρ : ∀ i, 1 ≤ i → ∀ x, ρ i x = T i x - hole l T i x) :
    (∀ i, 1 ≤ i → Integrable (T i) ∧ Integrable (ρ i) ∧ ∀ x, 0 < ρ i x ∧ ρ i x < T i x ∧ potL T ρ i x = l i x) ∧
    -- the convolutions are absolutely convergent integrals at every point
    (∀ i j, 1 ≤ i → 1 ≤ j → ∀ x, Integrable (fun y => scatB aLin i j (x - y) * ρ j y) ∧
      Integrable fun y => scatB aLin i j (x - y) * potR T ρ j y) ∧
    -- (7.5), with convergence in L¹
    (∀ i, 1 ≤ i → (∀ j, 1 ≤ j → Integrable (scatC aLin ρ i j)) ∧
      (Summable fun j : ℕ => ∫ x, |scatC aLin ρ i (j+1) x|) ∧
      ∀ x, (Summable fun j : ℕ => scatC aLin ρ i (j+1) x) ∧ T i x = aLin i x - ∑' j : ℕ, scatC aLin ρ i (j+1) x) ∧
    -- (7.6), with convergence in L^∞
    (∀ i, 1 ≤ i → (∃ m : ℕ → ℝ, Summable m ∧ ∀ (j : ℕ) x, |scatC aLin (potR T ρ) i (j+1) x| ≤ m j) ∧
      ∀ x, potL T ρ i x = 4 * π * b * aLin i x - z * i + ∑' j : ℕ, scatC aLin (potR T ρ) i (j+1) x) ∧
    -- (7.7)
    (∀ j, 1 ≤ j → Integrable fun x => aLin j x * potR T ρ j x) ∧
    (Summable fun j : ℕ => |∫ x, aLin (j+1) x * potR T ρ (j+1) x|) ∧
    pressureP sLin aLin 1 b l = -z / 2 + ∑' j : ℕ, ∫ x, aLin (j+1) x * potR T ρ (j+1) x := by
  have h := equations_of lineModel (g := 1) sLin_eq aLin_eq rfl aLin_zero hz hl h42 hT h43 hρ
  simpa only [mul_one] using h

/-- **Theorem 7.1** (thm:coupled, thermal/14o_scattering.tex:47-64) for Δ > 1, the equations; the assertions are those of
`thm_7_1_isotropic` on the circle ℝ/2πℤ, with t = arcosh Δ and g = sinh t in (7.6). -/
theorem thm_7_1_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ} (hz : z ≤ 0)
    {l T ρ : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 z l) (h42 : Eq42 (sCir t) (Real.sinh t) b l)
    (hT : BddRows T) (h43 : Eq43 (sCir t) l T) (hρ : ∀ i, 1 ≤ i → ∀ x, ρ i x = T i x - hole l T i x) :
    (∀ i, 1 ≤ i → Integrable (T i) ∧ Integrable (ρ i) ∧ ∀ x, 0 < ρ i x ∧ ρ i x < T i x ∧ potL T ρ i x = l i x) ∧
    -- the convolutions are absolutely convergent integrals at every point
    (∀ i j, 1 ≤ i → 1 ≤ j → ∀ x, Integrable (fun y => scatB (aCir t) i j (x - y) * ρ j y) ∧
      Integrable fun y => scatB (aCir t) i j (x - y) * potR T ρ j y) ∧
    -- (7.5), with convergence in L¹
    (∀ i, 1 ≤ i → (∀ j, 1 ≤ j → Integrable (scatC (aCir t) ρ i j)) ∧
      (Summable fun j : ℕ => ∫ x, |scatC (aCir t) ρ i (j+1) x|) ∧
      ∀ x, (Summable fun j : ℕ => scatC (aCir t) ρ i (j+1) x) ∧
        T i x = aCir t i x - ∑' j : ℕ, scatC (aCir t) ρ i (j+1) x) ∧
    -- (7.6), with convergence in L^∞
    (∀ i, 1 ≤ i → (∃ m : ℕ → ℝ, Summable m ∧ ∀ (j : ℕ) x, |scatC (aCir t) (potR T ρ) i (j+1) x| ≤ m j) ∧
      ∀ x, potL T ρ i x = 4 * π * b * Real.sinh t * aCir t i x - z * i +
        ∑' j : ℕ, scatC (aCir t) (potR T ρ) i (j+1) x) ∧
    -- (7.7)
    (∀ j, 1 ≤ j → Integrable fun x => aCir t j x * potR T ρ j x) ∧
    (Summable fun j : ℕ => |∫ x, aCir t (j+1) x * potR T ρ (j+1) x|) ∧
    pressureP (sCir t) (aCir t) (Real.sinh t) b l =
      -z / 2 + ∑' j : ℕ, ∫ x, aCir t (j+1) x * potR T ρ (j+1) x := by
  subst ht
  exact equations_of (circleModel Δ hΔ) (sCir_eq _) rfl rfl (aCir_zero _) hz hl h42 hT h43 hρ

#print axioms eq_7_2_isotropic
#print axioms eq_7_2_easyAxis
#print axioms eq_7_3_isotropic
#print axioms eq_7_3_easyAxis
#print axioms thm_7_1_isotropic
#print axioms thm_7_1_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
