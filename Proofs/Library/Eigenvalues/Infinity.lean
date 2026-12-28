import Mathlib
import XXZ.Step36Pencil

/-! Step 36, general part 6. The slope function at infinity.

Let `ω_i` be analytic eigenvalues of `B + sA` near `s = 0`. For real `t = 1/s` the eigenvalues
of `A + tB` are `t ω_i(1/t)`, with `t`-derivative `ω_i(s) - s ω_i'(s)`, which tends to the
eigenvalue `ω_i(0)` of `B`. The chain identity then shows that `P_c / Q` has the finite limit
`∏_i (c - ω_i(0))` along the real axis. If `c` is not an eigenvalue of `B` this limit is not
zero, so `P_c ≠ 0` and `deg P_c ≤ deg Q`. Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

/-- Value of the reversed polynomial. -/
theorem rev_eval (f : ℂ[X]) {y : ℂ} (hy : y ≠ 0) :
    f.reverse.eval y = f.eval y⁻¹ * y ^ f.natDegree := by
  haveI : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ f
  rw [invOf_eq_inv, inv_inv] at h
  have h' : f.reverse.eval y * y⁻¹ ^ f.natDegree = f.eval y⁻¹ := h
  rw [← h', mul_assoc, ← mul_pow, inv_mul_cancel₀ hy, one_pow, mul_one]

theorem eq_at_zero_of_eventuallyEq {φ₁ φ₂ : ℝ → ℂ} (h₁ : ContinuousAt φ₁ 0)
    (h₂ : ContinuousAt φ₂ 0) (h : ∀ᶠ s in 𝓝[≠] (0:ℝ), φ₁ s = φ₂ s) : φ₁ 0 = φ₂ 0 :=
  tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds) h

/-- Two polynomials whose quotient has a finite nonzero limit along the real axis. -/
theorem degree_of_infinity {P Q : ℂ[X]} {g : ℝ → ℂ} (hQ : Q ≠ 0) (hg : ContinuousAt g 0)
    (hg0 : g 0 ≠ 0)
    (h : ∀ᶠ s : ℝ in 𝓝[≠] 0, P.eval ((s⁻¹ : ℝ) : ℂ) = Q.eval ((s⁻¹ : ℝ) : ℂ) * g s) :
    P ≠ 0 ∧ P.natDegree ≤ Q.natDegree := by
  have hrev : ∀ f : ℂ[X], ContinuousAt (fun s : ℝ => f.reverse.eval (s:ℂ)) 0 := fun f =>
    (f.reverse.continuous.comp Complex.continuous_ofReal).continuousAt
  have hrev0 : ∀ f : ℂ[X], f.reverse.eval ((0:ℝ):ℂ) = f.leadingCoeff := fun f => by
    rw [Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  have hrel : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      P.reverse.eval (s:ℂ) * (s:ℂ) ^ Q.natDegree =
        Q.reverse.eval (s:ℂ) * (s:ℂ) ^ P.natDegree * g s := by
    filter_upwards [h, self_mem_nhdsWithin] with s hs hs0
    have hy : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    rw [Complex.ofReal_inv] at hs
    rw [rev_eval P hy, rev_eval Q hy, hs]
    ring
  have hPne : P ≠ 0 := by
    intro hP0
    have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, Q.reverse.eval (s:ℂ) * g s = (fun _ : ℝ => (0:ℂ)) s := by
      filter_upwards [hrel] with s hs
      rw [hP0, reverse_zero, eval_zero, zero_mul, natDegree_zero, pow_zero, mul_one] at hs
      exact hs.symm
    have h2 : Q.reverse.eval ((0:ℝ):ℂ) * g 0 = 0 :=
      eq_at_zero_of_eventuallyEq (φ₁ := fun s : ℝ => Q.reverse.eval (s:ℂ) * g s)
        (φ₂ := fun _ : ℝ => (0:ℂ)) ((hrev Q).mul hg) continuousAt_const h1
    rw [hrev0] at h2
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hQ) hg0) h2
  refine ⟨hPne, ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, P.reverse.eval (s:ℂ) =
      Q.reverse.eval (s:ℂ) * (s:ℂ) ^ (P.natDegree - Q.natDegree) * g s := by
    filter_upwards [hrel, self_mem_nhdsWithin] with s hs hs0
    have hy : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hpow : (s:ℂ) ^ P.natDegree =
        (s:ℂ) ^ (P.natDegree - Q.natDegree) * (s:ℂ) ^ Q.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hpow] at hs
    refine mul_right_cancel₀ (pow_ne_zero Q.natDegree hy) ?_
    rw [hs]
    ring
  have hpc : ContinuousAt (fun s : ℝ => (s:ℂ) ^ (P.natDegree - Q.natDegree)) 0 :=
    (Complex.continuous_ofReal.pow _).continuousAt
  have h2 : P.reverse.eval ((0:ℝ):ℂ) =
      Q.reverse.eval ((0:ℝ):ℂ) * ((0:ℝ):ℂ) ^ (P.natDegree - Q.natDegree) * g 0 :=
    eq_at_zero_of_eventuallyEq (φ₁ := fun s : ℝ => P.reverse.eval (s:ℂ))
      (φ₂ := fun s : ℝ => Q.reverse.eval (s:ℂ) * (s:ℂ) ^ (P.natDegree - Q.natDegree) * g s)
      (hrev P) (((hrev Q).mul hpc).mul hg) h1
  rw [hrev0, hrev0, Complex.ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero,
    zero_mul] at h2
  exact leadingCoeff_ne_zero.mpr hPne h2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenvalues of a nonzero multiple of a matrix. -/
theorem charpoly_smul_of_family {M : Matrix ι ι ℂ} {ω : ι → ℂ} {t : ℂ} (ht : t ≠ 0)
    (h : M.charpoly = ∏ i, (X - C (ω i))) :
    (t • M).charpoly = ∏ i, (X - C (t * ω i)) := by
  refine Polynomial.funext fun E => ?_
  have hM : Matrix.scalar ι E - t • M = t • (Matrix.scalar ι (E / t) - M) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> first | (field_simp; ring) | field_simp | ring
  rw [Matrix.eval_charpoly, hM, Matrix.det_smul, ← Matrix.eval_charpoly, h, eval_prod, eval_prod,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  first | (field_simp; ring) | field_simp | ring

/-- The slope at `t = 1/s` of the branch `t ω_i(1/t)`. -/
def infSlope (ω : ι → ℝ → ℝ) (i : ι) (s : ℝ) : ℝ := ω i s - s * deriv (ω i) s

@[simp] theorem infSlope_zero (ω : ι → ℝ → ℝ) (i : ι) : infSlope ω i 0 = ω i 0 := by
  simp [infSlope]

theorem infSlope_continuousAt {A B : Matrix ι ι ℂ} {ω : ι → ℝ → ℝ} (hω : RealFamily B A 0 ω)
    (i : ι) : ContinuousAt (infSlope ω i) 0 := by
  show ContinuousAt (fun s => ω i s - s * deriv (ω i) s) 0
  exact (hω.analytic i).continuousAt.sub
    (continuousAt_id.mul (hω.analytic i).deriv.continuousAt)

/-- The values at `s = 0` are the eigenvalues of `B`. -/
theorem charpoly_at_infinity {A B : Matrix ι ι ℂ} {ω : ι → ℝ → ℝ} (hω : RealFamily B A 0 ω) :
    B.charpoly = ∏ i, (X - C ((ω i 0 : ℝ) : ℂ)) := by
  have h := hω.roots.self_of_nhds
  simpa using h

/-- The chain identity along the real axis near infinity. -/
theorem infinity_identity {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G) (c : ℂ)
    {ω : ι → ℝ → ℝ} (hω : RealFamily B A 0 ω) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0,
      (slopeNum (charF A B) G c).eval ((s⁻¹ : ℝ) : ℂ) =
        (slopeDen (charF A B) G).eval ((s⁻¹ : ℝ) : ℂ) *
          ∏ i, (c - ((infSlope ω i s : ℝ) : ℂ)) := by
  obtain ⟨V, hVroots, hVopen, hV0⟩ := eventually_nhds_iff.mp hω.roots
  have han : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, AnalyticAt ℝ (ω i) s :=
    eventually_all.mpr fun i => (hω.analytic i).eventually_analyticAt
  have key : ∀ t : ℝ, t ≠ 0 → t⁻¹ ∈ V →
      (A + (t:ℂ) • B).charpoly = ∏ i, (X - C (((t * ω i t⁻¹ : ℝ)) : ℂ)) := by
    intro t ht hV
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have h1 := charpoly_smul_of_family ht' (hVroots t⁻¹ hV)
    have h2 : (t:ℂ) • (B + ((t⁻¹ : ℝ) : ℂ) • A) = A + (t:ℂ) • B := by
      rw [smul_add, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht', one_smul, add_comm]
    rw [h2] at h1
    rw [h1]
    refine prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds han,
    mem_nhdsWithin_of_mem_nhds (hVopen.mem_nhds hV0), self_mem_nhdsWithin] with s hs hsV hs0
  have hs0' : s ≠ 0 := hs0
  have ht₁ : s⁻¹ ≠ 0 := inv_ne_zero hs0'
  have hinv : (s⁻¹)⁻¹ = s := inv_inv s
  have hz : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s⁻¹ := (hasDerivAt_id s⁻¹).ofReal_comp
  have hρ : ∀ i, HasDerivAt (fun t : ℝ => (((t * ω i t⁻¹ : ℝ)) : ℂ))
      ((infSlope ω i s : ℝ) : ℂ) s⁻¹ := by
    intro i
    have hω' : HasDerivAt (ω i) (deriv (ω i) s) (s⁻¹)⁻¹ := by
      rw [hinv]
      exact (hs i).differentiableAt.hasDerivAt
    have hcomp := HasDerivAt.comp s⁻¹ hω' (hasDerivAt_inv ht₁)
    have hmul : HasDerivAt (fun y : ℝ => y * ω i y⁻¹)
        (1 * ω i (s⁻¹)⁻¹ + s⁻¹ * (deriv (ω i) s * -((s⁻¹) ^ 2)⁻¹)) s⁻¹ :=
      (hasDerivAt_id s⁻¹).mul hcomp
    have hval : 1 * ω i (s⁻¹)⁻¹ + s⁻¹ * (deriv (ω i) s * -((s⁻¹) ^ 2)⁻¹) = infSlope ω i s := by
      rw [hinv, infSlope]
      field_simp
      ring
    exact (hmul.congr_deriv hval).ofReal_comp
  have hroots : (charF A B).map (evalRingHom ((s⁻¹ : ℝ) : ℂ)) =
      ∏ i, (X - C (((s⁻¹ * ω i (s⁻¹)⁻¹ : ℝ)) : ℂ)) := by
    rw [charF_map]
    exact key s⁻¹ ht₁ (by rw [hinv]; exact hsV)
  have hvan : ∀ i, ∀ᶠ v : ℝ in 𝓝 s⁻¹, ev G ((v:ℝ):ℂ) (((v * ω i v⁻¹ : ℝ)) : ℂ) = 0 := by
    intro i
    have hne : ∀ᶠ v : ℝ in 𝓝 s⁻¹, v ≠ 0 := isOpen_ne.mem_nhds ht₁
    have hVv : ∀ᶠ v : ℝ in 𝓝 s⁻¹, v⁻¹ ∈ V :=
      (continuousAt_inv₀ ht₁).preimage_mem_nhds (hVopen.mem_nhds (by rw [hinv]; exact hsV))
    filter_upwards [hne, hVv] with v hv hvV
    apply hG.vanish
    have hk := key v hv hvV
    rw [← charF_map] at hk
    exact ev_root_of_family hk i
  have hGdeg : G.natDegree ≤ (charF A B).natDegree := by
    rw [charF_natDegree]
    exact hG.degree
  have hchain := chain_identity (𝕜 := ℝ) (ι := ι) (F := charF A B) (G := G) (charF_monic A B)
    hGdeg c (z := fun t : ℝ => (t:ℂ)) (ρ := fun i (t : ℝ) => (((t * ω i t⁻¹ : ℝ)) : ℂ))
    (z' := 1) (ρ' := fun i => ((infSlope ω i s : ℝ) : ℂ)) (u := s⁻¹) hz hρ hroots hvan
  rw [one_pow, one_mul] at hchain
  rw [hchain]
  simp only [mul_one]

/-- At infinity the numerator is not zero and its degree is at most that of the denominator. -/
theorem infinity_degree {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G)
    (hQ : slopeDen (charF A B) G ≠ 0) {ω : ι → ℝ → ℝ} (hω : RealFamily B A 0 ω) (c : ℂ)
    (hc : ¬ B.charpoly.IsRoot c) :
    slopeNum (charF A B) G c ≠ 0 ∧
      (slopeNum (charF A B) G c).natDegree ≤ (slopeDen (charF A B) G).natDegree := by
  have hgc : ContinuousAt (fun s : ℝ => ∏ i, (c - ((infSlope ω i s : ℝ) : ℂ))) 0 :=
    tendsto_finsetProd (Finset.univ : Finset ι)
      (f := fun i (s : ℝ) => c - ((infSlope ω i s : ℝ) : ℂ)) (x := 𝓝 (0:ℝ))
      (a := fun i => c - ((infSlope ω i 0 : ℝ) : ℂ))
      (fun i _ => tendsto_const_nhds.sub
        ((Complex.continuous_ofReal.continuousAt.comp (infSlope_continuousAt hω i)).tendsto))
  have hg0 : (fun s : ℝ => ∏ i, (c - ((infSlope ω i s : ℝ) : ℂ))) 0 ≠ 0 := by
    intro h0
    apply hc
    rw [IsRoot.def, charpoly_at_infinity hω, eval_prod]
    simpa using h0
  exact degree_of_infinity hQ hgc hg0 (infinity_identity hG c hω)

end XXZ.Pencil
