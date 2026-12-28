import AnnalsGibbs.ClaudeTBATermE
import AnnalsGibbs.ClaudeTBACloseP
import AnnalsGibbs.ClaudeTBATerm

/-!
The rows of the table for the variation δ_* that is odd in the source (12_endpoints.tex:145-210), from the scalar identities that
the finite chain gives at the extra site.

`TermData` lists these identities for the eigenvalues 𝒯_D(λ; ε, ζ; y) at ζ = z and ζ = -z, where y is the spectral variable (u
in the text), w = x₀ + iπ and λ are the displacements of n temperature pairs.  They are: the relations (3.20)-(3.23) and (4.29)
of the column without the extra site, 𝒯_1 independent of ε and ζ, 𝒯_D = qtm_D at ε = 0, the relation (3.24) with the multiplier
φ(r-(D-1)η-ε)/φ(r-(D-1)η), the relation for 𝒯_{s+1} with the ratio R(r,ε) and the two end weights, the period 2πi at D = 2, and
the degrees of the numerators in e^{±y/2} with coefficients differentiable at ε = 0.

The following is proved for δ_* log 𝒯_D = (δ_*𝒯_D)/𝒯_D at a real x that is not one of finitely many exceptional points.

* In an ordinary row, with q = F_u F_{D+v}/(F_v F_v), the relation (3.21) modulo e² gives δ_*h = q/(1+q) δ_*l (`row_ord`).
* In the terminal row, with X = ε_* F_u/F_v, the closure (4.29) modulo e² gives
  (1 + 2 cosh(γ) X + X²) δ_*h = (2 cosh(γ) X + 2X²) δ_*l - 2 sinh(γ) X (s/2) tanh(s(x₀-x)/2) (`row_last`).
* 𝒥(r) = (s/2) tanh(s(x₀-x)/2) at r = w - u + (v-1)η, u = x + iφ_u (`JJ_end`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus

namespace Term

/-! ### The evaluation point -/

section Point
variable {α : ℝ} {J : ℕ}

theorem coth_exp (w : ℂ) :
    Complex.cosh w / Complex.sinh w = (Complex.exp (2 * w) + 1) / (Complex.exp (2 * w) - 1) := by
  have h : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by rw [← Complex.exp_add]; ring_nf
  have h' : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  have e1 : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 := rfl
  have e2 : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := rfl
  rw [e1, e2, div_div_div_cancel_right₀ two_ne_zero, ← mul_div_mul_left _ _ (Complex.exp_ne_zero w), h]
  congr 1
  · linear_combination h'
  · linear_combination -h'

theorem tanh_exp (x : ℝ) : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  have h : Real.exp x = Real.exp (x/2) * Real.exp (x/2) := by rw [← Real.exp_add]; ring_nf
  have h' : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    ← mul_div_mul_left _ _ (Real.exp_ne_zero (x/2)), h]
  congr 1
  · linear_combination -h'
  · linear_combination h'

/-- e^{2η} is a primitive s-th root of unity for α = p/s in lowest terms. -/
theorem root (h : Complete α J) : IsPrimitiveRoot (Complex.exp (2 * etaP α)) (dimD α J) := by
  obtain ⟨-, p, h1, h2, -⟩ := h.rational
  have hs : dimD α J ≠ 0 := by have := v_pos α J; unfold dimD; omega
  have h3 := Complex.isPrimitiveRoot_exp_of_isCoprime p (dimD α J) hs h2
  have e : (2 * π * Complex.I * ((p:ℂ) / (dimD α J : ℕ))) = 2 * etaP α := by
    have h4 : (α : ℂ) = (p:ℂ) / (dimD α J : ℕ) := by
      have := congrArg (fun t : ℝ => (t:ℂ)) h1
      push_cast at this
      rw [this]; unfold dimD; push_cast; rfl
    unfold etaP
    push_cast
    rw [h4]; ring
  rwa [e] at h3

/-- **The evaluation point** (12_endpoints.tex:197-210).  For the midpoint u = x + iφ_{u_*} of the segment of length s + v and
r = w - u + (v-1)η, w = x₀ + iπ, one has (s/2)(r + (s-1)η) = (s/2)(x₀-x) + iπ((s-1)p + σ/2), so that
𝒥(r) = (s/2) tanh(s(x₀-x)/2). -/
theorem JJ_end (h : Complete α J) {p : ℕ} (hp : dimD α J * α = p) (x₀ x : ℝ) :
    JJ (dimD α J) (etaP α) (x₀ + π * Complex.I - (x + phU α J * Complex.I) + (((row α J).v : ℂ) - 1) * etaP α) =
      ((per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2) : ℝ) : ℂ) := by
  have hv := v_pos α J
  have hs : (0:ℝ) < dimD α J := by exact_mod_cast (show 0 < dimD α J by unfold dimD; omega)
  have hper : per α J = dimD α J := by unfold per dimD; push_cast; rfl
  have hD : (dimD α J : ℝ) = (row α J).u + (row α J).v := by unfold dimD; push_cast; rfl
  have hc : dimD α J * (row α J).A = 1 := by
    have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
    rw [hA, h.rational.1]
    exact mul_one_div_cancel hs.ne'
  have hodd : ∃ m : ℤ, (row α J).σ + 2 * ((dimD α J : ℝ) - 1) * p = 1 + 2 * m := by
    rcases sg_cases α J with hσ | hσ
    · exact ⟨(dimD α J - 1) * p, by rw [hσ]; push_cast; ring⟩
    · exact ⟨(dimD α J - 1) * p - 1, by rw [hσ]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := hodd
  set r : ℂ := x₀ + π * Complex.I - (x + phU α J * Complex.I) + (((row α J).v : ℂ) - 1) * etaP α with hr
  have e1 : 2 * ((dimD α J : ℂ) * (r + ((dimD α J : ℂ) - 1) * etaP α) / 2) =
      ((dimD α J * (x₀ - x) : ℝ) : ℂ) + π * Complex.I + (m : ℂ) * (2 * π * Complex.I) := by
    have e2 : (dimD α J : ℝ) * (π - phU α J + ((row α J).v - 1) * (π * α) + ((dimD α J : ℝ) - 1) * (π * α)) =
        π + m * (2 * π) := by
      unfold phU tU
      linear_combination π * (row α J).σ * hc + π * hm + π * (2 * (dimD α J : ℝ) - 2) * hp - (dimD α J : ℝ) * (π * α) * hD
    have e3 := congrArg (fun t : ℝ => (t:ℂ) * Complex.I) e2
    push_cast at e3
    rw [hr]
    unfold etaP
    push_cast
    linear_combination e3
  have e4 : Complex.exp (2 * ((dimD α J : ℂ) * (r + ((dimD α J : ℂ) - 1) * etaP α) / 2)) =
      -((Real.exp (dimD α J * (x₀ - x)) : ℝ) : ℂ) := by
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.ofReal_exp]
    ring
  unfold JJ
  rw [coth_exp, e4, hper, tanh_exp]
  push_cast
  rw [show (-Complex.exp ((dimD α J : ℂ) * (x₀ - x)) + 1) = -(Complex.exp ((dimD α J : ℂ) * (x₀ - x)) - 1) by ring,
    show (-Complex.exp ((dimD α J : ℂ) * (x₀ - x)) - 1) = -(Complex.exp ((dimD α J : ℂ) * (x₀ - x)) + 1) by ring, neg_div_neg_eq]

end Point

/-! ### The input from the finite chain -/

section Data
variable {n : ℕ}

/-- The denominator ∏_{j=1}^{D-1} φ(w - y - (D-2j)η) of the extra site, w = x₀ + iπ (12_endpoints.tex:58-63). -/
def exD (α x₀ : ℝ) (D : ℕ) (y : ℂ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 (D-1), Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ) - 2 * (j:ℂ)) * etaP α)

/-- 𝒯_D(λ; ε, ζ; y), the quotient of N_D by the denominator of the extra site.  Here N_D is the eigenvalue U_{D-1} divided by the
scalars ∏ Q*_{D-2}(ξ_i - y) of the temperature sites. -/
def calT (α x₀ : ℝ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (D : ℕ) (lam : Fin n → ℂ) (ζ : ℝ) (ε y : ℂ) : ℂ :=
  N D lam ε ζ y / exD α x₀ D y

/-- No factor φ(w - y - mη), m an integer, vanishes at y. -/
def offW (α x₀ : ℝ) (y : ℂ) : Prop := ∀ m : ℤ, Raw.phiH (x₀ + π * Complex.I - y - m * etaP α) ≠ 0

/-- What the passage "The terminal equation" in the proof of (5.24) uses from the finite chain with n temperature pairs and one
extra site of highest weight ε/2 at w = x₀ + iπ.  For λ in the neighbourhood U of 0 the functions T, Tr are the eigenvalues
qtm_D and the reduced ones without the extra site, and N_D(λ; ε, ζ; y) is U_{D-1}(y; ε, ζ)/∏ Q*_{D-2}(ξ_i - y) on the
continuation of the simple line, with the source ζ = ±z.  All relations are needed only for ε near 0. -/
structure TermData (α : ℝ) (J p : ℕ) (z x₀ : ℝ) (n : ℕ) (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ)
    (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) : Prop where
  /-- (3.20)-(3.23) and (4.29) with v = 1 for n temperature pairs, of dimension 2 and centre 0. -/
  base : FusionP α J p z (fun _ : Fin n => 1) (fun _ => 0) U T Tr
  /-- "On this branch put 𝒯_1 = qtm_1", 12_endpoints.tex:57. -/
  first : ∀ lam ∈ U, ∀ ε ζ y, N 1 lam ε ζ y = T 1 lam y
  /-- "At ε = 0 height zero is a one-dimensional quotient, so 𝒯_D = qtm_D, even in z by spin reversal", 12_endpoints.tex:64-65. -/
  even : ∀ lam ∈ U, ∀ ζ, ζ = z ∨ ζ = -z → ∀ D, 2 ≤ D → ∀ y, offW α x₀ y → calT α x₀ N D lam ζ 0 y = T D lam y
  /-- (3.24) with the multiplier φ(r-(D-1)η-ε)/φ(r-(D-1)η), r = w - y, 12_endpoints.tex:183-193. -/
  three : ∀ lam ∈ U, ∀ ζ, ζ = z ∨ ζ = -z → ∀ D : ℕ, 2 ≤ D → ∀ y, offW α x₀ y → ∀ᶠ ε in 𝓝 0,
    calT α x₀ N D lam ζ ε (y - etaP α) * calT α x₀ N 2 lam ζ ε (y + ((D:ℂ) - 1) * etaP α) =
      calT α x₀ N (D+1) lam ζ ε y * calT α x₀ N 1 lam ζ ε (y + ((D:ℂ) - 2) * etaP α) +
        mulR (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α) ε * calT α x₀ N (D-1) lam ζ ε (y - 2 * etaP α) *
          calT α x₀ N 1 lam ζ ε (y + D * etaP α)
  /-- The relation for 𝒯_{s+1} with the ratio R(r,ε) = φ(r+(s-1)η-ε)/φ(r+(s-1)η), the sign ε_* = (-1)^{pn} and the end weights
  e^{-γ} and e^{γ} F(r-ε)/F(r), γ = sζ/2, 12_endpoints.tex:146-171. -/
  last : ∀ lam ∈ U, ∀ ζ, ζ = z ∨ ζ = -z → ∀ y, offW α x₀ y → ∀ᶠ ε in 𝓝 0,
    calT α x₀ N (dimD α J + 1) lam ζ ε y =
      mulR (x₀ + π * Complex.I - y + ((dimD α J : ℂ) - 1) * etaP α) ε * calT α x₀ N (dimD α J - 1) lam ζ ε y +
        epsS α p (fun _ : Fin n => 1) * endW (dimD α J) (etaP α) ((dimD α J * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I - y) ε *
          T 1 lam (y + dimD α J * etaP α)
  /-- "The extra sign under 2πi translation cancels against the denominator at D = 2", 12_endpoints.tex:195-196. -/
  period : ∀ lam ∈ U, ∀ ζ, ζ = z ∨ ζ = -z → ∀ y, offW α x₀ y → ∀ᶠ ε in 𝓝 0,
    calT α x₀ N 2 lam ζ ε (y + 2 * π * Complex.I) = calT α x₀ N 2 lam ζ ε y
  /-- Each of the 2n temperature sites and each of the D - 1 factors at the extra site has degree at most one in e^{±y/2}, and the
  coefficients are differentiable at ε = 0 on the simple line, 12_endpoints.tex:38-43, 55-63 and 213-215. -/
  degree : ∀ lam ∈ U, ∀ ζ, ζ = z ∨ ζ = -z → ∀ D : ℕ, 2 ≤ D → ∃ C : ℤ → ℂ → ℂ, (∀ m, DifferentiableAt ℂ (C m) 0) ∧
    ∀ᶠ ε in 𝓝 0, ∀ y, N D lam ε ζ y =
      ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), C m ε * Complex.exp (m * y / 2)

/-- δ_* log 𝒯_2 at the spectral parameter 0. -/
def dlogT (α x₀ z : ℝ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) : ℂ :=
  logDeriv (fun ε => calT α x₀ N 2 lam z ε 0) 0 - logDeriv (fun ε => calT α x₀ N 2 lam (-z) ε 0) 0

theorem exD_one (α x₀ : ℝ) (y : ℂ) : exD α x₀ 1 y = 1 := by unfold exD; simp

theorem offW.shift {α x₀ : ℝ} {y : ℂ} (h : offW α x₀ y) (m : ℤ) : offW α x₀ (y + m * etaP α) := fun m' => by
  have := h (m + m')
  rwa [show x₀ + π * Complex.I - y - ((m + m' : ℤ) : ℂ) * etaP α = x₀ + π * Complex.I - (y + m * etaP α) - m' * etaP α by
    push_cast; ring] at this

theorem offW.exD_ne {α x₀ : ℝ} {y : ℂ} (h : offW α x₀ y) (D : ℕ) : exD α x₀ D y ≠ 0 := by
  unfold exD
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  have := h (D - 2 * j)
  push_cast at this
  exact this

/-- A point whose real part is not x₀ is not exceptional. -/
theorem offW.of_re {α x₀ : ℝ} {y : ℂ} (h : y.re ≠ x₀) : offW α x₀ y := fun m h0 => by
  obtain ⟨-, h1, -⟩ := phiH_zero h0
  refine h ?_
  have : (x₀ + π * Complex.I - y - m * etaP α : ℂ).re = x₀ - y.re := by simp [etaP]
  rw [this] at h1
  linarith

theorem offW.period {α x₀ : ℝ} {y : ℂ} (h : offW α x₀ y) : offW α x₀ (y + 2 * π * Complex.I) := fun m h0 => by
  refine h m ?_
  have h1 := phiH_per (x₀ + π * Complex.I - (y + 2 * π * Complex.I) - m * etaP α)
  rw [h0, neg_zero, show x₀ + π * Complex.I - (y + 2 * π * Complex.I) - m * etaP α + 2 * π * Complex.I =
    x₀ + π * Complex.I - y - m * etaP α by ring] at h1
  exact h1

/-- The variation of the numerator. -/
def dNum (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (z : ℝ) (lam : Fin n → ℂ) (D : ℕ) (y : ℂ) : ℂ :=
  deriv (fun ε => N D lam ε z y) 0 - deriv (fun ε => N D lam ε (-z) y) 0

/-- δ_*𝒯_D(λ; y). -/
def oddT (α x₀ z : ℝ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) (D : ℕ) (y : ℂ) : ℂ :=
  odd (fun D ε y => calT α x₀ N D lam z ε y) (fun D ε y => calT α x₀ N D lam (-z) ε y) D y

/-- δ_* log 𝒯_D(λ; y) = δ_*𝒯_D/𝒯_D. -/
def gT (α x₀ z : ℝ) (T : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) (D : ℕ) (y : ℂ) : ℂ :=
  oddT α x₀ z N lam D y / T D lam y

theorem oddT_eq (α x₀ z : ℝ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) (D : ℕ) (y : ℂ) :
    oddT α x₀ z N lam D y = dNum N z lam D y / exD α x₀ D y := by
  unfold oddT odd dNum calT
  rw [deriv_div_const, deriv_div_const, sub_div]

/-- A real x that is not x₀ and at which no 𝒯_1 vanishes. -/
def Gen (x₀ : ℝ) (lam : Fin n → ℂ) (x : ℝ) : Prop := x ≠ x₀ ∧ ∀ ν, x ≠ (lam ν).re / 2 ∧ x ≠ -((lam ν).re / 2)

theorem Gen.dense (x₀ : ℝ) (lam : Fin n → ℂ) : Dense {x | Gen x₀ lam x} := by
  have h : ({x | Gen x₀ lam x}ᶜ : Set ℝ) ⊆
      ({x₀} : Set ℝ) ∪ (Set.range (fun ν => (lam ν).re / 2) ∪ Set.range fun ν => -((lam ν).re / 2)) := by
    intro x hx
    by_contra h1
    simp only [mem_union, mem_singleton_iff, mem_range, not_or, not_exists] at h1
    exact hx ⟨h1.1, fun ν => ⟨fun h2 => h1.2.1 ν h2.symm, fun h2 => h1.2.2 ν h2.symm⟩⟩
  have h2 : ({x | Gen x₀ lam x}ᶜ : Set ℝ).Finite :=
    ((finite_singleton x₀).union ((finite_range _).union (finite_range _))).subset h
  have h3 : Dense ((univ : Set ℝ) \ {x | Gen x₀ lam x}ᶜ) := dense_univ.sdiff_finite h2
  rwa [← compl_eq_univ_sdiff, compl_compl] at h3

/-! ### The phases of the table -/

/-- On the line Re y = x the function f depends on the phase modulo 2π. -/
def Phase (x : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ (θ θ' : ℝ) (m : ℤ), θ = θ' + 2 * π * m → f (x + θ * Complex.I) = f (x + θ' * Complex.I)

namespace Phase
variable {α : ℝ} {j : ℕ} {x : ℝ} {f g : ℂ → ℂ}

/-- φ_u ± va ≡ φ_D ± σπc. -/
theorem pair_c (hf : Phase x f) (hg : Phase x g) :
    f (x + phU α j * Complex.I + (row α j).v * etaP α) * g (x + phU α j * Complex.I - (row α j).v * etaP α) +
        g (x + phU α j * Complex.I + (row α j).v * etaP α) * f (x + phU α j * Complex.I - (row α j).v * etaP α) =
      f (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
          g (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
        g (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
          f (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) := by
  obtain ⟨⟨⟨m, a1⟩, a2⟩, -⟩ := phase_shift α j
  have b1 : (x:ℂ) + phU α j * Complex.I + (row α j).v * etaP α = x + (phU α j + (row α j).v * (π * α) : ℝ) * Complex.I := by
    unfold etaP; push_cast; ring
  have b2 : (x:ℂ) + phU α j * Complex.I - (row α j).v * etaP α = x + (phU α j - (row α j).v * (π * α) : ℝ) * Complex.I := by
    unfold etaP; push_cast; ring
  have c1 : (x:ℂ) + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I =
      x + (phD α j + π * (row α j).c : ℝ) * Complex.I := by push_cast; ring
  have c2 : (x:ℂ) - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I =
      x + (phD α j - π * (row α j).c : ℝ) * Complex.I := by push_cast; ring
  rw [b1, b2, c1, c2, ← hf _ _ m a1, ← hg _ _ m a1, ← a2]
  rcases sg_cases α j with hσ | hσ
  · rw [hσ, one_mul]
  · rw [hσ, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]; ring

/-- φ_u ± Da ≡ φ_v ∓ σπd. -/
theorem pair_d (hf : Phase x f) (hg : Phase x g) :
    f (x + phU α j * Complex.I + dimD α j * etaP α) * g (x + phU α j * Complex.I - dimD α j * etaP α) +
        g (x + phU α j * Complex.I + dimD α j * etaP α) * f (x + phU α j * Complex.I - dimD α j * etaP α) =
      f (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          g (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        g (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          f (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) := by
  obtain ⟨-, ⟨⟨m, a1⟩, ⟨m', a2⟩⟩, -⟩ := phase_shift α j
  have b1 : (x:ℂ) + phU α j * Complex.I + dimD α j * etaP α = x + (phU α j + dimD α j * (π * α) : ℝ) * Complex.I := by
    unfold etaP; push_cast; ring
  have b2 : (x:ℂ) + phU α j * Complex.I - dimD α j * etaP α = x + (phU α j - dimD α j * (π * α) : ℝ) * Complex.I := by
    unfold etaP; push_cast; ring
  have c1 : (x:ℂ) + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I =
      x + (phV α j + π * (row α j).d : ℝ) * Complex.I := by push_cast; ring
  have c2 : (x:ℂ) - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I =
      x + (phV α j - π * (row α j).d : ℝ) * Complex.I := by push_cast; ring
  rw [b1, b2, c1, c2, ← hf _ _ m a1, ← hg _ _ m a1, ← hf _ _ m' a2, ← hg _ _ m' a2]
  rcases sg_cases α j with hσ | hσ
  · rw [hσ, one_mul]; ring
  · rw [hσ, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- φ_u ≡ φ_{D+v} = φ_D + φ_v - π. -/
theorem next (hf : Phase x f) : f (x + phU α j * Complex.I) = f (x + (phD α j + phV α j - π : ℝ) * Complex.I) := by
  obtain ⟨-, ⟨n, hn⟩, -⟩ := phases_int α j
  exact (hf _ _ (n - 1) (by unfold phD; push_cast; linear_combination 2 * hn)).symm

/-- In the terminal row φ_u + sa ≡ φ_v. -/
theorem last (hd : (row α j).d = 0) (hf : Phase x f) :
    f (x + phU α j * Complex.I + dimD α j * etaP α) = f (x + phV α j * Complex.I) := by
  obtain ⟨-, ⟨⟨m, a1⟩, -⟩, -⟩ := phase_shift α j
  rw [hd, mul_zero, mul_zero, sub_zero] at a1
  rw [hf _ _ m a1]
  congr 1; unfold etaP; push_cast; ring

end Phase

/-! ### The two relations as identities for logarithmic variations -/

theorem ord_alg {A A' B B' C E a a' b b' c e : ℂ} (hA : A ≠ 0) (hA' : A' ≠ 0) (hB : B ≠ 0) (hB' : B' ≠ 0) (hC : C ≠ 0)
    (hE : E ≠ 0) (h1 : A * A' = E * C + B * B') (h2 : a * A' + A * a' = e * C + E * c + (b * B' + B * b')) :
    (a / A + a' / A' - (b / B + b' / B')) * (1 + C * E / (B * B')) = C * E / (B * B') * (c / C + e / E - (b / B + b' / B')) := by
  have k1 : a / A + a' / A' = (a * A' + A * a') / (A * A') := by field_simp
  have k2 : 1 + C * E / (B * B') = A * A' / (B * B') := by rw [h1]; field_simp; ring
  have k3 : C * E / (B * B') * (c / C + e / E) = (e * C + E * c) / (B * B') := by field_simp; ring
  have k4 : b / B + b' / B' = (b * B' + B * b') / (B * B') := by field_simp
  have k5 : C * E / (B * B') = A * A' / (B * B') - 1 := by rw [← k2]; ring
  rw [mul_sub, k3, sub_mul, k2, k1, k5, k4, h2]
  field_simp
  ring

theorem last_alg {A A' B C a a' b c ε κ t τ : ℂ} (hA : A ≠ 0) (hA' : A' ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hε : ε ^ 2 = 1)
    (h1 : A * A' = C ^ 2 + 2 * ε * κ * C * B + B ^ 2)
    (h2 : a * A' + A * a' = 2 * c * C + 2 * ε * κ * (b * C + B * c) - 2 * ε * t * τ * B * C + 2 * b * B) :
    (1 + 2 * κ * (ε * (C / B)) + (ε * (C / B)) ^ 2) * (a / A + a' / A' - (b / B + b / B)) =
      (2 * κ * (ε * (C / B)) + 2 * (ε * (C / B)) ^ 2) * (c / C - b / B) - 2 * t * (ε * (C / B)) * τ := by
  have k1 : a / A + a' / A' = (a * A' + A * a') / (A * A') := by field_simp
  have k2 : 1 + 2 * κ * (ε * (C / B)) + (ε * (C / B)) ^ 2 = A * A' / B ^ 2 := by
    rw [h1]; field_simp; linear_combination C ^ 2 * hε
  have k3 : A * A' / B ^ 2 * ((a * A' + A * a') / (A * A')) = (a * A' + A * a') / B ^ 2 := by field_simp
  rw [k2, mul_sub, k1, k3, h2, h1]
  field_simp
  linear_combination (-2 * C * (c * B - C * b)) * hε

theorem epsS_sq' {α : ℝ} {p : ℕ} {ι : Type*} [Fintype ι] {k : ι → ℕ} : epsS α p k ^ 2 = 1 := by
  unfold epsS
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

namespace TermData
variable {α : ℝ} {J p : ℕ} {z x₀ : ℝ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ} (H : TermData α J p z x₀ n U T Tr N) {lam : Fin n → ℂ} (hl : lam ∈ U)
include H hl

/-- The identities of `TermData` in the form of `Branch`. -/
theorem branch {ζ : ℝ} (hζ : ζ = z ∨ ζ = -z) : Branch (dimD α J) (etaP α) ((dimD α J * ζ / 2 : ℝ) : ℂ) (x₀ + π * Complex.I)
    (epsS α p (fun _ : Fin n => 1)) (fun D => T D lam) (fun D ε y => calT α x₀ N D lam ζ ε y) {y | offW α x₀ y} where
  shift y hy m := offW.shift hy m
  good y hy := by
    have := hy 0
    rwa [Int.cast_zero, zero_mul, sub_zero] at this
  diff D hD y hy := by
    have h1 : DifferentiableAt ℂ (fun ε => N D lam ε ζ y) 0 := by
      rcases Nat.eq_or_lt_of_le hD with h | h
      · rw [← h]
        simp only [H.first lam hl]
        exact differentiableAt_const _
      · obtain ⟨C, h2, h3⟩ := H.degree lam hl ζ hζ D h
        have h4 : (fun ε => N D lam ε ζ y) =ᶠ[𝓝 0] fun ε =>
            ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), C m ε * Complex.exp (m * y / 2) :=
          h3.mono fun ε h => h y
        refine DifferentiableAt.congr_of_eventuallyEq ?_ h4
        exact DifferentiableAt.fun_sum fun m _ => (h2 m).mul_const _
    exact h1.div_const _
  zero D hD y hy := by
    rcases Nat.eq_or_lt_of_le hD with h | h
    · rw [← h]
      change N 1 lam 0 ζ y / exD α x₀ 1 y = T 1 lam y
      rw [H.first lam hl, exD_one, div_one]
    · exact H.even lam hl ζ hζ D h y hy
  first y _ ε := by
    change N 1 lam ε ζ y / exD α x₀ 1 y = T 1 lam y
    rw [H.first lam hl, exD_one, div_one]
  three D hD y hy := H.three lam hl ζ hζ D hD y hy
  last y hy := H.last lam hl ζ hζ y hy

theorem branchP : Branch (dimD α J) (etaP α) ((dimD α J * z / 2 : ℝ) : ℂ) (x₀ + π * Complex.I)
    (epsS α p (fun _ : Fin n => 1)) (fun D => T D lam) (fun D ε y => calT α x₀ N D lam z ε y) {y | offW α x₀ y} :=
  H.branch hl (Or.inl rfl)

theorem branchQ : Branch (dimD α J) (etaP α) (-((dimD α J * z / 2 : ℝ) : ℂ)) (x₀ + π * Complex.I)
    (epsS α p (fun _ : Fin n => 1)) (fun D => T D lam) (fun D ε y => calT α x₀ N D lam (-z) ε y) {y | offW α x₀ y} := by
  have h := H.branch hl (Or.inr rfl)
  rwa [show ((dimD α J * -z / 2 : ℝ) : ℂ) = -((dimD α J * z / 2 : ℝ) : ℂ) by push_cast; ring] at h

/-- δ_*𝒯_1 = 0. -/
theorem odd_one (y : ℂ) : oddT α x₀ z N lam 1 y = 0 := by
  rw [oddT_eq, exD_one, div_one]
  unfold dNum
  simp only [H.first lam hl, deriv_const, sub_self]

theorem g_one (y : ℂ) : gT α x₀ z T N lam 1 y = 0 := by unfold gT; rw [H.odd_one hl, zero_div]

/-- At points with a generic real part 𝒯_1 does not vanish. -/
theorem T1_ne {x : ℝ} (hx : Gen x₀ lam x) {y : ℂ} (hy : y.re = x) : T 1 lam y ≠ 0 := by
  rw [H.base.first lam hl]
  unfold remS
  refine Finset.prod_ne_zero_iff.2 fun ν _ => ?_
  have hd : dimD α 1 = 2 := (thermal_row α).1
  have hφ : phD α 1 = 0 := (thermal_row α).2
  unfold Column.rem Column.two
  rw [hd, hφ, show 2 - 1 = 1 from rfl, Column.Qs_one, Column.Qs_one]
  refine mul_ne_zero (fun h0 => ?_) fun h0 => ?_
  · obtain ⟨-, h1, -⟩ := phiH_zero h0
    refine (hx.2 ν).1 ?_
    simp [etaP] at h1
    linarith
  · obtain ⟨-, h1, -⟩ := phiH_zero h0
    refine (hx.2 ν).2 ?_
    simp [etaP] at h1
    linarith

theorem orbit_ne {x : ℝ} (hx : Gen x₀ lam x) {y : ℂ} (hy : y.re = x) (m : ℤ) : T 1 lam (y + m * etaP α) ≠ 0 :=
  H.T1_ne hl hx (by simp [etaP, hy])

/-- "Periodicity propagates" (12_endpoints.tex:196): δ_*𝒯_D has the period 2πi for every D. -/
theorem odd_period {x : ℝ} (hx : Gen x₀ lam x) : ∀ D, 1 ≤ D → ∀ y : ℂ, y.re = x →
    oddT α x₀ z N lam D (y + 2 * π * Complex.I) = oddT α x₀ z N lam D y := by
  have hP := H.branchP hl
  have hQ := H.branchQ hl
  have hT : ∀ D, 1 ≤ D → ∀ y, T D lam (y + 2 * π * Complex.I) = T D lam y := fun D hD y => H.base.period_all hl hD y
  have two : ∀ y : ℂ, y.re = x → oddT α x₀ z N lam 2 (y + 2 * π * Complex.I) = oddT α x₀ z N lam 2 y := fun y hy => by
    have hw : offW α x₀ y := offW.of_re (by rw [hy]; exact hx.1)
    unfold oddT odd
    rw [EventuallyEq.deriv_eq (H.period lam hl z (Or.inl rfl) y hw),
      EventuallyEq.deriv_eq (H.period lam hl (-z) (Or.inr rfl) y hw)]
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD y hy
    rcases Nat.lt_or_ge D 3 with h3 | h3
    · interval_cases D
      · rw [H.odd_one hl, H.odd_one hl]
      · exact two y hy
    · obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
      have hw : offW α x₀ y := offW.of_re (by rw [hy]; exact hx.1)
      have h1 : oddT α x₀ z N lam E (y - etaP α) * T 2 lam (y + ((E:ℂ) - 1) * etaP α) +
          T E lam (y - etaP α) * oddT α x₀ z N lam 2 (y + ((E:ℂ) - 1) * etaP α) =
          oddT α x₀ z N lam (E+1) y * T 1 lam (y + ((E:ℂ) - 2) * etaP α) +
            oddT α x₀ z N lam (E-1) (y - 2 * etaP α) * T 1 lam (y + E * etaP α) :=
        Branch.odd_three hP hQ (D := E) (by omega) hw
      have h2 : oddT α x₀ z N lam E (y + 2 * π * Complex.I - etaP α) * T 2 lam (y + 2 * π * Complex.I + ((E:ℂ) - 1) * etaP α) +
          T E lam (y + 2 * π * Complex.I - etaP α) * oddT α x₀ z N lam 2 (y + 2 * π * Complex.I + ((E:ℂ) - 1) * etaP α) =
          oddT α x₀ z N lam (E+1) (y + 2 * π * Complex.I) * T 1 lam (y + 2 * π * Complex.I + ((E:ℂ) - 2) * etaP α) +
            oddT α x₀ z N lam (E-1) (y + 2 * π * Complex.I - 2 * etaP α) * T 1 lam (y + 2 * π * Complex.I + E * etaP α) :=
        Branch.odd_three hP hQ (D := E) (by omega) hw.period
      have r : ∀ c : ℂ, c.re = 0 → (y + c).re = x := fun c hc => by rw [Complex.add_re, hy, hc, add_zero]
      have rη : ∀ a : ℂ, a.im = 0 → (a * etaP α).re = 0 := fun a ha => by simp [etaP, ha]
      rw [show y + 2 * π * Complex.I - etaP α = y - etaP α + 2 * π * Complex.I by ring,
        show y + 2 * π * Complex.I + ((E:ℂ) - 1) * etaP α = y + ((E:ℂ) - 1) * etaP α + 2 * π * Complex.I by ring,
        show y + 2 * π * Complex.I + ((E:ℂ) - 2) * etaP α = y + ((E:ℂ) - 2) * etaP α + 2 * π * Complex.I by ring,
        show y + 2 * π * Complex.I - 2 * etaP α = y - 2 * etaP α + 2 * π * Complex.I by ring,
        show y + 2 * π * Complex.I + E * etaP α = y + E * etaP α + 2 * π * Complex.I by ring,
        hT 2 (by omega), hT E (by omega), hT 1 le_rfl, hT 1 le_rfl,
        ih E (by omega) (by omega) _ (by have := r (-etaP α) (by simp [etaP]); rwa [← sub_eq_add_neg] at this),
        two _ (r _ (rη _ (by simp))),
        ih (E-1) (by omega) (by omega) _ (by
          have := r (-(2 * etaP α)) (by simp [etaP]); rwa [← sub_eq_add_neg] at this)] at h2
      have h3 : T 1 lam (y + ((E:ℂ) - 2) * etaP α) ≠ 0 := by
        have := H.orbit_ne hl hx hy (E - 2)
        push_cast at this
        exact this
      refine mul_right_cancel₀ h3 ?_
      linear_combination h1 - h2

theorem odd_period_int {x : ℝ} (hx : Gen x₀ lam x) {D : ℕ} (hD : 1 ≤ D) (m : ℤ) {y : ℂ} (hy : y.re = x) :
    oddT α x₀ z N lam D (y + 2 * π * m * Complex.I) = oddT α x₀ z N lam D y := by
  have h1 : ∀ m : ℕ, ∀ y : ℂ, y.re = x → oddT α x₀ z N lam D (y + 2 * π * m * Complex.I) = oddT α x₀ z N lam D y := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      rw [show y + 2 * π * ((m+1 : ℕ) : ℂ) * Complex.I = y + 2 * π * m * Complex.I + 2 * π * Complex.I by push_cast; ring,
        H.odd_period hl hx D hD _ (by simp [hy]), ih y hy]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact h1 k y hy
  · have h2 := h1 k (y + 2 * π * ((-k : ℤ) : ℂ) * Complex.I) (by simp [hy])
    rw [← h2, show y + 2 * π * ((-k : ℤ) : ℂ) * Complex.I + 2 * π * k * Complex.I = y by push_cast; ring]

/-- δ_*𝒯_D depends on the phase modulo 2π. -/
theorem odd_phase {x : ℝ} (hx : Gen x₀ lam x) {D : ℕ} (hD : 1 ≤ D) : Phase x (oddT α x₀ z N lam D) := fun θ θ' m h => by
  have e : (x:ℂ) + θ * Complex.I = x + θ' * Complex.I + 2 * π * m * Complex.I := by rw [h]; push_cast; ring
  rw [e]
  exact H.odd_period_int hl hx hD m (by simp)

theorem T_phase (x : ℝ) {D : ℕ} (hD : 1 ≤ D) : Phase x (T D lam) := fun _ _ m h => H.base.phase hl hD m h x

/-- The variation of (3.21) at row j with the phases of the table. -/
theorem odd_row {x : ℝ} (hx : Gen x₀ lam x) {j : ℕ} (hj : 1 ≤ j) :
    oddT α x₀ z N lam (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        T (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
      T (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        oddT α x₀ z N lam (dimD α j) (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) =
      oddT α x₀ z N lam (dimD α j + (row α j).v) (x + (phD α j + phV α j - π : ℝ) * Complex.I) *
          T (row α j).u lam (x + phU α j * Complex.I) +
        T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) *
          oddT α x₀ z N lam (row α j).u (x + phU α j * Complex.I) +
      (oddT α x₀ z N lam (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          oddT α x₀ z N lam (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  have hy : ((x:ℂ) + phU α j * Complex.I).re = x := by simp
  have h1 := (Branch.odd_plucker (H.branchP hl) (H.branchQ hl) (offW.of_re (α := α) (x₀ := x₀) (by rw [hy]; exact hx.1))
    (H.orbit_ne hl hx hy) hv (show (row α j).v < dimD α j by omega)).2
  rw [show dimD α j - (row α j).v = (row α j).u by omega] at h1
  have s1 := Phase.pair_c (α := α) (j := j) (H.odd_phase hl hx (D := dimD α j) (by omega))
    (H.T_phase hl x (D := dimD α j) (by omega))
  have s2 := Phase.pair_d (α := α) (j := j) (H.odd_phase hl hx hv) (H.T_phase hl x hv)
  have s3 := Phase.next (α := α) (j := j) (H.odd_phase hl hx (D := dimD α j + (row α j).v) (by omega))
  have s4 := Phase.next (α := α) (j := j) (H.T_phase hl x (D := dimD α j + (row α j).v) (by omega))
  rw [← s1, ← s2, ← s3, ← s4]
  exact h1

/-- **An ordinary row** (12_endpoints.tex:193-196, 217-222): with q = F_u F_{D+v}/(F_v F_v) = e^{l_j} the variations of the
logarithms of the quotients for e^{h_j} and e^{l_j} satisfy (1 + q) δ_*h_j = q δ_*l_j. -/
theorem row_ord {x : ℝ} (hx : Gen x₀ lam x) {j : ℕ} (hj : 1 ≤ j)
    (a1 : T (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) ≠ 0)
    (a2 : T (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) ≠ 0)
    (b1 : T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (b2 : T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (c1 : T (row α j).u lam (x + phU α j * Complex.I) ≠ 0)
    (e1 : T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) ≠ 0) :
    (gT α x₀ z T N lam (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
        gT α x₀ z T N lam (dimD α j) (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) -
      (gT α x₀ z T N lam (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        gT α x₀ z T N lam (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))) *
      (1 + T (row α j).u lam (x + phU α j * Complex.I) *
        T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) /
        (T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))) =
    T (row α j).u lam (x + phU α j * Complex.I) *
        T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) /
        (T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) *
      (gT α x₀ z T N lam (row α j).u (x + phU α j * Complex.I) +
        gT α x₀ z T N lam (dimD α j + (row α j).v) (x + (phD α j + phV α j - π : ℝ) * Complex.I) -
        (gT α x₀ z T N lam (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
          gT α x₀ z T N lam (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))) := by
  unfold gT
  exact ord_alg a1 a2 b1 b2 c1 e1 ((H.base.T_row hl hj x).trans (by ring)) (H.odd_row hl hx hj)

/-- The variation of (4.29) in the terminal row, with the evaluation point of 𝒥. -/
theorem odd_last (hC : Complete α J) (hp : dimD α J * α = p) {x : ℝ} (hx : Gen x₀ lam x) :
    oddT α x₀ z N lam (dimD α J + (row α J).v) (x + phU α J * Complex.I) =
      oddT α x₀ z N lam (row α J).u (x + phU α J * Complex.I) +
        2 * epsS α p (fun _ : Fin n => 1) * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) *
          oddT α x₀ z N lam (row α J).v (x + phV α J * Complex.I) -
        2 * epsS α p (fun _ : Fin n => 1) * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) *
          ((per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2) : ℝ) : ℂ) * T (row α J).v lam (x + phV α J * Complex.I) := by
  have hv := v_pos α J
  have hu := u_pos α J hC.one_le
  have hD : dimD α J = (row α J).u + (row α J).v := rfl
  have hy : ((x:ℂ) + phU α J * Complex.I).re = x := by simp
  have hs : 2 * (dimD α J : ℂ) * etaP α = 2 * π * (p:ℤ) * Complex.I := by
    have : ((dimD α J : ℝ) : ℂ) * (α : ℂ) = ((p:ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hp]
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at this
    unfold etaP
    push_cast
    linear_combination (2 * π * Complex.I) * this
  have p3 : ∀ m : ℕ, ∀ y : ℂ, offW α x₀ y → oddT α x₀ z N lam 2 (y + 2 * π * m * Complex.I) = oddT α x₀ z N lam 2 y ∧
      offW α x₀ (y + 2 * π * m * Complex.I) := by
    intro m
    induction m with
    | zero => intro y hw; simpa using hw
    | succ m ih =>
      intro y hw
      obtain ⟨i1, i2⟩ := ih y hw
      rw [show y + 2 * π * ((m+1 : ℕ) : ℂ) * Complex.I = y + 2 * π * m * Complex.I + 2 * π * Complex.I by push_cast; ring]
      refine ⟨?_, i2.period⟩
      rw [← i1]
      unfold oddT odd
      rw [EventuallyEq.deriv_eq (H.period lam hl z (Or.inl rfl) _ i2),
        EventuallyEq.deriv_eq (H.period lam hl (-z) (Or.inr rfl) _ i2)]
  have h1 := (Branch.odd_closure (H.branchP hl) (H.branchQ hl) (show 2 ≤ dimD α J by omega) (root hC)
    (offW.of_re (α := α) (x₀ := x₀) (by rw [hy]; exact hx.1)) (H.orbit_ne hl hx hy)
    (fun y _ => by rw [hs]; exact H.base.period_int hl le_rfl _ y)
    (fun y _ => by rw [hs]; exact H.base.period_int hl one_le_two _ y)
    (fun y hw => by rw [hs]; exact (p3 p y hw).1) hv (show (row α J).v < dimD α J by omega)).2
  rw [show dimD α J - (row α J).v = (row α J).u by omega, JJ_end hC hp] at h1
  change oddT α x₀ z N lam _ _ = oddT α x₀ z N lam _ _ + _ * oddT α x₀ z N lam _ _ - _ at h1
  have s1 := Phase.last (α := α) hC.d_last (H.odd_phase (z := z) hl hx hv)
  have s2 := Phase.last (α := α) hC.d_last (H.T_phase hl x hv)
  rw [s1, s2] at h1
  exact h1

/-- **The terminal row** (12_endpoints.tex:197-228): with X = ε_* F_u/F_v = e^{l_{J_*}} and γ = sz/2,
(1 + 2 cosh(γ) X + X²) δ_*h = (2 cosh(γ) X + 2X²) δ_*l - 2 sinh(γ) X (s/2) tanh(s(x₀-x)/2). -/
theorem row_last (hC : Complete α J) (hp : dimD α J * α = p) {x : ℝ} (hx : Gen x₀ lam x)
    (a1 : T (dimD α J) lam (x + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) ≠ 0)
    (a2 : T (dimD α J) lam (x - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) ≠ 0)
    (b1 : T (row α J).v lam (x + phV α J * Complex.I) ≠ 0) (c1 : T (row α J).u lam (x + phU α J * Complex.I) ≠ 0) {X : ℂ}
    (hX : X = epsS α p (fun _ : Fin n => 1) *
      (T (row α J).u lam (x + phU α J * Complex.I) / T (row α J).v lam (x + phV α J * Complex.I))) :
    (1 + 2 * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) * X + X ^ 2) *
      (gT α x₀ z T N lam (dimD α J) (x + (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) +
        gT α x₀ z T N lam (dimD α J) (x - (π * (row α J).c : ℝ) * Complex.I + phD α J * Complex.I) -
        (gT α x₀ z T N lam (row α J).v (x + phV α J * Complex.I) + gT α x₀ z T N lam (row α J).v (x + phV α J * Complex.I))) =
      (2 * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) * X + 2 * X ^ 2) *
        (gT α x₀ z T N lam (row α J).u (x + phU α J * Complex.I) - gT α x₀ z T N lam (row α J).v (x + phV α J * Complex.I)) -
      2 * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) * X * ((per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2) : ℝ) : ℂ) := by
  have h1 := H.base.T_last hC.isLen hp hl x
  have h2 := H.odd_row (z := z) hl hx hC.one_le
  have h3 := H.odd_last hl hC hp hx
  have h4 := H.base.closure hp hl (v_pos α J) (show (row α J).v < dimD α J by
    have := u_pos α J hC.one_le; unfold dimD; omega) (x + phU α J * Complex.I)
  rw [show dimD α J - (row α J).v = (row α J).u by unfold dimD; omega, H.base.shift_last hC.d_last hl] at h4
  rw [Phase.next (α := α) (H.odd_phase (z := z) hl hx (D := dimD α J + (row α J).v) (by have := v_pos α J; omega))] at h3
  rw [Phase.next (α := α) (H.T_phase hl x (D := dimD α J + (row α J).v) (by have := v_pos α J; omega))] at h4
  rw [h3, h4, hC.d_last, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at h2
  rw [Complex.ofReal_cosh] at h1 h2
  rw [hX]
  unfold gT
  exact last_alg a1 a2 b1 c1 epsS_sq' h1 (h2.trans (by ring))

end TermData
end Data

#print axioms JJ_end
#print axioms TermData.odd_period
#print axioms TermData.row_ord
#print axioms TermData.row_last
end Term
end XXZ.AnnalsGibbs.TBA.Plane
end
