import AnnalsGibbs.GibbsWeight

/-! Conditioning on the number of down spins. The same particle number
operator is used for both boundary conditions. SemiconjBy.exp_right and
NormedSpace.algebraMap_exp_comm are from mathlib4 v4.36.0 (Apache 2.0).
The project supplies Bethe.numberDown, density and density_trace. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

open Inversion.Reorder WithLp
variable {m : ℕ} {I : Type} [Fintype I] {x : I → Inversion.Reorder.State n}
  {e : I → ℝ} {K : Physical n}

def sector (n m : ℕ) : Physical n :=
  diagonal fun b => if Bethe.numberDown b = m then 1 else 0

theorem sector_star (n m : ℕ) : (sector n m)ᴴ = sector n m := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sector]
  simp [sector, h, Ne.symm h]

theorem sector_sq (n m : ℕ) : sector n m * sector n m = sector n m := by
  ext i j
  simp only [sector, diagonal_mul_diagonal, diagonal_apply]
  split_ifs <;> simp

def mass (m : ℕ) (K : Physical n) : ℝ :=
  (sector n m * state K * (sector n m)ᴴ).trace.re

def boltzmann (e : I → ℝ) (i : I) := Real.exp (e i) / ∑ j, Real.exp (e j)

theorem boltzmann_nonneg (e : I → ℝ) (i : I) : 0 ≤ boltzmann e i :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_weight_pos [Nonempty I] (e : I → ℝ) : 0 < ∑ i, Real.exp (e i) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem sum_boltzmann [Nonempty I] (e : I → ℝ) : ∑ i, boltzmann e i = 1 := by
  unfold boltzmann
  rw [← Finset.sum_div, div_self (sum_weight_pos e).ne']

def ket (v : Inversion.Reorder.State n) : Physical n :=
  vecMulVec (ofLp v) (star (ofLp v))

theorem exp_ket {v : Inversion.Reorder.State n} {a : ℝ}
    (hv : K *ᵥ ofLp v = (a:ℂ) • ofLp v) :
    NormedSpace.exp K * ket v = (Real.exp a : ℂ) • ket v := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hs : SemiconjBy (ket v) (algebraMap ℂ (Physical n) (a:ℂ)) K := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, mul_smul_comm, Matrix.mul_one,
      ket, mul_vecMulVec, hv, smul_vecMulVec]
  have he := hs.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    Matrix.mul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at he
  exact he

theorem density_star (p : I → ℝ) (x : I → Inversion.Reorder.State n) :
    (density p x)ᴴ = density p x := by
  simp [density, conjTranspose_sum]

theorem projection_weight [Nonempty I]
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i)) :
    state K * sector n m =
      (((∑ i, Real.exp (e i)) / partition K : ℝ):ℂ) • density (boltzmann e) x := by
  rw [state, normalized, hp, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum,
    density, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [exp_ket (he i), smul_smul, smul_smul]
  change ((partition K:ℂ)⁻¹ * (Real.exp (e i) : ℂ)) • ket (x i) =
    (_ : ℂ) • ket (x i)
  congr 1
  rw [boltzmann, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hn := (sum_weight_pos e).ne'
  field_simp

theorem projected_eq [Nonempty I] (hk : IsSelfAdjoint K)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i)) :
    (sector n m * state K * (sector n m)ᴴ =
      (((∑ i, Real.exp (e i)) / partition K : ℝ):ℂ) • density (boltzmann e) x) ∧
    sector n m * state K * (sector n m)ᴴ ≤ state K := by
  have hw := projection_weight hp he
  have hs : (state K)ᴴ = state K := (state_pos hk).posSemidef.isHermitian
  have hc : sector n m * state K = state K * sector n m := by
    have h := congrArg Matrix.conjTranspose hw
    rw [conjTranspose_mul, sector_star, hs, conjTranspose_smul, density_star,
      Complex.star_def, Complex.conj_ofReal, ← hw] at h
    exact h
  have hh : sector n m * state K * (sector n m)ᴴ = state K * sector n m := by
    rw [sector_star, hc, Matrix.mul_assoc, sector_sq]
  refine ⟨hh.trans hw, ?_⟩
  have ht := (state_pos hk).posSemidef.mul_mul_conjTranspose_same (1 - sector n m)
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, hh, sector_star, sub_self, sub_zero, hc] at ht
  rw [hh]
  exact ht

theorem conditional [Nonempty I] (hk : IsSelfAdjoint K)
    (hp : sector n m = ∑ i, ket (x i))
    (he : ∀ i, K *ᵥ ofLp (x i) = (e i : ℂ) • ofLp (x i))
    (hx : ∀ i, ‖x i‖ = 1) :
    (mass m K : ℂ) • density (boltzmann e) x ≤ state K := by
  obtain ⟨ha,hb⟩ := projected_eq hk hp he
  have ht : (density (boltzmann e) x).trace.re = 1 := by
    have h := density_trace (boltzmann e) x 1
    simp only [Matrix.one_mul, conjTranspose_one, op, map_one,
      one_apply_eq_self, hx, one_pow, mul_one, sum_boltzmann] at h
    exact h
  rw [mass, ha, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ht, mul_one, ← ha]
  exact hb

/-- On a fixed sector the entire field contribution is a common shift. -/
theorem boltzmann_shift (e : I → ℝ) (c : ℝ) :
    boltzmann (fun i => e i + c) = boltzmann e := by
  funext i
  simp only [boltzmann, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

#print axioms boltzmann_shift
#print axioms sector_star
#print axioms sector_sq
#print axioms boltzmann_nonneg
#print axioms sum_weight_pos
#print axioms sum_boltzmann
#print axioms exp_ket
#print axioms density_star
#print axioms projection_weight
#print axioms projected_eq
#print axioms conditional
end XXZ.AnnalsGibbs.Gibbs
end
