import Pauli
import AnnalsGibbs.TailInsert

/-! Pauli products in the Gibbs state, thermal/03_gibbs.tex, lines 153–160.
The paper uses D_I. Gibbs.centred and Gibbs.replacement use 1 − D_I. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Finset Product Gibbs Gibbs.Bond Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n d : ℕ}

/-- The insertion F F† uses F = exp(−K/2) U exp(K/2). -/
theorem pauli_density (r : Bool) (l d k : ℕ) {K : Physical (l+d+k)} (hK : IsSelfAdjoint K) :
    let ρ := state K
    (CFC.sqrt ρ)⁻¹ * replaceBlock r l d k ρ * (CFC.sqrt ρ)⁻¹ =
      ((4 : ℂ)^d)⁻¹ • ∑ p,
        (let F := half (-K) * pauliBlock r l d k p * half K; F * Fᴴ) := by
  have h (H : Product.State) (hH : IsSelfAdjoint (H (l+d+k))) :
      let S := root H (l+d+k)
      S⁻¹ * replaceBlock r l d k (state (H (l+d+k))) * S⁻¹ =
        ((4 : ℂ)^d)⁻¹ • ∑ p, insertTerm (H (l+d+k)) (pauliBlock r l d k p) := by
    dsimp only
    rw [replaceBlock_pauli, ← root_eq H hH]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, transport_product hH]
  let H : Product.State := Pi.single (l+d+k) K
  have he : H (l+d+k) = K := Pi.single_eq_same _ _
  have ht := h H (he.symm ▸ hK)
  simp only [root, he] at ht
  exact ht

/-- Normalization survives the replacement, including blocks at either end. -/
theorem pauli_density_trace (r : Bool) (l d k : ℕ)
    {H : Product.State} (hh : IsSelfAdjoint (H (l+d+k))) :
    let ρ := state (H (l+d+k))
    (ρ * ((CFC.sqrt ρ)⁻¹ * replaceBlock r l d k ρ * (CFC.sqrt ρ)⁻¹)).trace = 1 := by
  let S := root H (l+d+k)
  have hi := (Matrix.isUnit_iff_isUnit_det S).mp (root_unit hh)
  have hs : Sᴴ = S := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have ht : (state (H (l+d+k))).trace = 1 :=
    Complex.ext (state_trace hh) (Complex.nonneg_iff.mp (state_pos hh).posSemidef.trace_nonneg).2.symm
  let Y := replaceBlock r l d k (state (H (l+d+k)))
  change (state (H (l+d+k)) * (S⁻¹ * Y * S⁻¹)).trace = 1
  rw [← root_eq H hh]
  change (S * Sᴴ * (S⁻¹ * Y * S⁻¹)).trace = 1
  rw [trace_mul_cycle', ← Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc S⁻¹,
    Matrix.nonsing_inv_mul _ hi, Matrix.one_mul, ← Matrix.mul_assoc, hs,
    Matrix.mul_nonsing_inv _ hi, Matrix.one_mul]
  exact (replace_trace _ _ _ _ _).trans ht

/-- The same average gives the centred insertion used for the truncated
interaction. The algebraic identity holds for any exponent K. -/
theorem replacement_pauli (r : Bool) (l d k : ℕ) (K : Physical (l+d+k)) :
    replacement r l d k K =
      1 - ((4 : ℂ)^d)⁻¹ • ∑ p, insertTerm K (pauliBlock r l d k p) := by
  have h := congrArg (fun X => half (-K) * X * (half (-K))ᴴ)
    (replaceBlock_pauli r l d k (half K * (half K)ᴴ))
  simp only [replaceBlock, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_assoc] at h
  simpa only [replacement, insertTerm, conjugate, half, conjTranspose_mul, Matrix.mul_assoc]
    using congrArg (fun Y : Physical (l+d+k) => 1 - Y) h

/-- A Pauli word on the interval with index i in the chain of size n. -/
def pauliInterval (r : Bool) (n d : ℕ) (i : Site d n) (p : Fin d → Fin 4) : Physical n :=
  if h : i.val+d+(n-(i.val+d)) = n then
    h ▸ pauliBlock r i.val d (n-(i.val+d)) p
  else 1

theorem centred_pauli (r : Bool) (hd : d ≤ n) (i : Site d n)
    {H : Product.State} (hh : IsSelfAdjoint (H n)) :
    centred H r d n i =
      1 - ((4 : ℂ)^d)⁻¹ • ∑ p, insertTerm (H n) (pauliInterval r n d i p) := by
  have hi : i.val+d+(n-(i.val+d)) = n := by omega
  simp only [centred, interval, pauliInterval, dite_eq_left hi]
  generalize hl : i.val = l at *
  generalize hk : n-(l+d) = k at *
  clear hl hk i hd
  subst n
  exact (centred_eq r l d k hh).trans (replacement_pauli _ _ _ _ _)

end XXZ.AnnalsGibbs.Original
