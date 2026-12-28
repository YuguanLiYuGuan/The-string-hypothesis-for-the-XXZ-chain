import AnnalsGibbs.BondEnds

/-! Normalization in the Gibbs ensemble. The physical fields hL, hR
are divided by J only when translating the result into the parameters
used by exponent. The physical longitudinal field cancels in 𝐇. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

variable (J h hL hR b z Δ φ : ℝ) (periodic : Bool)

def interactionEnergy (n i j : ℕ) : Physical n :=
  (1/2:ℝ) • (star (phase φ) • (E n i false true * E n j true false) +
              phase φ • (E n i true false * E n j false true)) +
  Δ • (Sz n i * Sz n j - (1/4:ℝ) • (1 : Physical n))

def endEnergy (n : ℕ) : Physical n :=
  if 2 ≤ n then
    if periodic then J • interactionEnergy Δ φ n (n-1) 0
    else (-hL) • Sz n 0 + (-hR) • Sz n (n-1)
  else 0

/-- N-L/2 in the convention that true is a down spin. -/
def centeredNumber (n : ℕ) : Physical n := -(∑ i ∈ range n, Sz n i)

def hamiltonian (n : ℕ) : Physical n :=
  J • (∑ i ∈ range (n-1), interactionEnergy Δ 0 n i (i+1)) +
    endEnergy J hL hR Δ φ periodic n + h • centeredNumber n

def dimensionless (n : ℕ) : Physical n :=
  (-2/J) • (hamiltonian J h hL hR Δ φ periodic n - h • centeredNumber n)

theorem pair_eq (n i j : ℕ) :
    pair b Δ φ n i j = (2*b) • interactionEnergy Δ φ n i j := by
  unfold pair interactionEnergy
  rw [smul_add (2*b),smul_smul,smul_smul,smul_add b,smul_smul b]
  ring_nf

theorem field_sum (n : ℕ) :
    ∑ i ∈ range n, field z n i = z • centeredNumber n := by
  unfold field centeredNumber
  rw [← Finset.smul_sum,smul_neg,neg_smul]

theorem end_eq (hJ : J ≠ 0) (n : ℕ) :
    boundary b Δ (hL/J) (hR/J) φ periodic n =
      (2*b/J) • endEnergy J hL hR Δ φ periodic n := by
  unfold boundary endEnergy
  split
  · split
    · rw [pair_eq,smul_smul,div_mul_cancel₀ _ hJ]
    · rw [field,field,smul_add,smul_smul,smul_smul]
      have he (r : ℝ) : -(2*b*(r/J)) = 2*b/J*(-r) := by ring
      rw [he,he]
  · rw [smul_zero]

theorem exponent_eq (hJ : J ≠ 0) (n : ℕ) :
    exponent b z Δ (hL/J) (hR/J) φ periodic n =
      (-b) • dimensionless J h hL hR Δ φ periodic n + z • centeredNumber n := by
  rw [exponent,free_sum,field_sum,end_eq _ _ _ _ _ _ _ hJ,dimensionless,
    hamiltonian,add_sub_cancel_right,smul_smul]
  rw [show -b * (-2/J) = 2*b/J by ring,smul_add,smul_smul,div_mul_cancel₀ _ hJ]
  simp only [pair_eq,← Finset.smul_sum]
  abel

theorem inverse_temperature (β : ℝ) (hJ : J ≠ 0) (n : ℕ) :
    exponent (-J*β/2) (-β*h) Δ (hL/J) (hR/J) φ periodic n =
      (-β) • hamiltonian J h hL hR Δ φ periodic n := by
  rw [exponent_eq J h hL hR _ _ Δ φ periodic hJ n,dimensionless,smul_smul,
    show -(-J*β/2) * (-2/J) = -β by field_simp,
    smul_sub,smul_smul,sub_add_cancel]

#print axioms pair_eq
#print axioms exponent_eq
#print axioms inverse_temperature
end XXZ.AnnalsGibbs.Gibbs.Bond
end
