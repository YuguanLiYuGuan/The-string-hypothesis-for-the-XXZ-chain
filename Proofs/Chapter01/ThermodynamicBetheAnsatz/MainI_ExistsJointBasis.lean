import AnnalsGibbs.ClaudeTBAMainH
import AnnalsGibbs.ClaudeTBASecE

/-!
The chain and its two Gibbs laws in Theorem A (01_statement.tex, l. 1-73): the Hamiltonian (1.1), the Gibbs state (1.2), a basis
of joint eigenvectors of 𝐇 and N, the law of the eigenvector drawn with the probabilities (1.2), and this law conditioned on
N = M.

A chain has L = n+2 sites, n = 0, 1, 2, …  The configurations σ : Fin L → Bool index the standard basis, `true` is a down spin.
The transformed convention of l. 30-38 is written with signs: the chain has the anisotropy `turn neg Δ` with Δ ≥ 0, i.e. Δ or -Δ,
and `turn neg b` is the parameter b of (1.2) if b is the transformed one.

The coupling J is nonzero in the paper.  For J = 0 the definition gives 𝐇 = 0, since division by zero is zero in Lean; then Z_L
does not depend on b, and the hypothesis `hP`, L⁻¹ log Z_L → P, of the theorems on the two Gibbs laws (`ClaudeTBAMainI2` to
`ClaudeTBAMainI5`, `ClaudeTBAMainI8`, `ClaudeTBAMainI9`) fails.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix ProbabilityTheory

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The Hamiltonian (1.1) -/

/-- The spin configurations of L sites; `true` is a down spin. -/
abbrev Spins (L : ℕ) := Fin L → Bool

/-- The Pauli matrices σ^x, σ^y, σ^z with the rows and columns up = `false`, down = `true`. -/
def sigX : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1
def sigY : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if a then Complex.I else -Complex.I
def sigZ : Matrix Bool Bool ℂ := fun a b => if a = b then (if a then -1 else 1) else 0

section Chain
variable {L : ℕ}

/-- The matrix m acting on the site j, and the identity on the other sites. -/
def onSite (j : Fin L) (m : Matrix Bool Bool ℂ) : Matrix (Spins L) (Spins L) ℂ :=
  fun σ τ => if ∀ i, i ≠ j → σ i = τ i then m (σ j) (τ j) else 0

/-- S_j^z = σ_j^z/2. -/
def spinZ (j : Fin L) : Matrix (Spins L) (Spins L) ℂ := onSite j ((1/2 : ℂ) • sigZ)

/-- S_j^+ = S_j^x + iS_j^y. -/
def spinP (j : Fin L) : Matrix (Spins L) (Spins L) ℂ := onSite j ((1/2 : ℂ) • (sigX + Complex.I • sigY))

/-- S_j^- = S_j^x - iS_j^y. -/
def spinM (j : Fin L) : Matrix (Spins L) (Spins L) ℂ := onSite j ((1/2 : ℂ) • (sigX - Complex.I • sigY))

/-- N = L/2 - Σ_j S_j^z, the number of down spins. -/
def numN (L : ℕ) : Matrix (Spins L) (Spins L) ℂ := ((L:ℂ)/2) • 1 - ∑ j, spinZ j

/-- H_{j,k}(φ) = (e^{-iφ}S_j^+S_k^- + e^{iφ}S_j^-S_k^+)/2 + Δ(S_j^zS_k^z - 1/4). -/
def bondH (Δ φ : ℝ) (j k : Fin L) : Matrix (Spins L) (Spins L) ℂ :=
  (1/2 : ℂ) • (Complex.exp (-(Complex.I * φ)) • (spinP j * spinM k) + Complex.exp (Complex.I * φ) • (spinM j * spinP k)) +
    (Δ : ℂ) • (spinZ j * spinZ k - (1/4 : ℂ) • 1)

end Chain

/-- The boundary parameters: a periodic chain with the twist angle φ, or an open chain with the fields h_-, h_+. -/
inductive Boundary where
  | twisted (φ : ℝ)
  | fields (hm hp : ℝ)

/-- H_∂ = JH_{L,1}(φ), or H_∂ = -h_-S_1^z - h_+S_L^z, L = n+2. -/
def boundaryH (J Δ : ℝ) (n : ℕ) : Boundary → Matrix (Spins (n+2)) (Spins (n+2)) ℂ
  | .twisted φ => (J : ℂ) • bondH Δ φ (Fin.last (n+1)) 0
  | .fields hm hp => (-hm : ℂ) • spinZ 0 + (-hp : ℂ) • spinZ (Fin.last (n+1))

/-- (1.1): H = J Σ_{j<L} H_{j,j+1}(0) + H_∂ + h(N - L/2), L = n+2. -/
def chainH (J h Δ : ℝ) (e : Boundary) (n : ℕ) : Matrix (Spins (n+2)) (Spins (n+2)) ℂ :=
  (J : ℂ) • ∑ j : Fin (n+1), bondH Δ 0 j.castSucc j.succ + boundaryH J Δ n e +
    (h : ℂ) • (numN (n+2) - (((n+2 : ℕ) : ℂ)/2) • 1)

/-- (1.1): 𝐇 = -2[H - h(N - L/2)]/J. -/
def boldH (J h Δ : ℝ) (e : Boundary) (n : ℕ) : Matrix (Spins (n+2)) (Spins (n+2)) ℂ :=
  (-2 / J : ℂ) • (chainH J h Δ e n - (h : ℂ) • (numN (n+2) - (((n+2 : ℕ) : ℂ)/2) • 1))

/-! ### The Gibbs state (1.2) and the sampling of joint eigenvectors -/

/-- The exponent -b𝐇 + z(N - L/2) of (1.2). -/
def gibbsExp (J h Δ : ℝ) (e : Boundary) (b z : ℝ) (n : ℕ) : Matrix (Spins (n+2)) (Spins (n+2)) ℂ :=
  (-b : ℂ) • boldH J h Δ e n + (z : ℂ) • (numN (n+2) - (((n+2 : ℕ) : ℂ)/2) • 1)

/-- (1.2): Z_L = Tr e^{-b𝐇 + z(N - L/2)}.  The exponent is Hermitian, so the trace is real; `eq_1_2` gives its value. -/
def partZ (J h Δ : ℝ) (e : Boundary) (b z : ℝ) (n : ℕ) : ℝ := (NormedSpace.exp (gibbsExp J h Δ e b z n)).trace.re

/-- Tr_{N=m} e^{-b𝐇}, the trace over the configurations with m down spins.  It is real, because 𝐇 is Hermitian. -/
def sectorTr (J h Δ : ℝ) (e : Boundary) (b : ℝ) (n m : ℕ) : ℝ :=
  (∑ σ ∈ Finset.univ.filter fun σ : Spins (n+2) => (∑ i, if σ i then 1 else 0) = m,
    (NormedSpace.exp ((-b : ℂ) • boldH J h Δ e n)) σ σ).re

/-- An orthonormal basis ψ_i of joint eigenvectors of 𝐇 and N, 𝐇ψ_i = E_iψ_i and Nψ_i = M_iψ_i; the 2^L indices i are written as
configurations. -/
structure JointBasis (J h Δ : ℝ) (e : Boundary) (n : ℕ) where
  ψ : Spins (n+2) → Spins (n+2) → ℂ
  E : Spins (n+2) → ℝ
  M : Spins (n+2) → ℕ
  orth : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0
  energy : ∀ i, boldH J h Δ e n *ᵥ ψ i = (E i : ℂ) • ψ i
  number : ∀ i, numN (n+2) *ᵥ ψ i = (M i : ℂ) • ψ i

namespace JointBasis
variable {J h Δ : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h Δ e n)

/-- The full Gibbs law: ψ_i has the probability ⟨ψ_i,ω_{b,z,L}ψ_i⟩ = e^{-bE_i + z(M_i - L/2)}/Z_L (`eq_1_2`). -/
def gibbs (b z : ℝ) : Measure (Spins (n+2)) :=
  ∑ i, ENNReal.ofReal (Real.exp (-b * B.E i + z * (B.M i - ((n+2 : ℕ) : ℝ)/2)) / partZ J h Δ e b z n) • Measure.dirac i

/-- The Gibbs law conditioned on N = m. -/
def sector (b z : ℝ) (m : ℕ) : Measure (Spins (n+2)) := (B.gibbs b z)[|{i | B.M i = m}]

/-- The number of minority spins, min(M_i, L - M_i). -/
def minority (i : Spins (n+2)) : ℕ := min (B.M i) (n+2 - B.M i)

end JointBasis

/-! ### The transformed convention, l. 30-38 -/

namespace Boundary

/-- r = 1 for periodic and r = 2 for open chains, l. 65. -/
def r : Boundary → ℕ
  | .twisted _ => 1
  | .fields _ _ => 2

/-- The boundary terms that belong to the roots of the lines with N = M_L, M_L = `M n` at the length L = n+2, in the convention
0 ≤ Δ, M ≤ L/2.  For negative anisotropy, neg = true, the conjugation by ∏_{2∣j}σ_j^z changes φ to φ + πL and g_± = h_±/J to
-g_±.  At the lengths with M_L > L/2 spin reversal changes the signs of the angle and of g_±. -/
def conv (J : ℝ) (neg : Bool) (M : ℕ → ℕ) : Boundary → Bdry
  | .twisted φ => .periodic fun L => turn (decide (L < 2 * M (L-2))) (φ + if neg then π * L else 0)
  | .fields hm hp => .opened (turn neg (hm/J)) (turn neg (hp/J)) fun L => decide (L < 2 * M (L-2))

theorem conv_r (J : ℝ) (neg : Bool) (M : ℕ → ℕ) (e : Boundary) : (e.conv J neg M).r = e.r := by cases e <;> rfl

end Boundary

/-! ### Comparison with the library -/

namespace Boundary

/-- h_-, h_+, φ and the type of the boundary in the notation of the library. -/
def hm : Boundary → ℝ
  | .twisted _ => 0
  | .fields a _ => a
def hp : Boundary → ℝ
  | .twisted _ => 0
  | .fields _ a => a
def ang : Boundary → ℝ
  | .twisted φ => φ
  | .fields _ _ => 0
def per : Boundary → Bool
  | .twisted _ => true
  | .fields _ _ => false

end Boundary

theorem numN_eq (L : ℕ) : numN L - ((L:ℂ)/2) • 1 = Chain.num L := by
  unfold numN Chain.num
  rw [sub_sub_cancel_left]; rfl

theorem chainH_eq (J h Δ : ℝ) (e : Boundary) (n : ℕ) : chainH J h Δ e n = Chain.physH J h e.hm e.hp Δ e.ang e.per n := by
  unfold chainH Chain.physH
  rw [numN_eq]
  cases e <;> rfl

theorem boldH_eq (J h Δ : ℝ) (e : Boundary) (n : ℕ) : boldH J h Δ e n = Chain.bH J h e.hm e.hp Δ e.ang e.per n := by
  unfold boldH Chain.bH
  rw [numN_eq, chainH_eq]

theorem partZ_eq (J h Δ : ℝ) (e : Boundary) (b z : ℝ) (n : ℕ) :
    partZ J h Δ e b z n = Chain.Zp J h e.hm e.hp e.ang e.per Δ b z n := by
  unfold partZ gibbsExp Chain.Zp
  rw [numN_eq, boldH_eq]

theorem sectorTr_eq (J h Δ : ℝ) (e : Boundary) (b : ℝ) (n m : ℕ) :
    sectorTr J h Δ e b n m = Chain.secTr (Chain.bH J h e.hm e.hp Δ e.ang e.per n) b m := by
  unfold sectorTr Chain.secTr
  rw [boldH_eq]; rfl

namespace JointBasis
variable {J h Δ : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h Δ e n)

/-- The matrix with the columns ψ_i. -/
def cols : Matrix (Spins (n+2)) (Spins (n+2)) ℂ := Matrix.of fun σ i => B.ψ i σ

theorem mul_cols (A : Matrix (Spins (n+2)) (Spins (n+2)) ℂ) (σ i : Spins (n+2)) : (A * B.cols) σ i = (A *ᵥ B.ψ i) σ := rfl

/-- The basis as a basis of the library. -/
def toLib : Chain.EigBasis (Chain.bH J h e.hm e.hp Δ e.ang e.per n) where
  U := B.cols
  E := B.E
  M := B.M
  unit := by
    ext i j
    rw [Matrix.one_apply, ← B.orth i j]; rfl
  hE := by
    rw [← boldH_eq]
    ext σ i
    rw [mul_cols, B.energy i, Matrix.mul_diagonal, mul_comm]; rfl
  hM := by
    rw [← numN_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    ext σ i
    rw [Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, mul_cols, B.number i]
    change (B.M i : ℂ) * B.ψ i σ - _ * B.ψ i σ = B.ψ i σ * _
    push_cast; ring

theorem gibbs_eq (b z : ℝ) : B.gibbs b z = B.toLib.law b z := by
  unfold gibbs Chain.EigBasis.law
  rw [partZ_eq, Chain.Zp_eq B.toLib b z]; rfl

theorem sector_eq (b z : ℝ) (m : ℕ) : B.sector b z m = B.toLib.secLaw b m := by
  unfold sector
  rw [gibbs_eq]; exact Chain.secLaw_eq B.toLib b z m

instance (b z : ℝ) : IsProbabilityMeasure (B.gibbs b z) := by rw [gibbs_eq]; infer_instance

theorem sector_prob (b z : ℝ) {m : ℕ} (hm : m ≤ n+2) : IsProbabilityMeasure (B.sector b z m) := by
  rw [sector_eq]
  exact Chain.secLaw_prob B.toLib (Chain.sec_pos B.toLib (Chain.com_bH J h e.hm e.hp Δ e.ang e.per n _ Chain.rc_sm)
    (Chain.com_bH J h e.hm e.hp Δ e.ang e.per n _ Chain.rc_sp) b hm)

theorem M_le (i : Spins (n+2)) : B.M i ≤ n+2 := Chain.M_le B.toLib i

end JointBasis

theorem exp_diag {N : Type*} [Fintype N] [DecidableEq N] {A U : Matrix N N ℂ} {l : N → ℝ} (u : Uᴴ * U = 1)
    (h : A * U = U * Matrix.diagonal fun i => (l i : ℂ)) :
    Uᴴ * (NormedSpace.exp A * U) = Matrix.diagonal fun i => ((Real.exp (l i) : ℝ) : ℂ) := by
  have u2 : U * Uᴴ = 1 := mul_eq_one_comm.1 u
  have h4 : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv u
  have h5 : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse u)
  have h3 : A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ := by rw [← h, Matrix.mul_assoc, u2, Matrix.mul_one]
  rw [h3, ← h4, Matrix.exp_conj U _ h5, h4, Matrix.exp_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, u, Matrix.mul_one,
    ← Matrix.mul_assoc, u, Matrix.one_mul]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- **(1.2)** for a joint eigenbasis (01_statement.tex, l. 18-26 and 56-60): ⟨ψ_i, e^{-b𝐇+z(N-L/2)}ψ_i⟩ is the number
e^{-bE_i+z(M_i-L/2)}, and Z_L = Tr e^{-b𝐇+z(N-L/2)} is the sum of these numbers. -/
theorem eq_1_2 {J h Δ : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h Δ e n) (b z : ℝ) :
    (∀ i, star (B.ψ i) ⬝ᵥ (NormedSpace.exp (gibbsExp J h Δ e b z n) *ᵥ B.ψ i) =
      ((Real.exp (-b * B.E i + z * (B.M i - ((n+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)) ∧
    partZ J h Δ e b z n = ∑ i, Real.exp (-b * B.E i + z * (B.M i - ((n+2 : ℕ) : ℝ)/2)) := by
  refine ⟨fun i => ?_, by rw [partZ_eq, Chain.Zp_eq B.toLib b z]; rfl⟩
  have h1 : gibbsExp J h Δ e b z n * B.cols =
      B.cols * Matrix.diagonal fun i => ((-b * B.E i + z * (B.M i - ((n+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) := by
    have h2 := B.toLib.hE
    have h3 := B.toLib.hM
    change _ * B.cols = B.cols * _ at h2 h3
    unfold gibbsExp
    rw [boldH_eq, numN_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h2, h3]
    ext σ j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal]
    change _ • (_ * ((B.E j : ℝ) : ℂ)) + _ • (_ * (((B.M j : ℝ) - _ : ℝ) : ℂ)) = _
    simp only [smul_eq_mul]
    push_cast; ring
  have h4 := congrFun (congrFun (exp_diag B.toLib.unit h1) i) i
  rw [Matrix.diagonal_apply_eq] at h4
  exact h4

/-- For every length there is an orthonormal basis of joint eigenvectors of 𝐇 and N. -/
theorem exists_jointBasis (J h Δ : ℝ) (e : Boundary) (n : ℕ) : Nonempty (JointBasis J h Δ e n) := by
  obtain ⟨C⟩ := Chain.exists_eigBasis (Chain.bH_herm J h e.hm e.hp Δ e.ang e.per n) (Chain.bH_cons J h e.hm e.hp Δ e.ang e.per n)
  refine ⟨⟨fun i σ => C.U σ i, C.E, C.M, fun i j => ?_, fun i => ?_, fun i => ?_⟩⟩
  · have h1 := congrFun (congrFun C.unit i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  · funext σ
    have h1 := congrFun (congrFun C.hE σ) i
    rw [Matrix.mul_diagonal, mul_comm] at h1
    rw [boldH_eq]
    exact h1
  · funext σ
    have h1 := congrFun (congrFun C.hM σ) i
    rw [Matrix.mul_diagonal, ← numN_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.smul_apply] at h1
    change (numN (n+2) * C.U) σ i = (C.M i : ℂ) * C.U σ i
    rw [smul_eq_mul] at h1
    push_cast at h1
    linear_combination h1

#print axioms eq_1_2
#print axioms exists_jointBasis
end XXZ.AnnalsGibbs.TBA.Main
end
