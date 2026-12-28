import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import AnnalsGibbs.ClaudeTBAPlaneTop

/-!
The pressure of the XXZ chain is continuous in the anisotropy, uniformly in the length (08_easyplane.tex, end of Section 4.4:
"The pressure is continuous in anisotropy by the operator norm bound on the change per bond").

The chain is defined as in (1.1)-(1.3): S^± = S^x ± iS^y, S^λ = σ^λ/2, H_{j,k}(φ) = (e^{-iφ}S_j^+S_k^- + e^{iφ}S_j^-S_k^+)/2 + Δ(S_j^zS_k^z - 1/4),
H = JΣ_{j<L}H_{j,j+1}(0) + H_∂ + h(N-L/2) with open or twisted periodic ends, 𝐇 = -2[H - h(N-L/2)]/J and Z_L = Tr e^{-b𝐇+z(N-L/2)}.
For Hermitian matrices |log Tr e^A - log Tr e^B| ≤ c if |⟨v,(A-B)v⟩| ≤ c⟨v,v⟩, by the inequality of Peierls.  Hence
|L⁻¹log Z_L(Δ) - L⁻¹log Z_L(Δ')| ≤ |b||Δ-Δ'|, and if L⁻¹log Z_L tends to the function P of (4.27) at all rational angles, it does so at every angle.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The trace of an exponential -/

section Trace
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix in diagonal form, with the trace of its exponential. -/
theorem diag_form {A : Matrix n n ℂ} (hA : A.IsHermitian) : ∃ (U : Matrix n n ℂ) (l : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    A = U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ ∧ (NormedSpace.exp A).trace = ((∑ i, Real.exp (l i) : ℝ) : ℂ) := by
  have h1 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.eigenvectorUnitary = 1 := Unitary.coe_star_mul_self _
  have h2 : (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self _
  have h3 : A = (hA.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := hA.spectral_theorem
  generalize (hA.eigenvectorUnitary : Matrix n n ℂ) = U at h1 h2 h3
  refine ⟨U, hA.eigenvalues, h1, h2, h3, ?_⟩
  have h4 : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv h1
  have h5 : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 (Matrix.isUnit_det_of_left_inverse h1)
  generalize hA.eigenvalues = l at h3 ⊢
  rw [h3, ← h4, Matrix.exp_conj U _ h5, h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.exp_diagonal,
    Matrix.trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem trace_exp_pos [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 < (NormedSpace.exp A).trace.re := by
  obtain ⟨U, l, -, -, -, h⟩ := diag_form hA
  rw [h, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- Peierls: if ⟨v,(A-B)v⟩ ≤ c⟨v,v⟩ then Tr e^A ≤ e^c Tr e^B. -/
theorem trace_exp_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ ((A - B) *ᵥ v)).re ≤ c * (star v ⬝ᵥ v).re) :
    (NormedSpace.exp A).trace.re ≤ Real.exp c * (NormedSpace.exp B).trace.re := by
  obtain ⟨U, l, u1, u2, eA, tA⟩ := diag_form hA
  obtain ⟨W, m, w1, w2, eB, tB⟩ := diag_form hB
  rw [tA, tB, Complex.ofReal_re, Complex.ofReal_re]
  set S := Uᴴ * W with hS
  have s1 : S * Sᴴ = 1 := by
    rw [hS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W, w2, Matrix.one_mul, u1]
  have s2 : Sᴴ * S = 1 := by
    rw [hS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, u2, Matrix.one_mul, w1]
  have p1 : ∀ i, ∑ k, ‖S i k‖ ^ 2 = 1 := fun i => by
    have e := congrFun (congrFun s1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    have e2 : ((∑ k, ‖S i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← e]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, ← Complex.mul_conj']; rfl
    exact_mod_cast e2
  have p2 : ∀ k, ∑ i, ‖S i k‖ ^ 2 = 1 := fun k => by
    have e := congrFun (congrFun s2 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    have e2 : ((∑ i, ‖S i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← e]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
    exact_mod_cast e2
  have q1 : ∀ i, l i ≤ c + ∑ k, ‖S i k‖ ^ 2 * m k := fun i => by
    have e1 : (Uᴴ * (A - B) * U) i i = (l i : ℂ) - ((∑ k, ‖S i k‖ ^ 2 * m k : ℝ) : ℂ) := by
      have a1 : Uᴴ * (A - B) * U = Matrix.diagonal (fun i => (l i : ℂ)) - S * Matrix.diagonal (fun i => (m i : ℂ)) * Sᴴ := by
        have b1 : Uᴴ * A * U = Matrix.diagonal (fun i => (l i : ℂ)) := by
          rw [eA]
          calc Uᴴ * (U * Matrix.diagonal (fun i => (l i : ℂ)) * Uᴴ) * U = (Uᴴ * U) * Matrix.diagonal (fun i => (l i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [u1, Matrix.one_mul, Matrix.mul_one]
        have b2 : Uᴴ * B * U = S * Matrix.diagonal (fun i => (m i : ℂ)) * Sᴴ := by
          rw [eB, hS, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        rw [Matrix.mul_sub, Matrix.sub_mul, b1, b2]
      rw [a1, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, ← Complex.mul_conj']
      change S i k * _ * (starRingEnd ℂ) (S i k) = _
      ring
    have e2 : (Uᴴ * (A - B) * U) i i = star (fun j => U j i) ⬝ᵥ ((A - B) *ᵥ fun j => U j i) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
    have e3 : star (fun j => U j i) ⬝ᵥ (fun j => U j i) = 1 := by
      have e := congrFun (congrFun u1 i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
      exact e
    have h1 := h fun j => U j i
    rw [← e2, e1, e3, Complex.one_re, mul_one, ← Complex.ofReal_sub, Complex.ofReal_re] at h1
    linarith
  calc ∑ i, Real.exp (l i) ≤ ∑ i, Real.exp c * ∑ k, ‖S i k‖ ^ 2 * Real.exp (m k) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have j := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun k => ‖S i k‖ ^ 2) (p := m) (fun k _ => by positivity) (p1 i)
          fun k _ => mem_univ _
        simp only [smul_eq_mul] at j
        calc Real.exp (l i) ≤ Real.exp (c + ∑ k, ‖S i k‖ ^ 2 * m k) := Real.exp_le_exp.2 (q1 i)
          _ = Real.exp c * Real.exp (∑ k, ‖S i k‖ ^ 2 * m k) := Real.exp_add _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left j (Real.exp_pos c).le
    _ = Real.exp c * ∑ k, Real.exp (m k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, p2, one_mul]

/-- |log Tr e^A - log Tr e^B| ≤ c if |⟨v,(A-B)v⟩| ≤ c⟨v,v⟩. -/
theorem log_trace_exp [Nonempty n] {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : n → ℂ, |(star v ⬝ᵥ ((A - B) *ᵥ v)).re| ≤ c * (star v ⬝ᵥ v).re) :
    |Real.log (NormedSpace.exp A).trace.re - Real.log (NormedSpace.exp B).trace.re| ≤ c := by
  have pA := trace_exp_pos hA
  have pB := trace_exp_pos hB
  have h1 := trace_exp_le hA hB fun v => (le_abs_self _).trans (h v)
  have h2 := trace_exp_le hB hA (c := c) fun v => by
    refine le_trans ?_ (h v)
    have e : (B - A) *ᵥ v = -((A - B) *ᵥ v) := by rw [← Matrix.neg_mulVec, neg_sub]
    rw [e, dotProduct_neg, Complex.neg_re]
    exact neg_le_abs _
  have l1 := Real.log_le_log pA h1
  have l2 := Real.log_le_log pB h2
  rw [Real.log_mul (Real.exp_pos c).ne' pB.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos c).ne' pA.ne', Real.log_exp] at l2
  rw [abs_le]; constructor <;> linarith

end Trace

/-! ### The chain -/

/-- Spin configurations of n sites; `true` is a down spin. -/
abbrev Conf (n : ℕ) := Fin n → Bool

def pauliX : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1
def pauliY : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else if a then Complex.I else -Complex.I
def pauliZ : Matrix Bool Bool ℂ := fun a b => if a = b then (if a then -1 else 1) else 0

variable {n : ℕ}

/-- The operator m at the site j. -/
def site (j : Fin n) (m : Matrix Bool Bool ℂ) : Matrix (Conf n) (Conf n) ℂ :=
  fun σ τ => if ∀ i, i ≠ j → σ i = τ i then m (σ j) (τ j) else 0

/-- S^z = σ^z/2, S^± = S^x ± iS^y with S^λ = σ^λ/2. -/
def sz (j : Fin n) : Matrix (Conf n) (Conf n) ℂ := site j ((1/2 : ℂ) • pauliZ)
def sp (j : Fin n) : Matrix (Conf n) (Conf n) ℂ := site j ((1/2 : ℂ) • (pauliX + Complex.I • pauliY))
def sm (j : Fin n) : Matrix (Conf n) (Conf n) ℂ := site j ((1/2 : ℂ) • (pauliX - Complex.I • pauliY))

/-- N - L/2 = -Σ_j S_j^z. -/
def num (n : ℕ) : Matrix (Conf n) (Conf n) ℂ := -∑ j, sz j

/-- H_{j,k}(φ) = (e^{-iφ}S_j^+S_k^- + e^{iφ}S_j^-S_k^+)/2 + Δ(S_j^zS_k^z - 1/4). -/
def bond (Δ φ : ℝ) (j k : Fin n) : Matrix (Conf n) (Conf n) ℂ :=
  (1/2 : ℂ) • (Complex.exp (-(Complex.I * φ)) • (sp j * sm k) + Complex.exp (Complex.I * φ) • (sm j * sp k)) +
    (Δ : ℂ) • (sz j * sz k - (1/4 : ℂ) • 1)

/-- (1.1) for L = n+2 sites: H = J Σ_{j<L} H_{j,j+1}(0) + H_∂ + h(N - L/2), with H_∂ = J H_{L,1}(φ) for the twisted periodic chain and
H_∂ = -h_-S_1^z - h_+S_L^z for open ends. -/
def physH (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) : Matrix (Conf (n+2)) (Conf (n+2)) ℂ :=
  (J : ℂ) • ∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ +
    (if per then (J : ℂ) • bond Δ φ (Fin.last (n+1)) 0 else (-hL : ℂ) • sz 0 + (-hR : ℂ) • sz (Fin.last (n+1))) + (h : ℂ) • num (n+2)

/-- 𝐇 = -2[H - h(N - L/2)]/J. -/
def bH (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) : Matrix (Conf (n+2)) (Conf (n+2)) ℂ :=
  (-2 / J : ℂ) • (physH J h hL hR Δ φ per n - (h : ℂ) • num (n+2))

/-- Z_L = Tr e^{-b𝐇 + z(N - L/2)}, L = n+2. -/
def Zp (J h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) : ℝ :=
  (NormedSpace.exp ((-b : ℂ) • bH J h hL hR Δ φ per n + (z : ℂ) • num (n+2))).trace.re

/-! ### Hermiticity -/

theorem site_adj (j : Fin n) (m : Matrix Bool Bool ℂ) : (site j m)ᴴ = site j mᴴ := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  unfold site
  by_cases h : ∀ i, i ≠ j → σ i = τ i
  · rw [ite_eq_left h, ite_eq_left fun i hi => (h i hi).symm]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun i hi => (h' i hi).symm, star_zero]

theorem site_mul {j k : Fin n} (h : j ≠ k) (m m' : Matrix Bool Bool ℂ) (σ τ : Conf n) :
    (site j m * site k m') σ τ = if ∀ i, i ≠ j → i ≠ k → σ i = τ i then m (σ j) (τ j) * m' (σ k) (τ k) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ j (τ j))]
  · unfold site
    have h1 : ∀ i, i ≠ j → σ i = Function.update σ j (τ j) i := fun i hi => (Function.update_of_ne hi _ _).symm
    rw [ite_eq_left h1, Function.update_self, Function.update_of_ne h.symm]
    by_cases h2 : ∀ i, i ≠ j → i ≠ k → σ i = τ i
    · rw [ite_eq_left h2, ite_eq_left]
      intro i hi
      by_cases hj : i = j
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]; exact h2 i hj hi
    · rw [ite_eq_right h2, ite_eq_right, mul_zero]
      intro h3
      refine h2 fun i hj hk => ?_
      have := h3 i hk
      rwa [Function.update_of_ne hj] at this
  · intro ρ _ hρ
    by_cases h1 : ∀ i, i ≠ j → σ i = ρ i
    · have h2 : ¬ ∀ i, i ≠ k → ρ i = τ i := fun h2 => hρ (funext fun i => by
        by_cases hj : i = j
        · subst hj; rw [Function.update_self]; exact h2 i h
        · rw [Function.update_of_ne hj]; exact (h1 i hj).symm)
      unfold site
      rw [ite_eq_right h2, mul_zero]
    · unfold site
      rw [ite_eq_right h1, zero_mul]
  · exact fun h1 => absurd (Finset.mem_univ _) h1

theorem site_comm {j k : Fin n} (h : j ≠ k) (m m' : Matrix Bool Bool ℂ) : site j m * site k m' = site k m' * site j m := by
  ext σ τ
  rw [site_mul h, site_mul h.symm]
  by_cases h1 : ∀ i, i ≠ j → i ≠ k → σ i = τ i
  · rw [ite_eq_left h1, ite_eq_left fun i a b => h1 i b a, mul_comm]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 fun i a b => h2 i b a]

theorem sp_adj (j : Fin n) : (sp j)ᴴ = sm j := by
  unfold sp sm
  rw [site_adj]
  congr 1
  ext a b
  rw [Matrix.conjTranspose_apply]
  cases a <;> cases b <;> simp [pauliX, pauliY]

theorem sz_adj (j : Fin n) : (sz j)ᴴ = sz j := by
  unfold sz
  rw [site_adj]
  congr 1
  ext a b
  rw [Matrix.conjTranspose_apply]
  cases a <;> cases b <;> simp [pauliZ]

theorem re_sa (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

theorem smul_herm {N : Type*} {A : Matrix N N ℂ} (r : ℝ) (h : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, h.eq, re_sa]

theorem sum_herm {N ι : Type*} (s : Finset ι) {A : ι → Matrix N N ℂ} (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

theorem pz (a b : Bool) : ((1/2 : ℂ) • pauliZ) a b = if a = b then (if a then -(1/2) else 1/2) else 0 := by
  cases a <;> cases b <;> simp [pauliZ]

theorem sz_diag (i : Fin n) : (sz i : Matrix (Conf n) (Conf n) ℂ) = Matrix.diagonal fun σ => (if σ i then -(1/2) else 1/2 : ℂ) := by
  ext σ τ
  unfold sz site
  rw [pz]
  by_cases e : σ = τ
  · subst e
    rw [Matrix.diagonal_apply_eq, ite_eq_left fun _ _ => rfl, ite_eq_left rfl]
  · rw [Matrix.diagonal_apply_ne _ e]
    by_cases h1 : ∀ k, k ≠ i → σ k = τ k
    · rw [ite_eq_left h1, ite_eq_right]
      exact fun h2 => e (funext fun k => by
        by_cases hk : k = i
        · rw [hk]; exact h2
        · exact h1 k hk)
    · rw [ite_eq_right h1]

/-- S_j^zS_k^z - 1/4 is diagonal with the entries 0 and -1/2. -/
theorem zz_diag (j k : Fin n) : sz j * sz k - (1/4 : ℂ) • (1 : Matrix (Conf n) (Conf n) ℂ) =
    Matrix.diagonal fun σ => (((if σ j = σ k then 0 else -(1/2) : ℝ)) : ℂ) := by
  rw [sz_diag, sz_diag, Matrix.diagonal_mul_diagonal]
  ext σ τ
  rw [Matrix.sub_apply, Matrix.smul_apply]
  by_cases e : σ = τ
  · subst e
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases h1 : σ j <;> cases h2 : σ k <;> norm_num
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e, smul_zero, sub_zero]

theorem bond_herm (Δ φ : ℝ) {j k : Fin n} (h : j ≠ k) : (bond Δ φ j k).IsHermitian := by
  unfold bond
  refine Matrix.IsHermitian.add ?_ (smul_herm Δ ?_)
  · have e : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    refine smul_herm _ ?_
    unfold Matrix.IsHermitian
    have a1 : (sp j * sm k)ᴴ = sm j * sp k := by
      rw [Matrix.conjTranspose_mul, sp_adj, ← sp_adj k, Matrix.conjTranspose_conjTranspose]
      exact site_comm h.symm _ _
    have a2 : (sm j * sp k)ᴴ = sp j * sm k := by rw [← a1, Matrix.conjTranspose_conjTranspose]
    have a3 : star (Complex.exp (-(Complex.I * φ))) = Complex.exp (Complex.I * φ) := by
      change (starRingEnd ℂ) _ = _
      rw [← Complex.exp_conj]; congr 1; simp
    have a4 : star (Complex.exp (Complex.I * φ)) = Complex.exp (-(Complex.I * φ)) := by rw [← a3, star_star]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, a1, a2, a3, a4, add_comm]
  · rw [zz_diag]
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun σ => re_sa _)

theorem num_herm (n : ℕ) : (num n).IsHermitian := by
  unfold num
  exact (sum_herm _ fun j _ => sz_adj j).neg

theorem physH_herm (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) : (physH J h hL hR Δ φ per n).IsHermitian := by
  unfold physH
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add (smul_herm J (sum_herm _ fun j _ => bond_herm Δ 0 (Fin.castSucc_lt_succ).ne)) ?_)
    (smul_herm h (num_herm _))
  split
  · exact smul_herm J (bond_herm Δ φ (Fin.last_pos).ne')
  · have e : ∀ r : ℝ, (-r : ℂ) = ((-r : ℝ) : ℂ) := fun r => by push_cast; rfl
    rw [e, e]
    exact (smul_herm _ (sz_adj _)).add (smul_herm _ (sz_adj _))

/-! ### The dependence on Δ -/

/-- S_j^zS_k^z - 1/4. -/
def zz (j k : Fin n) : Matrix (Conf n) (Conf n) ℂ := sz j * sz k - (1/4 : ℂ) • 1

/-- The number of domain walls times -1/2. -/
def dw (per : Bool) (n : ℕ) (σ : Conf (n+2)) : ℝ :=
  (∑ j : Fin (n+1), if σ j.castSucc = σ j.succ then 0 else -(1/2)) + if per then (if σ (Fin.last (n+1)) = σ 0 then 0 else -(1/2)) else 0

theorem dw_abs (per : Bool) (n : ℕ) (σ : Conf (n+2)) : |dw per n σ| ≤ ((n+2 : ℕ) : ℝ) / 2 := by
  have h1 : ∀ p : Prop, [Decidable p] → -(1/2 : ℝ) ≤ (if p then 0 else -(1/2)) ∧ (if p then (0:ℝ) else -(1/2)) ≤ 0 := fun p _ => by
    split <;> norm_num
  have h2 : -((n+1 : ℕ) : ℝ) / 2 ≤ ∑ j : Fin (n+1), (if σ j.castSucc = σ j.succ then (0:ℝ) else -(1/2)) := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun j : Fin (n+1) => if σ j.castSucc = σ j.succ then (0:ℝ) else -(1/2)) (-(1/2))
      fun j _ => (h1 _).1
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have h3 : ∑ j : Fin (n+1), (if σ j.castSucc = σ j.succ then (0:ℝ) else -(1/2)) ≤ 0 := Finset.sum_nonpos fun j _ => (h1 _).2
  have h4 : -(1/2 : ℝ) ≤ (if per then (if σ (Fin.last (n+1)) = σ 0 then 0 else -(1/2)) else 0) ∧
      (if per then (if σ (Fin.last (n+1)) = σ 0 then (0:ℝ) else -(1/2)) else 0) ≤ 0 := by
    cases per
    · norm_num
    · exact h1 _
  unfold dw
  push_cast at h2 ⊢
  rw [abs_le]; constructor <;> linarith [h4.1, h4.2]

theorem dw_diag (per : Bool) (n : ℕ) : (∑ j : Fin (n+1), zz j.castSucc j.succ) + (if per then zz (Fin.last (n+1)) 0 else 0) =
    Matrix.diagonal fun σ => ((dw per n σ : ℝ) : ℂ) := by
  have h : ∀ j k : Fin (n+2), zz j k = Matrix.diagonal fun σ => (((if σ j = σ k then 0 else -(1/2) : ℝ)) : ℂ) := zz_diag
  ext σ τ
  rw [Matrix.add_apply, Matrix.sum_apply]
  by_cases e : σ = τ
  · subst e
    rw [Matrix.diagonal_apply_eq]
    unfold dw
    rw [Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [h, Matrix.diagonal_apply_eq]
    · cases per
      · exact Complex.ofReal_zero.symm
      · change zz (Fin.last (n+1)) 0 σ σ = _
        rw [h, Matrix.diagonal_apply_eq]; rfl
  · rw [Matrix.diagonal_apply_ne _ e]
    have h1 : ∀ j k : Fin (n+2), zz j k σ τ = 0 := fun j k => by rw [h, Matrix.diagonal_apply_ne _ e]
    rw [Finset.sum_eq_zero fun j _ => h1 _ _, zero_add]
    cases per
    · rfl
    · exact h1 _ _

theorem bond_sub (Δ Δ' φ : ℝ) (j k : Fin n) : bond Δ φ j k = bond Δ' φ j k + ((Δ - Δ' : ℝ) : ℂ) • zz j k := by
  unfold bond zz
  rw [Complex.ofReal_sub, sub_smul]; abel

/-- The exponent -b𝐇 + z(N - L/2). -/
def expo (J h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) : Matrix (Conf (n+2)) (Conf (n+2)) ℂ :=
  (-b : ℂ) • bH J h hL hR Δ φ per n + (z : ℂ) • num (n+2)

variable {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool)

theorem physH_sub (J Δ Δ' : ℝ) (n : ℕ) : physH J h hL hR Δ φ per n = physH J h hL hR Δ' φ per n +
    ((J * (Δ - Δ') : ℝ) : ℂ) • Matrix.diagonal fun σ => ((dw per n σ : ℝ) : ℂ) := by
  rw [← dw_diag]
  unfold physH
  rw [Finset.sum_congr rfl fun j _ => bond_sub Δ Δ' 0 (Fin.castSucc j) j.succ, Finset.sum_add_distrib, ← Finset.smul_sum]
  cases per
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Complex.ofReal_mul, mul_smul, smul_add]; abel
  · simp only [↓reduceIte]
    rw [bond_sub Δ Δ' φ, Complex.ofReal_mul, mul_smul, smul_add, smul_add, smul_add, smul_add]; abel

include hJ in
theorem expo_sub (Δ Δ' b z : ℝ) (n : ℕ) : expo J h hL hR φ per Δ b z n - expo J h hL hR φ per Δ' b z n =
    ((2 * b * (Δ - Δ') : ℝ) : ℂ) • Matrix.diagonal fun σ => ((dw per n σ : ℝ) : ℂ) := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  unfold expo bH
  rw [physH_sub h hL hR φ per J Δ Δ' n, add_sub_add_right_eq_sub, ← smul_sub, ← smul_sub, smul_smul]
  have e : physH J h hL hR Δ' φ per n + ((J * (Δ - Δ') : ℝ) : ℂ) • (Matrix.diagonal fun σ => ((dw per n σ : ℝ) : ℂ)) - (h : ℂ) • num (n+2) -
      (physH J h hL hR Δ' φ per n - (h : ℂ) • num (n+2)) = ((J * (Δ - Δ') : ℝ) : ℂ) • Matrix.diagonal fun σ => ((dw per n σ : ℝ) : ℂ) := by abel
  rw [e, smul_smul]
  congr 1
  push_cast
  field_simp

theorem expo_herm (J Δ b z : ℝ) (n : ℕ) : (expo J h hL hR φ per Δ b z n).IsHermitian := by
  unfold expo bH
  have e1 : (-b : ℂ) = ((-b : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (-2 / J : ℂ) = ((-2 / J : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2]
  exact (smul_herm _ (smul_herm _ ((physH_herm J h hL hR Δ φ per n).sub (smul_herm h (num_herm _))))).add (smul_herm z (num_herm _))

theorem diag_quad {N : Type*} [Fintype N] [DecidableEq N] (d : N → ℝ) (c : ℝ) {C : ℝ} (hd : ∀ i, |d i| ≤ C) (v : N → ℂ) :
    |(star v ⬝ᵥ (((c : ℂ) • Matrix.diagonal fun i => (d i : ℂ)) *ᵥ v)).re| ≤ |c| * C * (star v ⬝ᵥ v).re := by
  have e1 : (star v ⬝ᵥ (((c : ℂ) • Matrix.diagonal fun i => (d i : ℂ)) *ᵥ v)).re = ∑ i, c * d i * ‖v i‖ ^ 2 := by
    have : star v ⬝ᵥ (((c : ℂ) • Matrix.diagonal fun i => (d i : ℂ)) *ᵥ v) = ((∑ i, c * d i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, dotProduct_smul]
      unfold dotProduct
      rw [Finset.smul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_diagonal, smul_eq_mul, ← Complex.conj_mul']
      change _ * ((starRingEnd ℂ) (v i) * _) = _
      ring
    rw [this, Complex.ofReal_re]
  have e2 : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    have : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      unfold dotProduct
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [← Complex.conj_mul']; rfl
    rw [this, Complex.ofReal_re]
  rw [e1, e2, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)) (by positivity)

include hJ in
/-- **The change of the free energy with the anisotropy**: |log Z_L(Δ) - log Z_L(Δ')| ≤ |b||Δ-Δ'| L for every length L = n+2, all boundary
terms and all fields. -/
theorem log_Z_lip (Δ Δ' b z : ℝ) (n : ℕ) :
    |Real.log (Zp J h hL hR φ per Δ b z n) - Real.log (Zp J h hL hR φ per Δ' b z n)| ≤ |b| * |Δ - Δ'| * (n+2 : ℕ) := by
  refine log_trace_exp (expo_herm h hL hR φ per J Δ b z n) (expo_herm h hL hR φ per J Δ' b z n) fun v => ?_
  rw [expo_sub hJ]
  refine (diag_quad _ _ (dw_abs per n) v).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]; ring

/-- L⁻¹ log Z_L, L = n+2. -/
def freeE (J h hL hR φ : ℝ) (per : Bool) (Δ b z : ℝ) (n : ℕ) : ℝ := Real.log (Zp J h hL hR φ per Δ b z n) / (n+2 : ℕ)

include hJ in
theorem freeE_lip (Δ Δ' b z : ℝ) (n : ℕ) :
    |freeE J h hL hR φ per Δ b z n - freeE J h hL hR φ per Δ' b z n| ≤ |b| * |Δ - Δ'| := by
  have h0 : (0:ℝ) < (n+2 : ℕ) := by positivity
  unfold freeE
  rw [← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  exact log_Z_lip hJ h hL hR φ per Δ Δ' b z n

include hJ in
/-- The pressure p(b,z) = lim L⁻¹ log Z_L is Lipschitz in Δ with the constant |b|. -/
theorem pressure_lip {Δ Δ' b z p p' : ℝ} (h1 : Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 p))
    (h2 : Tendsto (freeE J h hL hR φ per Δ' b z) atTop (𝓝 p')) : |p - p'| ≤ |b| * |Δ - Δ'| :=
  le_of_tendsto (h1.sub h2).abs (Eventually.of_forall fun n => freeE_lip hJ h hL hR φ per Δ Δ' b z n)

include hJ in
/-- **From rational to all angles.**  If at every rational angle 0 < α ≤ 1/2 the free energy per site L⁻¹ log Z_L of the chain with Δ = cos πα tends
to the function P of (4.27), then it does so at every angle 0 < α ≤ 1/2.  Boundary terms, twist and fields are arbitrary and fixed. -/
theorem pressure_all {b z : ℝ} (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α →
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)))
    {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) : Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) := by
  by_cases hi : Irrational α
  swap
  · exact hr α h0 h1 hi
  have h2 : α < 1/2 := lt_of_le_of_ne h1 fun e => by
    refine hi ⟨1/2, ?_⟩
    rw [e]; push_cast; rfl
  have hd : Dense {x : ℝ | ¬ Irrational x} := by
    refine Rat.denseRange_cast.mono ?_
    rintro x ⟨q, rfl⟩
    exact Rat.not_irrational q
  obtain ⟨a, h3, h4⟩ := mem_closure_iff_seq_limit.1 (hd.open_subset_closure_inter isOpen_Ioo ⟨h0, h2⟩ :
    α ∈ closure (Ioo 0 (1/2) ∩ {x : ℝ | ¬ Irrational x}))
  have h5 := (Plane.irrational_limit h0 h1 hi (fun n => (h3 n).1.1) (fun n => (h3 n).1.2.le) h4
    (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := z))).2.2.1
  have h6 : Tendsto (fun k => |b| * |Real.cos (π * α) - Real.cos (π * a k)|) atTop (𝓝 0) := by
    have hc : Continuous fun x : ℝ => |b| * |Real.cos (π * α) - Real.cos (π * x)| := by fun_prop
    have h61 : Tendsto (fun k => |b| * |Real.cos (π * α) - Real.cos (π * a k)|) atTop
        (𝓝 (|b| * |Real.cos (π * α) - Real.cos (π * α)|)) := (hc.tendsto α).comp h4
    rwa [sub_self, abs_zero, mul_zero] at h61
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, h7, h8⟩ := ((h6.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).and
    (Metric.tendsto_nhds.1 h5 (ε/3) (by positivity))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hr (a k) (h3 k).1.1 (h3 k).1.2.le (h3 k).2) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := freeE_lip hJ h hL hR φ per (Real.cos (π * α)) (Real.cos (π * a k)) b z n
  have e2 := hN n hn
  rw [Real.dist_eq] at e2 h8 ⊢
  rw [abs_lt] at e2 h8 ⊢
  rw [abs_le] at e1
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h8.1, h8.2]

#print axioms log_trace_exp
#print axioms physH_herm
#print axioms log_Z_lip
#print axioms pressure_lip
#print axioms pressure_all
end XXZ.AnnalsGibbs.TBA.Chain
end
