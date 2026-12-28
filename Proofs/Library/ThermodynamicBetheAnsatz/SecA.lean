import AnnalsGibbs.ClaudeTBAConc
import AnnalsGibbs.ClaudeTBACount

/-!
Neighbouring sectors (third identity of (1.7), 03_gibbs.tex).  Let φ_i be joint eigenvectors of a Hamiltonian A and of N, with
the eigenvalues E_i and M_i, and let S_j lower the spin at the site j.  The numbers w_{ki} = Σ_j|⟨φ_k,S_jφ_i⟩|² vanish unless
M_k = M_i + 1, and Σ_k w_{ki} = n - M_i, Σ_i w_{ki} = M_k, Σ_k w_{ki}(E_k - E_i) = ⟨φ_i,Σ_j S_j^*[A,S_j]φ_i⟩.  The last number is
at most D = Cn for a sum of local terms.  By convexity of the exponential
(n-m) e^{-|b|D/(n-m)} Z_m ≤ (m+1) Z_{m+1} for Z_m = Tr_{N=m} e^{-bA}, and raising a spin gives the reverse inequality.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### Row and column sums -/

section RC
variable {ι : Type*} [Fintype ι]

/-- All row sums and all column sums of |X| are at most c. -/
def RC (c : ℝ) (X : Matrix ι ι ℂ) : Prop := (∀ σ, ∑ τ, ‖X σ τ‖ ≤ c) ∧ ∀ τ, ∑ σ, ‖X σ τ‖ ≤ c

theorem RC.mono {c c' : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) (hc : c ≤ c') : RC c' X :=
  ⟨fun σ => (h.1 σ).trans hc, fun τ => (h.2 τ).trans hc⟩

theorem RC.adj {c : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) : RC c Xᴴ := by
  have e : ∀ σ τ, ‖Xᴴ σ τ‖ = ‖X τ σ‖ := fun σ τ => by rw [Matrix.conjTranspose_apply, norm_star]
  exact ⟨fun σ => by rw [Finset.sum_congr rfl fun τ _ => e σ τ]; exact h.2 σ,
    fun τ => by rw [Finset.sum_congr rfl fun σ _ => e σ τ]; exact h.1 τ⟩

theorem RC.zero : RC 0 (0 : Matrix ι ι ℂ) := by
  constructor <;> intro σ <;> exact le_of_eq (Finset.sum_eq_zero fun τ _ => norm_zero)

theorem RC.add {c c' : ℝ} {X Y : Matrix ι ι ℂ} (h : RC c X) (h' : RC c' Y) : RC (c + c') (X + Y) :=
  ⟨fun σ => ((Finset.sum_le_sum fun τ _ => norm_add_le (X σ τ) (Y σ τ)).trans_eq Finset.sum_add_distrib).trans (add_le_add (h.1 σ) (h'.1 σ)),
    fun τ => ((Finset.sum_le_sum fun σ _ => norm_add_le (X σ τ) (Y σ τ)).trans_eq Finset.sum_add_distrib).trans (add_le_add (h.2 τ) (h'.2 τ))⟩

theorem RC.smul {c : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) (a : ℂ) : RC (‖a‖ * c) (a • X) := by
  have e : ∀ σ τ, ‖(a • X) σ τ‖ = ‖a‖ * ‖X σ τ‖ := fun σ τ => norm_mul _ _
  constructor
  · intro σ
    rw [Finset.sum_congr rfl fun τ _ => e σ τ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 σ) (norm_nonneg _)
  · intro τ
    rw [Finset.sum_congr rfl fun σ _ => e σ τ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 τ) (norm_nonneg _)

theorem RC.neg {c : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) : RC c (-X) := by
  have := h.smul (-1)
  rwa [norm_neg, norm_one, one_mul, neg_one_smul] at this

theorem RC.sub {c c' : ℝ} {X Y : Matrix ι ι ℂ} (h : RC c X) (h' : RC c' Y) : RC (c + c') (X - Y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem RC.sum {κ : Type*} (s : Finset κ) {c : κ → ℝ} {X : κ → Matrix ι ι ℂ} (h : ∀ k ∈ s, RC (c k) (X k)) :
    RC (∑ k ∈ s, c k) (∑ k ∈ s, X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RC.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem RC.mul {c c' : ℝ} (hc' : 0 ≤ c') {X Y : Matrix ι ι ℂ} (h : RC c X) (h' : RC c' Y) : RC (c * c') (X * Y) := by
  have row : ∀ {c c' : ℝ} {X Y : Matrix ι ι ℂ}, 0 ≤ c' → (∀ σ, ∑ τ, ‖X σ τ‖ ≤ c) → (∀ σ, ∑ τ, ‖Y σ τ‖ ≤ c') →
      ∀ σ, ∑ τ, ‖(X * Y) σ τ‖ ≤ c * c' := fun {c c' X Y} h0 h1 h2 σ => by
    calc ∑ τ, ‖(X * Y) σ τ‖ ≤ ∑ τ, ∑ ρ, ‖X σ ρ‖ * ‖Y ρ τ‖ := Finset.sum_le_sum fun τ _ => by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => (norm_mul _ _).le)
      _ = ∑ ρ, ‖X σ ρ‖ * ∑ τ, ‖Y ρ τ‖ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ρ, ‖X σ ρ‖ * c' := Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h2 ρ) (norm_nonneg _)
      _ = (∑ ρ, ‖X σ ρ‖) * c' := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 σ) h0
  refine ⟨row hc' h.1 h'.1, fun τ => ?_⟩
  have h0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (h.1 τ)
  have := row (X := Yᴴ) (Y := Xᴴ) h0 h'.adj.1 h.adj.1 τ
  rw [← Matrix.conjTranspose_mul] at this
  rw [mul_comm c' c] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) this
  rw [Matrix.conjTranspose_apply, norm_star]

/-- The quadratic form is bounded by c. -/
theorem RC.form {c : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) (v : ι → ℂ) : ‖star v ⬝ᵥ (X *ᵥ v)‖ ≤ c * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ‖star v ⬝ᵥ (X *ᵥ v)‖ ≤ ∑ σ, ∑ τ, (‖X σ τ‖ * ‖v σ‖ ^ 2 + ‖X σ τ‖ * ‖v τ‖ ^ 2) / 2 := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
    unfold Matrix.mulVec dotProduct
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [norm_mul]
    have h2 : 2 * (‖v σ‖ * ‖v τ‖) ≤ ‖v σ‖ ^ 2 + ‖v τ‖ ^ 2 := by nlinarith [sq_nonneg (‖v σ‖ - ‖v τ‖)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (X σ τ))]
  refine h1.trans ?_
  have h3 : ∑ σ, ∑ τ, (‖X σ τ‖ * ‖v σ‖ ^ 2 + ‖X σ τ‖ * ‖v τ‖ ^ 2) / 2 =
      (∑ σ, (∑ τ, ‖X σ τ‖) * ‖v σ‖ ^ 2 + ∑ τ, (∑ σ, ‖X σ τ‖) * ‖v τ‖ ^ 2) / 2 := by
    have e1 : ∑ τ, (∑ σ, ‖X σ τ‖) * ‖v τ‖ ^ 2 = ∑ σ, ∑ τ, ‖X σ τ‖ * ‖v τ‖ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun τ _ => Finset.sum_mul _ _ _
    rw [e1, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [h3, Finset.mul_sum]
  have h4 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => mul_le_mul_of_nonneg_right (h.1 σ) (sq_nonneg ‖v σ‖)
  have h5 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => mul_le_mul_of_nonneg_right (h.2 τ) (sq_nonneg ‖v τ‖)
  linarith

/-- A diagonal entry in an orthonormal basis. -/
theorem RC.entry [DecidableEq ι] {c : ℝ} {X U : Matrix ι ι ℂ} (h : RC c X) (u : Uᴴ * U = 1) (i : ι) : ‖(Uᴴ * X * U) i i‖ ≤ c := by
  have e2 : (Uᴴ * X * U) i i = star (fun j => U j i) ⬝ᵥ (X *ᵥ fun j => U j i) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have e3 : ∑ j, ‖U j i‖ ^ 2 = 1 := by
    have e := congrFun (congrFun u i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    have e4 : ((∑ j, ‖U j i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← e]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
    exact_mod_cast e4
  have := h.form fun j => U j i
  rwa [e3, mul_one, ← e2] at this

end RC

/-! ### The inequality for the sums over two sectors -/

/-- If w has the column sums P on S, the row sums Q on S' and relates S to S' only, and if the energy differences weighted with w are at
most D, then P e^{-|b|D/P} Σ_{i∈S} e^{-bE_i} ≤ Q Σ_{k∈S'} e^{-bE_k}. -/
theorem step_bound {κ : Type*} [Fintype κ] {w : κ → κ → ℝ} (hw : ∀ k i, 0 ≤ w k i) {E : κ → ℝ} {S S' : Finset κ} {P Q D : ℝ} (b : ℝ)
    (hP : 0 < P) (h1 : ∀ i ∈ S, ∑ k, w k i = P) (h2 : ∀ k ∈ S', ∑ i, w k i = Q) (h3 : ∀ k i, w k i ≠ 0 → (k ∈ S' ↔ i ∈ S))
    (h4 : ∀ i ∈ S, |∑ k, w k i * (E k - E i)| ≤ D) :
    P * Real.exp (-(|b| * D / P)) * wsum b E S ≤ Q * wsum b E S' := by
  have e1 : Q * wsum b E S' = ∑ i ∈ S, ∑ k, w k i * Real.exp (-b * E k) := by
    unfold wsum
    rw [Finset.mul_sum]
    have a1 : ∀ k ∈ S', Q * Real.exp (-b * E k) = ∑ i ∈ S, w k i * Real.exp (-b * E k) := fun k hk => by
      rw [← h2 k hk, Finset.sum_mul]
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
      by_contra h
      exact hi ((h3 k i (left_ne_zero_of_mul h)).1 hk)
    rw [Finset.sum_congr rfl a1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_subset (Finset.subset_univ S') fun k _ hk => ?_
    by_contra h
    exact hk ((h3 k i (left_ne_zero_of_mul h)).2 hi)
  rw [e1]
  unfold wsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  set c := |b| * D / P with hc
  have h5 : ∀ k, w k i * (Real.exp (-c) * Real.exp (-b * E i) * (1 + c - b * (E k - E i))) ≤ w k i * Real.exp (-b * E k) := fun k => by
    refine mul_le_mul_of_nonneg_left ?_ (hw k i)
    have h6 := Real.add_one_le_exp (c - b * (E k - E i))
    have h7 : Real.exp (-b * E k) = Real.exp (-c) * Real.exp (-b * E i) * Real.exp (c - b * (E k - E i)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h7]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => h5 k)
  have h8 : ∑ k, w k i * (Real.exp (-c) * Real.exp (-b * E i) * (1 + c - b * (E k - E i))) =
      Real.exp (-c) * Real.exp (-b * E i) * (P * (1 + c) - b * ∑ k, w k i * (E k - E i)) := by
    rw [← h1 i hi, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h8]
  have h9 : b * ∑ k, w k i * (E k - E i) ≤ |b| * D :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h4 i hi) (abs_nonneg _))
  have h10 : P * c = |b| * D := by rw [hc]; field_simp
  have h11 : P ≤ P * (1 + c) - b * ∑ k, w k i * (E k - E i) := by rw [mul_add, h10]; linarith
  calc P * Real.exp (-c) * Real.exp (-b * E i) = Real.exp (-c) * Real.exp (-b * E i) * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h11 (by positivity)

/-! ### Transition weights in a joint eigenbasis -/

section Weights
variable {n : ℕ}

/-- Σ_j S_j^*[T,S_j]. -/
def com (S : Fin n → Matrix (Conf n) (Conf n) ℂ) (T : Matrix (Conf n) (Conf n) ℂ) : Matrix (Conf n) (Conf n) ℂ :=
  ∑ j, (S j)ᴴ * (T * S j - S j * T)

variable {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (S : Fin n → Matrix (Conf n) (Conf n) ℂ)

/-- w_{ki} = Σ_j |⟨φ_k,S_jφ_i⟩|². -/
def trans (k i : Conf n) : ℝ := ∑ j, ‖(B.Uᴴ * S j * B.U) k i‖ ^ 2

theorem trans_nonneg (k i : Conf n) : 0 ≤ trans B S k i := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem unit' : B.U * B.Uᴴ = 1 := mul_eq_one_comm.1 B.unit

theorem conj_adj (j : Fin n) : (B.Uᴴ * S j * B.U)ᴴ = B.Uᴴ * (S j)ᴴ * B.U := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conj_mul (X Y : Matrix (Conf n) (Conf n) ℂ) : (B.Uᴴ * X * B.U) * (B.Uᴴ * Y * B.U) = B.Uᴴ * (X * Y) * B.U := by
  calc (B.Uᴴ * X * B.U) * (B.Uᴴ * Y * B.U) = B.Uᴴ * X * (B.U * B.Uᴴ) * Y * B.U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [unit' B, Matrix.mul_one, Matrix.mul_assoc B.Uᴴ X Y]

theorem conj_A : B.Uᴴ * A * B.U = Matrix.diagonal fun i => ((B.E i : ℝ) : ℂ) := by
  rw [Matrix.mul_assoc, B.hE, ← Matrix.mul_assoc, B.unit, Matrix.one_mul]

theorem conj_num : B.Uᴴ * num n * B.U = Matrix.diagonal fun i => ((((B.M i : ℕ) : ℝ) - (n:ℝ)/2 : ℝ) : ℂ) := by
  rw [Matrix.mul_assoc, B.hM, ← Matrix.mul_assoc, B.unit, Matrix.one_mul]

/-- The sums of the weights over the first index. -/
theorem trans_col {s : ℝ} (h : ∑ j, (S j)ᴴ * S j = ((n:ℝ)/2 : ℝ) • (1 : Matrix (Conf n) (Conf n) ℂ) + (s : ℂ) • num n) (i : Conf n) :
    ∑ k, trans B S k i = (n:ℝ)/2 + s * ((B.M i : ℝ) - (n:ℝ)/2) := by
  have h1 : (∑ j, (B.Uᴴ * S j * B.U)ᴴ * (B.Uᴴ * S j * B.U)) i i = (((n:ℝ)/2 + s * ((B.M i : ℝ) - (n:ℝ)/2) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun j _ => by rw [conj_adj, conj_mul B], ← Finset.sum_mul, ← Finset.mul_sum, h, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, B.unit, Matrix.mul_smul, Matrix.smul_mul, conj_num,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    push_cast
    simp
  have h2 : (∑ j, (B.Uᴴ * S j * B.U)ᴴ * (B.Uᴴ * S j * B.U)) i i = ((∑ k, trans B S k i : ℝ) : ℂ) := by
    unfold trans
    rw [Matrix.sum_apply, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
  rw [h2] at h1
  exact_mod_cast h1

/-- The sums of the weights over the second index. -/
theorem trans_row {s : ℝ} (h : ∑ j, S j * (S j)ᴴ = ((n:ℝ)/2 : ℝ) • (1 : Matrix (Conf n) (Conf n) ℂ) + (s : ℂ) • num n) (k : Conf n) :
    ∑ i, trans B S k i = (n:ℝ)/2 + s * ((B.M k : ℝ) - (n:ℝ)/2) := by
  have h1 := trans_col B (fun j => (S j)ᴴ) (s := s) (by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.conjTranspose_conjTranspose]) k
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold trans
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_adj, Matrix.conjTranspose_apply, norm_star]

/-- The weights connect neighbouring sectors only. -/
theorem trans_ne {s : ℝ} (h : ∀ j, num n * S j - S j * num n = (s : ℂ) • S j) {k i : Conf n} (hw : trans B S k i ≠ 0) :
    (B.M k : ℝ) = B.M i + s := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h0 : (B.Uᴴ * S j * B.U) k i ≠ 0 := fun h0 => hj (by rw [h0, norm_zero]; norm_num)
  have h1 : (B.Uᴴ * num n * B.U) * (B.Uᴴ * S j * B.U) - (B.Uᴴ * S j * B.U) * (B.Uᴴ * num n * B.U) = (s : ℂ) • (B.Uᴴ * S j * B.U) := by
    rw [conj_mul B, conj_mul B, ← Matrix.sub_mul, ← Matrix.mul_sub, h, Matrix.mul_smul, Matrix.smul_mul]
  have h2 := congrFun (congrFun h1 k) i
  rw [conj_num, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm _ (_ : ℂ),
    ← mul_sub, mul_comm (s : ℂ)] at h2
  have h3 := mul_left_cancel₀ h0 h2
  have h4 : ((B.M k : ℝ) - (n:ℝ)/2) - ((B.M i : ℝ) - (n:ℝ)/2) = s := by exact_mod_cast h3
  linarith

/-- The weighted energy differences. -/
theorem trans_energy {D : ℝ} (h : RC D (com S A)) (i : Conf n) : |∑ k, trans B S k i * (B.E k - B.E i)| ≤ D := by
  have h1 : B.Uᴴ * com S A * B.U = ∑ j, ((B.Uᴴ * S j * B.U)ᴴ * ((B.Uᴴ * A * B.U) * (B.Uᴴ * S j * B.U) -
      (B.Uᴴ * S j * B.U) * (B.Uᴴ * A * B.U))) := by
    unfold com
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_adj, conj_mul B, conj_mul B, ← Matrix.sub_mul, ← Matrix.mul_sub, conj_mul B]
  have h2 : (B.Uᴴ * com S A * B.U) i i = ((∑ k, trans B S k i * (B.E k - B.E i) : ℝ) : ℂ) := by
    rw [h1, Matrix.sum_apply]
    unfold trans
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conj_A, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ← Complex.conj_mul']
    change (starRingEnd ℂ) _ * _ = _
    ring
  have h3 := h.entry B.unit i
  rwa [h2, Complex.norm_real, Real.norm_eq_abs] at h3

end Weights

#print axioms step_bound
#print axioms trans_energy
#print axioms trans_ne

end XXZ.AnnalsGibbs.TBA.Chain
