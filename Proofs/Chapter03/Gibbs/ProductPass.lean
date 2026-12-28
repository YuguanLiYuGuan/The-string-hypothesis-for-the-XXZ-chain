import AnnalsGibbs.Product
import Paper117B.Periodic

/-!
Section 3, Lemma 3.1. In the regular hyperbolic case D=M+2,
the quotient acts in the coordinates of Spin.quotientMap.
Pass.estimate uses the explicit trigonometric assumptions of Line.Valid.
We allow both orders and in fact arbitrary permutations of the sites.
The scalar removed from the product is G_D to the power n.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Matrix Filter Finset Real
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line Paper117B.Periodic
set_option maxHeartbeats 750000

variable {M n : ℕ} {η v : ℂ} {b : Bool} {a x t : ℝ}

abbrev Index (M : ℕ) := Fin (M+1) × Fin (M+3)
abbrev Physical (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- Auxiliary action for the physical word (x,y), normalized as in K. -/
def action (m : ℕ) (η v : ℂ) (x y : Bits n) (A : EndSpace m) :=
  ((scalar m η v)^n)⁻¹ • word m η v x y A

theorem scalar_invariant (hg : scalar M η v ≠ 0) (x y : Bits n) (c : ℂ) :
    action M η v x y (c • 1) = ((1 : Physical n) x y) • (c • (1:EndSpace M)) := by
  rw [action, map_smul, word_one, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Quotient entry with G_D removed, for a prescribed ordering of sites. -/
def entry (M : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Index M) : Physical n :=
  ((scalar (M+1) η v)^n)⁻¹ •
    (row M η (v+η) p i.1 j.1 * row (M+2) η v p i.2 j.2)

theorem entry_quotient (hp : Regular (M+1) η) (hs : S η v (M+1) ≠ 0)
    (p : Equiv.Perm (Fin n)) (x y : Bits n) (A : EndSpace (M+1)) :
    (Matrix.of fun i j => entry M η v p i j x y) *ᵥ quotientMap (M+1) η A =
      quotientMap (M+1) η (action (M+1) η v (words p x) (words p y) A) := by
  have he : (Matrix.of fun i j => entry M η v p i j x y) =
      ((scalar (M+1) η v)^n)⁻¹ • combined M (M+2) η v (words p x) (words p y) := by
    ext i j
    rw [Matrix.of_apply,entry,Matrix.smul_apply,paired]
    rfl
  rw [he, Matrix.smul_mulVec, combined_quotient hp hs, action, map_smul]

def meanSq (A : Physical n) := square A / 2^n

theorem meanSq_adjoint (A : Physical n) : meanSq Aᴴ = meanSq A := by
  rw [meanSq,meanSq,square_trace,square_trace,conjTranspose_conjTranspose,trace_mul_comm]

theorem meanSq_normalize (A : Physical n) (M : ℕ) (η v : ℂ) :
    meanSq (((scalar M η v)^n)⁻¹ • A) = square A / factor M η v ^ n := by
  simp only [meanSq, square, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow,
    mul_pow, ← Finset.mul_sum, inv_pow, factor]
  rw [pow_right_comm, inv_mul_eq_div, div_div, mul_comm _ ((2:ℝ)^n)]

theorem geometric_blocks {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (hr' : r < 1) (hn : 0 < N) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n : ℕ, r^(n/N) ≤ B * exp (-γ*n) := by
  apply decay_of_cut (C:=1) (fun n => pow_nonneg hr _) one_pos
  · intro n d
    rw [one_mul, ← pow_add]
    exact pow_le_pow_of_le_one hr hr'.le Nat.div_add_div_le_add_div
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp
    (Nat.tendsto_div_const_atTop hn.ne')

/-- Hilbert--Schmidt bound for every normalized quotient entry, locally
uniform in the angle and in both spectral coordinates. -/
theorem local_meanSq {T : Type} [TopologicalSpace T] {α u y : T → ℝ}
    (ha : Continuous α) (hu : Continuous u) (hy : Continuous y)
    (h : ∀ z, Valid (M+1) b (α z) (y z)) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) (i j : Index M),
      meanSq (entry M (anisotropy (α z)) (point (M+1) b (α z) (u z) (y z)) p i j)
        ≤ B * exp (-γ*n) := by
  obtain ⟨C,r,hC,hr,hr',he⟩ := Pass.estimate ha hu hy h hx s
  obtain ⟨B,γ,hB,hγ,hg⟩ := geometric_blocks (N:=3*(M+1)) hr hr' (by omega)
  refine ⟨(C+1)*B,γ,by positivity,hγ,he.mono ?_⟩
  intro z hz n p i j
  have hη : (anisotropy (α z)).re = 0 := by simp [anisotropy]
  have hv : (point (M+1) b (α z) (u z) (y z)).re ≠ 0 := by
    rw [point_re]
    exact div_ne_zero (hx z) two_ne_zero
  rw [entry,meanSq_normalize,div_le_iff₀ (pow_pos (factor_pos (M+1) hη hv) n)]
  refine (hz n p i.1 j.1 i.2 j.2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_pos (factor_pos (M+1) hη hv) n).le
  rw [mul_assoc (C+1)]
  exact mul_le_mul (by linarith) (hg n) (pow_nonneg hr _) (by positivity)

theorem actual_meanSq (h : Valid (M+1) b a t) (hx : x ≠ 0) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n (p : Equiv.Perm (Fin n)) (i j : Index M),
      meanSq (entry M (anisotropy a) (point (M+1) b a x t) p i j) ≤ B * exp (-γ*n) := by
  obtain ⟨B,γ,hB,hγ,he⟩ := local_meanSq continuous_const continuous_const continuous_const
    (fun _ : Unit => h) (fun _ => hx) ()
  exact ⟨B,γ,hB,hγ,he.self_of_nhds⟩

#print axioms scalar_invariant
#print axioms entry_quotient
#print axioms meanSq_adjoint
#print axioms meanSq_normalize
#print axioms geometric_blocks
#print axioms local_meanSq
#print axioms actual_meanSq
end XXZ.AnnalsGibbs.Product
end
