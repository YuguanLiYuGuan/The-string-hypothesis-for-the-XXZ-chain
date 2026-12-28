import AnnalsGibbs.SpinSupport
import StringsIX.VarIXTrace

/-!
Operators of a finite spin chain that act on a given set of sites, and the normalized trace over the first sites.

Everything takes place in one matrix algebra `Physical N`.  `Supp s Z` says that Z commutes with the matrix units of all sites
outside s.  `low m` averages over the matrix units of the sites 0, ..., m-1.  It is a unital positive map, it preserves the trace,
its values act on the sites ≥ m, and operators on these sites can be taken out of it on both sides.  On operators of the sites < m
it is the normalized trace (`low_scalar`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ}

/-- Z is an operator on the sites of s. -/
def Supp (s : Set ℕ) (Z : Physical N) : Prop := ∀ i, i ∉ s → ∀ a b, Commute Z (E N i a b)

namespace Supp
variable {s t : Set ℕ} {X Y Z : Physical N}

theorem mono (h : s ⊆ t) (hZ : Supp s Z) : Supp t Z := fun i hi => hZ i fun hs => hi (h hs)

theorem right {m k : ℕ} (h : k ≤ m) (hZ : Supp {i | m ≤ i} Z) : Supp {i | k ≤ i} Z :=
  fun i hi => hZ i fun hs => hi (le_trans h hs)

theorem left {m k : ℕ} (h : k ≤ m) (hZ : Supp {i | i < k} Z) : Supp {i | i < m} Z :=
  fun i hi => hZ i fun hs => hi (lt_of_lt_of_le hs h)

theorem scalar (c : ℂ) : Supp s (c • (1 : Physical N)) := fun _ _ _ _ => (Commute.one_left _).smul_left c

theorem one : Supp s (1 : Physical N) := fun _ _ _ _ => Commute.one_left _

theorem zero : Supp s (0 : Physical N) := fun _ _ _ _ => Commute.zero_left _

theorem add (hX : Supp s X) (hY : Supp s Y) : Supp s (X + Y) := fun i hi a b => (hX i hi a b).add_left (hY i hi a b)

theorem sub (hX : Supp s X) (hY : Supp s Y) : Supp s (X - Y) := fun i hi a b => (hX i hi a b).sub_left (hY i hi a b)

theorem neg (hX : Supp s X) : Supp s (-X) := fun i hi a b => (hX i hi a b).neg_left

theorem mul (hX : Supp s X) (hY : Supp s Y) : Supp s (X * Y) := fun i hi a b => (hX i hi a b).mul_left (hY i hi a b)

theorem smul (hX : Supp s X) (c : ℂ) : Supp s (c • X) := fun i hi a b => (hX i hi a b).smul_left c

theorem rsmul (hX : Supp s X) (c : ℝ) : Supp s (c • X) := fun i hi a b => (hX i hi a b).smul_left c

theorem sum {ι : Type*} {u : Finset ι} {F : ι → Physical N} (h : ∀ k ∈ u, Supp s (F k)) : Supp s (∑ k ∈ u, F k) :=
  fun i hi a b => Commute.sum_left _ _ _ fun k hk => h k hk i hi a b

theorem star (hX : Supp s X) : Supp s (star X) := fun i hi a b => by
  have h := (hX i hi b a).star_star
  rwa [E_star] at h

theorem exp (hX : Supp s X) : Supp s (NormedSpace.exp X) := fun i hi a b => by
  let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
  exact (hX i hi a b).exp_left

theorem half (hX : Supp s X) : Supp s (half X) := (hX.rsmul _).exp

end Supp

/-! ### Matrix units -/

theorem E_top {i : ℕ} (hi : N ≤ i) (a b : Bool) : E N i a b = 1 := by
  have h : ∀ k : Fin N, ¬ k.val = i := fun k => by omega
  unfold E
  rw [← tensor_one N]
  congr 1
  funext k
  exact ite_eq_right (h k)

theorem E_sum {i : ℕ} (hi : i < N) : ∑ a, E N i a a = 1 := by
  ext x y
  simp only [Matrix.sum_apply, E, tensor, Matrix.of_apply]
  have h (a : Bool) : (∏ k : Fin N, (if k.val = i then Matrix.single a a (1:ℂ) else 1) (x k) (y k)) =
      (Matrix.single a a (1:ℂ)) (x ⟨i, hi⟩) (y ⟨i, hi⟩) * ∏ k ∈ univ.erase (⟨i, hi⟩ : Fin N), (1 : Two) (x k) (y k) := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ (⟨i, hi⟩ : Fin N))]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      have : ¬ k.val = i := fun e => (Finset.ne_of_mem_erase hk) (Fin.ext e)
      rw [ite_eq_right this]
  simp_rw [h]
  rw [← Finset.sum_mul]
  have h1 : ∑ a : Bool, (Matrix.single a a (1:ℂ)) (x ⟨i, hi⟩) (y ⟨i, hi⟩) = (1 : Two) (x ⟨i, hi⟩) (y ⟨i, hi⟩) := by
    cases x ⟨i, hi⟩ <;> cases y ⟨i, hi⟩ <;> simp [Matrix.single_apply]
  rw [h1, Finset.mul_prod_erase univ (fun k => (1 : Two) (x k) (y k)) (Finset.mem_univ (⟨i, hi⟩ : Fin N))]
  have h2 := congrFun (congrFun (tensor_one N) x) y
  exact h2

theorem E_mul_ne {i : ℕ} (hi : i < N) {b c : Bool} (h : b ≠ c) (a d : Bool) : E N i a b * E N i c d = 0 := by
  unfold E
  rw [tensor_mul]
  ext x y
  rw [tensor, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin N)) ?_
  simp [Matrix.single_mul_single_of_ne _ _ _ _ h]

theorem E_supp (i : ℕ) (a b : Bool) : Supp {i} (E N i a b) := fun _ hk _ _ => E_commute (fun e => hk e.symm) _ _ _ _

/-- Operators on the two sides of a cut commute. -/
theorem comm_of_sep (p : ℕ) {X Y : Physical N} (hX : Supp {i | i < p} X) (hY : Supp {i | p ≤ i} Y) : Commute X Y := by
  have key : ∀ (n d : ℕ) (h : n + d = N), (∀ i, n ≤ i → i < N → ∀ a b, Commute X (E N i a b)) →
      (∀ i, i < n → ∀ a b, Commute Y (E N i a b)) → Commute X Y := by
    intro n d h h1 h2
    subst h
    obtain ⟨A, hA⟩ := exists_leftPart_of_away (r := false) (X := X)
      (fun q hq hq' => h1 q (by simpa [rightStart] using hq) (by simpa [rightStart] using hq'))
    obtain ⟨B, hB⟩ := exists_rightPart_of_away (r := false) (X := Y)
      (fun q _ hq' => h2 q (by simpa [leftStart] using hq'))
    rw [hA, hB]
    change join false A 1 * join false 1 B = join false 1 B * join false A 1
    rw [join_mul, join_mul, one_mul, mul_one, one_mul, mul_one]
  rcases le_total p N with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    exact key p d hd.symm (fun i hi _ a b => hX i (by simpa using hi) a b) fun i hi a b => hY i (by simpa using hi) a b
  · exact key N 0 rfl (fun i hi hi' => absurd hi' (by omega)) fun i hi a b => hY i (by simp; omega) a b

/-- An operator on no site is a scalar. -/
theorem scalar_of_supp {Z : Physical N} (hZ : ∀ i, i < N → ∀ a b, Commute Z (E N i a b)) :
    Z = (Z.trace / (2:ℂ) ^ N) • (1 : Physical N) := by
  have h0 : Supp {i | i < 0} Z := fun i _ a b => by
    rcases lt_or_ge i N with h | h
    · exact hZ i h a b
    · rw [E_top h]; exact Commute.one_right _
  have h1 : ∀ i j, Commute (Matrix.single i j (1:ℂ)) Z := fun i j =>
    (comm_of_sep 0 h0 (Y := Matrix.single i j (1:ℂ)) fun k hk => absurd (Nat.zero_le k) hk).symm
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 h1
  have h2 : Z = c • (1 : Physical N) := by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h3 : Z.trace = c * 2 ^ N := by
    rw [h2, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    congr 1
    simp [Bits]
  rw [h3, mul_div_assoc, div_self (by positivity), mul_one]
  exact h2

/-! ### The average over the matrix units of one site -/

/-- The normalized trace over the site i, as a map of `Physical N`. -/
def avg (i : ℕ) : Physical N →ₗ[ℂ] Physical N :=
  (2:ℂ)⁻¹ • ∑ a, ∑ b, (LinearMap.mulLeft ℂ (E N i a b)) ∘ₗ (LinearMap.mulRight ℂ (E N i b a))

theorem avg_apply (i : ℕ) (Z : Physical N) : avg i Z = (2:ℂ)⁻¹ • ∑ a, ∑ b, E N i a b * (Z * E N i b a) := by
  simp [avg]

theorem avg_one {i : ℕ} (hi : i < N) : avg i (1 : Physical N) = 1 := by
  rw [avg_apply]
  simp_rw [one_mul, E_mul]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, ← Finset.smul_sum, E_sum hi]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem avg_trace {i : ℕ} (hi : i < N) (Z : Physical N) : (avg i Z).trace = Z.trace := by
  rw [avg_apply, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum]
  have h (a b : Bool) : (E N i a b * (Z * E N i b a)).trace = (Z * E N i b b).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, E_mul]
  simp_rw [h, ← Matrix.trace_sum, ← Finset.mul_sum, E_sum hi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℂ, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_smul]
  norm_num

theorem avg_mul_right {i : ℕ} {Y : Physical N} (hY : ∀ a b, Commute Y (E N i a b)) (Z : Physical N) :
    avg i (Z * Y) = avg i Z * Y := by
  rw [avg_apply, avg_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc Z, (hY b a).eq, mul_assoc, mul_assoc]

theorem avg_mul_left {i : ℕ} {Y : Physical N} (hY : ∀ a b, Commute Y (E N i a b)) (Z : Physical N) :
    avg i (Y * Z) = Y * avg i Z := by
  rw [avg_apply, avg_apply, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc Y, ← mul_assoc, ← (hY a b).eq, mul_assoc]

theorem avg_nonneg (i : ℕ) {Z : Physical N} (hZ : 0 ≤ Z) : 0 ≤ avg i Z := by
  rw [avg_apply]
  have h : (0:ℂ) ≤ (2:ℂ)⁻¹ := by
    rw [show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact real_nonneg (by positivity)
  have h1 : 0 ≤ ∑ a, ∑ b, E N i a b * (Z * E N i b a) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    rw [← mul_assoc, ← E_star N i a b]
    exact star_right_conjugate_nonneg hZ _
  exact (h1.posSemidef.smul h).nonneg

theorem avg_adjoint (i : ℕ) (Z : Physical N) : (avg i Z)ᴴ = avg i Zᴴ := by
  have hE (a b : Bool) : (E N i a b)ᴴ = E N i b a := E_star N i a b
  have h : star ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by simp
  have h1 (a b : Bool) : (E N i a b * (Z * E N i b a))ᴴ = E N i a b * (Zᴴ * E N i b a) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE, hE, Matrix.mul_assoc]
  rw [avg_apply, avg_apply, Matrix.conjTranspose_smul, h, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, h1]

theorem avg_star (i : ℕ) (Z : Physical N) : star (avg i Z) = avg i (star Z) := avg_adjoint i Z

theorem avg_commute {i : ℕ} (hi : i < N) (Z : Physical N) (c d : Bool) : Commute (avg i Z) (E N i c d) := by
  unfold Commute SemiconjBy
  rw [avg_apply, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 (a : Bool) : (∑ b, E N i a b * (Z * E N i b a)) * E N i c d =
      if a = c then ∑ b, E N i c b * (Z * E N i b d) else 0 := by
    split_ifs with h
    · subst h
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, mul_assoc, E_mul]
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun b _ => by rw [mul_assoc, mul_assoc, E_mul_ne hi h, mul_zero, mul_zero]
  have h2 (a : Bool) : E N i c d * (∑ b, E N i a b * (Z * E N i b a)) =
      if a = d then ∑ b, E N i c b * (Z * E N i b d) else 0 := by
    split_ifs with h
    · subst h
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, E_mul]
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [← mul_assoc, E_mul_ne hi (Ne.symm h), zero_mul]
  simp_rw [h1, h2]
  simp

theorem avg_supp {i j : ℕ} (h : j ≠ i) {Z : Physical N} (hZ : ∀ a b, Commute Z (E N j a b)) (c d : Bool) :
    Commute (avg i Z) (E N j c d) := by
  rw [avg_apply]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_) _
  exact (E_commute h.symm _ _ _ _).mul_left ((hZ c d).mul_left (E_commute h.symm _ _ _ _))

/-! ### The normalized trace over the first m sites -/

/-- The normalized trace over the sites 0, ..., m-1. -/
def low : ℕ → (Physical N →ₗ[ℂ] Physical N)
  | 0 => LinearMap.id
  | m+1 => avg m ∘ₗ low m

theorem low_zero (Z : Physical N) : low 0 Z = Z := rfl

theorem low_succ (m : ℕ) (Z : Physical N) : low (m+1) Z = avg m (low m Z) := rfl

theorem low_one : ∀ {m : ℕ}, m ≤ N → low m (1 : Physical N) = 1
  | 0, _ => rfl
  | m+1, h => by rw [low_succ, low_one (by omega), avg_one (by omega)]

theorem low_trace : ∀ {m : ℕ}, m ≤ N → ∀ Z : Physical N, (low m Z).trace = Z.trace
  | 0, _, _ => rfl
  | m+1, h, Z => by rw [low_succ, avg_trace (by omega), low_trace (by omega)]

theorem low_mul_right : ∀ (m : ℕ) {Y : Physical N}, Supp {i | m ≤ i} Y → ∀ Z, low m (Z * Y) = low m Z * Y
  | 0, _, _, _ => rfl
  | m+1, Y, hY, Z => by
    rw [low_succ, low_succ, low_mul_right m (hY.right (Nat.le_succ m)) Z,
      avg_mul_right (hY m (by simp))]

theorem low_mul_left : ∀ (m : ℕ) {Y : Physical N}, Supp {i | m ≤ i} Y → ∀ Z, low m (Y * Z) = Y * low m Z
  | 0, _, _, _ => rfl
  | m+1, Y, hY, Z => by
    rw [low_succ, low_succ, low_mul_left m (hY.right (Nat.le_succ m)) Z,
      avg_mul_left (hY m (by simp))]

theorem low_nonneg : ∀ (m : ℕ) {Z : Physical N}, 0 ≤ Z → 0 ≤ low m Z
  | 0, _, h => h
  | m+1, _, h => by rw [low_succ]; exact avg_nonneg m (low_nonneg m h)

theorem low_star : ∀ (m : ℕ) (Z : Physical N), star (low m Z) = low m (star Z)
  | 0, _ => rfl
  | m+1, Z => by rw [low_succ, low_succ, avg_star, low_star m]

theorem low_commute : ∀ {m i : ℕ}, m ≤ N → i < m → ∀ (Z : Physical N) (a b : Bool), Commute (low m Z) (E N i a b)
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m+1, i, hm, h, Z, a, b => by
    rw [low_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
    · exact avg_supp (by omega) (low_commute (by omega) h1 Z) a b
    · subst h1; exact avg_commute (by omega) _ a b

theorem low_commute_of : ∀ (m : ℕ) {i : ℕ}, m ≤ i → ∀ {Z : Physical N}, (∀ a b, Commute Z (E N i a b)) → ∀ a b,
    Commute (low m Z) (E N i a b)
  | 0, _, _, _, h, a, b => h a b
  | m+1, i, hi, Z, h, a, b => by
    rw [low_succ]
    exact avg_supp (by omega) (low_commute_of m (by omega) h) a b

/-- The trace over the sites < m leaves an operator on the sites ≥ m, and does not enlarge the support to the right. -/
theorem low_supp {m : ℕ} (hm : m ≤ N) (k : ℕ) {Z : Physical N} (hZ : Supp {i | i < k} Z) :
    Supp {i | m ≤ i ∧ i < k} (low m Z) := by
  intro i hi a b
  rcases lt_or_ge i m with h | h
  · exact low_commute hm h Z a b
  · exact low_commute_of _ h (hZ i (by simp only [Set.mem_ofPred_eq] at hi ⊢; omega)) a b

/-- On operators of the sites < m the map `low m` is the normalized trace. -/
theorem low_scalar {m : ℕ} (hm : m ≤ N) {Z : Physical N} (hZ : Supp {i | i < m} Z) :
    low m Z = (Z.trace / (2:ℂ) ^ N) • (1 : Physical N) := by
  have h := scalar_of_supp (Z := low m Z) fun i _ a b => by
    rcases lt_or_ge i m with h | h
    · exact low_commute hm h Z a b
    · exact low_commute_of _ h (hZ i (by simpa using h)) a b
  rwa [low_trace hm] at h

theorem low_mono (m : ℕ) {X Y : Physical N} (h : X ≤ Y) : low m X ≤ low m Y := by
  have h1 := low_nonneg m (sub_nonneg.2 h)
  rwa [map_sub, sub_nonneg] at h1

/-- Taking the trace over the sites < m inside a trace. -/
theorem trace_low {m : ℕ} (hm : m ≤ N) {R Y : Physical N} (hR : Supp {i | m ≤ i} R) (hY : Supp {i | m ≤ i} Y) (Z : Physical N) :
    (R * Z * Y).trace = (R * low m Z * Y).trace := by
  rw [← low_mul_left m hR, ← low_mul_right m hY, low_trace hm]

#print axioms comm_of_sep
#print axioms scalar_of_supp
#print axioms avg_nonneg
#print axioms low_supp
#print axioms low_scalar
#print axioms trace_low
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
