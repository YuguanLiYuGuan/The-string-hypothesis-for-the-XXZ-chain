import Mathlib
import XXZ.Step37Defs

/-! Step 37. Slater determinants of sine modes as alternants in the Chebyshev polynomials `S`.

* `natDegree_S`, `monic_S`: the rescaled Chebyshev polynomial of the second kind `S x`
  (`S 0 = 1`, `S 1 = X`, `S (x+2) = X S (x+1) - S x`) is monic of degree `x`.
* `lead_ne_zero`, `wave_eq_lead`: the sine mode with label `a` at the site `x` (counted from `0`)
  is `lead p a * S_x (node p a)`.
* `alt_coeff`: the coefficients of a real polynomial in the basis `S 0, S 1, …`
  (`alt_coeff_sum`, `alt_coeff_eq_zero`).
* `alt_slater_eq`: the Slater determinant is the product of the leads times an alternant in the
  polynomials `S`.
* `alternant_expansion`: a determinant of values of polynomials `g i` at the nodes of a mode
  word, times the product of the leads, is a combination of the Slater determinants of that mode
  word, with coefficients independent of the mode word and supported on site words of position
  sum at most the sum of the degrees. The coefficients are the maximal minors of the matrix
  `alt_coeffMatrix g` of Chebyshev coefficients (`alt_expansion_eq`, `alt_support`). -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37
open Step33 Step34 Step34.Modes Step36

variable {n : ℕ}

/-! ### Degree and leading coefficient of the Chebyshev polynomials `S` -/

private lemma alt_S_aux (x : ℕ) :
    ((Chebyshev.S ℝ (x : ℤ)).natDegree = x ∧ (Chebyshev.S ℝ (x : ℤ)).Monic) ∧
      ((Chebyshev.S ℝ ((x + 1 : ℕ) : ℤ)).natDegree = x + 1 ∧
        (Chebyshev.S ℝ ((x + 1 : ℕ) : ℤ)).Monic) := by
  induction x with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Nat.cast_zero, Chebyshev.S_zero, natDegree_one]
    · rw [Nat.cast_zero, Chebyshev.S_zero]
      exact monic_one
    · rw [zero_add, Nat.cast_one, Chebyshev.S_one, natDegree_X]
    · rw [zero_add, Nat.cast_one, Chebyshev.S_one]
      exact monic_X
  | succ x ih =>
    obtain ⟨⟨d0, m0⟩, d1, m1⟩ := ih
    refine ⟨⟨d1, m1⟩, ?_⟩
    have e : ((x + 1 + 1 : ℕ) : ℤ) = (x : ℤ) + 2 := by push_cast; ring
    have e1 : ((x + 1 : ℕ) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
    rw [e, Chebyshev.S_add_two]
    rw [e1] at d1 m1
    have hX : (X * Chebyshev.S ℝ ((x : ℤ) + 1)).natDegree = x + 1 + 1 := by
      rw [natDegree_X_mul m1.ne_zero, d1]
    have hm : (X * Chebyshev.S ℝ ((x : ℤ) + 1)).Monic := monic_X.mul m1
    have hlt : (Chebyshev.S ℝ (x : ℤ)).natDegree <
        (X * Chebyshev.S ℝ ((x : ℤ) + 1)).natDegree := by
      rw [hX, d0]
      omega
    exact ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hX],
      hm.sub_of_left (degree_lt_degree hlt)⟩

/-- The Chebyshev polynomial `S x` has degree `x`. -/
theorem natDegree_S (x : ℕ) : (Polynomial.Chebyshev.S ℝ (x : ℤ)).natDegree = x :=
  (alt_S_aux x).1.1

/-- The Chebyshev polynomial `S x` is monic. -/
theorem monic_S (x : ℕ) : (Polynomial.Chebyshev.S ℝ (x : ℤ)).Monic :=
  (alt_S_aux x).1.2

/-! ### Sine modes and Chebyshev polynomials -/

/-- The value of a mode at the first site is positive. -/
theorem alt_lead_pos (p : Pairing n) (a : Fin (2*n)) : 0 < lead p a := by
  have hm := phase_mem (number_pos p a) (number_lt p a)
  have hs : 0 < sin (phase (2*n+1) (number p a)) := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hr : 0 < √(2 / ((2*n+1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold lead wave
  rw [Nat.cast_one, one_mul]
  exact mul_pos hr hs

/-- The value of a mode at the first site is not zero. -/
theorem lead_ne_zero (p : Pairing n) (a : Fin (2*n)) : lead p a ≠ 0 :=
  (alt_lead_pos p a).ne'

/-- The mode with label `a` at the site `x+1` is its value at the first site times the Chebyshev
polynomial `S x` at the node of the mode. -/
theorem wave_eq_lead (p : Pairing n) (a : Fin (2*n)) (x : ℕ) :
    wave (2*n+1) (number p a) (x+1) =
      lead p a * (Polynomial.Chebyshev.S ℝ (x : ℤ)).eval (node p a) := by
  have h := Chebyshev.S_two_mul_real_cos (phase (2*n+1) (number p a)) (x : ℤ)
  rw [Int.cast_natCast] at h
  have hc : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
  unfold lead wave node
  rw [Nat.cast_one, one_mul, hc, ← h]
  ring

/-! ### Expansion of a polynomial in the Chebyshev polynomials -/

private lemma alt_expand_aux (d : ℕ) : ∀ f : ℝ[X], f.degree < d →
    ∃ c : ℕ → ℝ, (∀ x, d ≤ x → c x = 0) ∧
      f = ∑ x ∈ range d, c x • Chebyshev.S ℝ (x : ℤ) := by
  induction d with
  | zero =>
    intro f hf
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    rw [range_zero, sum_empty]
    have h0 := (degree_lt_iff_coeff_zero f 0).mp hf
    ext m
    rw [coeff_zero]
    exact h0 m (Nat.zero_le m)
  | succ d ih =>
    intro f hf
    have hf' : ∀ m, d + 1 ≤ m → f.coeff m = 0 := (degree_lt_iff_coeff_zero f (d+1)).mp hf
    have hlt : (f - f.coeff d • Chebyshev.S ℝ (d : ℤ)).degree < d := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · have h1 := (monic_S d).coeff_natDegree
        rw [natDegree_S] at h1
        rw [h1, mul_one, sub_self]
      · have h2 : (Chebyshev.S ℝ (d : ℤ)).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_S]; exact hlt)
        rw [hf' m hlt, h2, mul_zero, sub_zero]
    obtain ⟨c, hc0, hc⟩ := ih _ hlt
    refine ⟨fun x => if x = d then f.coeff d else c x, ?_, ?_⟩
    · intro x hx
      have hxd : x ≠ d := by omega
      simp only [ite_eq_right hxd]
      exact hc0 x (by omega)
    · have hsum : ∑ x ∈ range d, (if x = d then f.coeff d else c x) • Chebyshev.S ℝ (x : ℤ) =
          ∑ x ∈ range d, c x • Chebyshev.S ℝ (x : ℤ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [ite_eq_right (ne_of_lt (mem_range.mp hx))]
      rw [sum_range_succ]
      beta_reduce
      rw [ite_eq_left rfl, hsum, ← hc, sub_add_cancel]

private lemma alt_exists_coeff (f : ℝ[X]) :
    ∃ c : ℕ → ℝ, (∀ x, f.natDegree < x → c x = 0) ∧
      ∀ N, f.natDegree < N → f = ∑ x ∈ range N, c x • Chebyshev.S ℝ (x : ℤ) := by
  obtain ⟨c, hc0, hc⟩ := alt_expand_aux (f.natDegree + 1) f
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _))
  refine ⟨c, fun x hx => hc0 x hx, fun N hN => ?_⟩
  refine hc.trans (sum_subset (range_subset_range.mpr hN) fun x _ hx => ?_)
  rw [hc0 x (by simpa using hx), zero_smul]

/-- The coefficients of a real polynomial in the basis of the Chebyshev polynomials `S`. -/
def alt_coeff (f : ℝ[X]) : ℕ → ℝ := Classical.choose (alt_exists_coeff f)

/-- The coefficients beyond the degree vanish. -/
theorem alt_coeff_eq_zero (f : ℝ[X]) {x : ℕ} (hx : f.natDegree < x) : alt_coeff f x = 0 :=
  (Classical.choose_spec (alt_exists_coeff f)).1 x hx

/-- The expansion of a polynomial in the Chebyshev polynomials `S`. -/
theorem alt_coeff_sum (f : ℝ[X]) {N : ℕ} (hN : f.natDegree < N) :
    f = ∑ x ∈ range N, alt_coeff f x • Chebyshev.S ℝ (x : ℤ) :=
  (Classical.choose_spec (alt_exists_coeff f)).2 N hN

/-! ### The alternant -/

/-- The position sum of a word, along its increasing enumeration. -/
theorem alt_posSum_eq (s : Word n) : posSum s = ∑ i, (ord s i).val := by
  unfold posSum
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.val s.property]
  rw [Finset.sum_map]
  rfl

/-- The Chebyshev coefficients of a family of polynomials, as a matrix. -/
def alt_coeffMatrix (g : Fin n → ℝ[X]) : Matrix (Fin n) (Fin (2*n)) ℝ :=
  Matrix.of fun i x => alt_coeff (g i) x.val

/-- The values of the Chebyshev polynomials `S` at the nodes of the mode word `w`. -/
def alt_nodeMatrix (p : Pairing n) (w : Word n) : Matrix (Fin n) (Fin (2*n)) ℝ :=
  Matrix.of fun l x => (Chebyshev.S ℝ (x.val : ℤ)).eval (node p (ord w l))

/-- The Slater determinant of the mode word `w` on the site word `s` is an alternant in the
Chebyshev polynomials, times the product of the leads: the rows are the modes of `w`, the
columns are the sites of `s`. -/
theorem alt_slater_eq (p : Pairing n) (s w : Word n) :
    slaterMatrix p s w =
      (∏ a ∈ w.val, lead p a) *
        (Matrix.of fun l j : Fin n =>
          (Chebyshev.S ℝ ((ord s j).val : ℤ)).eval (node p (ord w l))).det := by
  have h : (orbital p).submatrix (ord w) (ord s) =
      Matrix.of fun l j => lead p (ord w l) *
        (Matrix.of fun l j : Fin n =>
          (Chebyshev.S ℝ ((ord s j).val : ℤ)).eval (node p (ord w l))) l j := by
    ext l j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, orbital]
    exact wave_eq_lead p (ord w l) (ord s j).val
  unfold slaterMatrix tupleDet
  rw [Matrix.of_apply, h, Matrix.det_mul_column, prod_ord w (lead p)]

/-- The alternant of `alt_slater_eq` is a maximal minor of `alt_nodeMatrix`. -/
theorem alt_slater_eq_nodeMatrix (p : Pairing n) (s w : Word n) :
    slaterMatrix p s w =
      (∏ a ∈ w.val, lead p a) * ((alt_nodeMatrix p w).submatrix id (ord s)).det :=
  alt_slater_eq p s w

/-- The matrix of the values of the polynomials at the nodes, factored through the Chebyshev
coefficients. -/
theorem alt_mul_transpose (p : Pairing n) (g : Fin n → ℝ[X]) (hg : ∀ i, (g i).natDegree < 2*n)
    (w : Word n) :
    alt_coeffMatrix g * (alt_nodeMatrix p w).transpose =
      Matrix.of fun i l : Fin n => (g i).eval (node p (ord w l)) := by
  ext i l
  have h := congrArg (fun q : ℝ[X] => q.eval (node p (ord w l))) (alt_coeff_sum (g i) (hg i))
  simp only [eval_finsetSum, eval_smul, smul_eq_mul] at h
  rw [Matrix.of_apply, h, Finset.sum_range, Matrix.mul_apply]
  rfl

/-- A nonzero minor of the coefficient matrix sits on a word of small position sum. -/
theorem alt_support (g : Fin n → ℝ[X]) (s : Word n)
    (hs : ((alt_coeffMatrix g).submatrix id (ord s)).det ≠ 0) :
    posSum s ≤ ∑ i, (g i).natDegree := by
  rw [Matrix.det_apply] at hs
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hprod : ∏ i, (alt_coeffMatrix g).submatrix id (ord s) (σ i) i ≠ 0 := by
    intro h0
    exact hσ (by rw [h0, smul_zero])
  have hne : ∀ i, alt_coeff (g (σ i)) (ord s i).val ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp hprod) i (mem_univ i)
  have hle : ∀ i, (ord s i).val ≤ (g (σ i)).natDegree := by
    intro i
    by_contra hlt
    exact hne i (alt_coeff_eq_zero _ (not_le.mp hlt))
  rw [alt_posSum_eq]
  calc ∑ i, (ord s i).val ≤ ∑ i, (g (σ i)).natDegree := sum_le_sum fun i _ => hle i
    _ = ∑ i, (g i).natDegree := Equiv.sum_comp σ fun i => (g i).natDegree

/-- The alternant expansion with its explicit coefficients, the maximal minors of the matrix of
Chebyshev coefficients (Cauchy–Binet). -/
theorem alt_expansion_eq (p : Pairing n) (g : Fin n → ℝ[X]) (hg : ∀ i, (g i).natDegree < 2*n)
    (w : Word n) :
    ∑ s : Word n, ((alt_coeffMatrix g).submatrix id (ord s)).det * slaterMatrix p s w =
      (∏ a ∈ w.val, lead p a) *
        (Matrix.of fun i l : Fin n => (g i).eval (node p (ord w l))).det := by
  rw [← alt_mul_transpose p g hg w, cauchyBinet, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [alt_slater_eq_nodeMatrix]
  exact mul_left_comm _ _ _

/-- **Alternant expansion.** The determinant of the values of polynomials `g i` of degree less
than `2n` at the nodes of a mode word `w`, times the product of the leads of `w`, is a
combination of the Slater determinants of `w`. The coefficients do not depend on `w`, and they
vanish unless the position sum of the site word is at most the sum of the degrees. -/
theorem alternant_expansion (p : Pairing n) (g : Fin n → ℝ[X])
    (hg : ∀ i, (g i).natDegree < 2*n) :
    ∃ c : Word n → ℝ, (∀ s, c s ≠ 0 → posSum s ≤ ∑ i, (g i).natDegree) ∧
      ∀ w : Word n, ∑ s, c s * slaterMatrix p s w =
        (∏ a ∈ w.val, lead p a) *
          (Matrix.of fun i l : Fin n => (g i).eval (node p (ord w l))).det :=
  ⟨fun s => ((alt_coeffMatrix g).submatrix id (ord s)).det,
    fun s hs => alt_support g s hs, fun w => alt_expansion_eq p g hg w⟩

end XXZ.Step37
