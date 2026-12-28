import Mathlib
import XXZ.Step37Defs

/-! Step 37. Decay of eigenvectors away from their cluster, counting of clusters, and a degree
comparison for real polynomials (finite-dimensional real linear algebra, elementary estimates).

* `exists_cluster`: at most one natural number is closer than `1/2` to `lam / z`.
* `eigen_decay`: an eigenvector of `K + z diag(k)` with entries bounded by `1` decays like
  `(2R/z)^(Hh m - d s)` away from the cluster `m` of its eigenvalue. Here `d` grows by at most one
  along the nonzero entries of `K`, `Hh (k s) ≤ d s`, and the rows of `K` have `ℓ¹` norm at most
  `R`. The exponent is a truncated subtraction.
* `cluster_count`: for an orthogonal matrix `U` whose entries off the clusters are at most `δ`,
  with `(card ι)² δ² < 1`, every cluster has as many columns as rows.
* `sum_cluster`: equal fibre cardinalities give equal sums.
* `natDegree_le_of_eventually_le`: `0 ≤ p ≤ c q` near `+∞` and `p ≠ 0` give
  `natDegree p ≤ natDegree q`. -/
noncomputable section
open Finset Real Polynomial
namespace XXZ.Step37

/-! ### The cluster of an eigenvalue -/

theorem exists_cluster (z lam : ℝ) :
    ∃ m : ℕ, ∀ j : ℕ, j ≠ m → (1/2 : ℝ) ≤ |(j : ℝ) - lam / z| := by
  by_cases h : ∃ m : ℕ, |(m : ℝ) - lam / z| < 1/2
  · obtain ⟨m, hm⟩ := h
    refine ⟨m, fun j hj => ?_⟩
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (m : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |(j : ℤ) - (m : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr fun h => hj (Nat.cast_injective h))
      have h3 : ((1 : ℤ) : ℝ) ≤ ((|(j : ℤ) - (m : ℤ)| : ℤ) : ℝ) := Int.cast_le.mpr h2
      simpa using h3
    have h4 : |(j : ℝ) - (m : ℝ)| ≤ |(j : ℝ) - lam / z| + |lam / z - (m : ℝ)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (lam / z) (m : ℝ)] at h4
    linarith
  · exact ⟨0, fun j _ => not_lt.mp fun hj => h ⟨j, hj⟩⟩

/-! ### Decay of an eigenvector away from its cluster -/

/-- The induction behind `eigen_decay`: `i` steps below the level `Hh m` the entries are at most
`(2R/z)^i`. -/
theorem dec_decay_aux {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (k d : ι → ℕ) (Hh : ℕ → ℕ)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (R : ℝ) (hR : ∀ s, ∑ s', |K s s'| ≤ R) (z : ℝ) (hz : 0 < z) (lam : ℝ) (v : ι → ℝ)
    (hv : ∀ s, ∑ s', K s s' * v s' + z * (k s : ℝ) * v s = lam * v s) (hb : ∀ s, |v s| ≤ 1)
    (m : ℕ) (hm : ∀ s, k s ≠ m → (1/2 : ℝ) ≤ |(k s : ℝ) - lam / z|) :
    ∀ i : ℕ, ∀ s, d s + i ≤ Hh m → |v s| ≤ (2 * R / z) ^ i := by
  have hz' : z ≠ 0 := hz.ne'
  intro i
  induction i with
  | zero =>
    intro s _
    rw [pow_zero]
    exact hb s
  | succ i ih =>
    intro s hs
    have hR0 : 0 ≤ R := le_trans (sum_nonneg fun s' _ => abs_nonneg (K s s')) (hR s)
    have hq0 : 0 ≤ 2 * R / z := div_nonneg (mul_nonneg zero_le_two hR0) hz.le
    have hks : k s ≠ m := by
      intro h
      have h1 := run s
      rw [h] at h1
      omega
    have hgap := hm s hks
    have heq : ∑ s', K s s' * v s' = (lam - z * (k s : ℝ)) * v s := by
      have h1 := hv s
      linarith
    have hzl : z * (lam / z) = lam := by field_simp
    have hfac : lam - z * (k s : ℝ) = -(z * ((k s : ℝ) - lam / z)) := by
      rw [mul_sub, hzl]
      ring
    have habs : z / 2 * |v s| ≤ |∑ s', K s s' * v s'| := by
      rw [heq, abs_mul, hfac, abs_neg, abs_mul, abs_of_pos hz]
      have h1 : z / 2 ≤ z * |(k s : ℝ) - lam / z| := by
        have h2 := mul_le_mul_of_nonneg_left hgap hz.le
        linarith
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hsum : |∑ s', K s s' * v s'| ≤ R * (2 * R / z) ^ i := by
      calc |∑ s', K s s' * v s'| ≤ ∑ s', |K s s' * v s'| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', |K s s'| * (2 * R / z) ^ i := by
          refine sum_le_sum fun s' _ => ?_
          rw [abs_mul]
          by_cases h0 : K s s' = 0
          · rw [h0, abs_zero, zero_mul, zero_mul]
          · have hd : d s' + i ≤ Hh m := by
              have h1 := hop s s' h0
              omega
            exact mul_le_mul_of_nonneg_left (ih s' hd) (abs_nonneg _)
        _ = (∑ s', |K s s'|) * (2 * R / z) ^ i := by rw [sum_mul]
        _ ≤ R * (2 * R / z) ^ i := mul_le_mul_of_nonneg_right (hR s) (pow_nonneg hq0 i)
    have hfin : z / 2 * |v s| ≤ R * (2 * R / z) ^ i := le_trans habs hsum
    calc |v s| = z / 2 * |v s| * (2 / z) := by field_simp
      _ ≤ R * (2 * R / z) ^ i * (2 / z) :=
          mul_le_mul_of_nonneg_right hfin (div_nonneg zero_le_two hz.le)
      _ = (2 * R / z) ^ (i + 1) := by
          rw [pow_succ]
          ring

theorem eigen_decay {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (k d : ι → ℕ)
    (Hh : ℕ → ℕ)
    (hop : ∀ s s', K s s' ≠ 0 → d s' ≤ d s + 1) (run : ∀ s, Hh (k s) ≤ d s)
    (R : ℝ) (hR : ∀ s, ∑ s', |K s s'| ≤ R) (z : ℝ) (hz : 0 < z) (lam : ℝ) (v : ι → ℝ)
    (hv : ∀ s, ∑ s', K s s' * v s' + z * (k s : ℝ) * v s = lam * v s) (hb : ∀ s, |v s| ≤ 1)
    (m : ℕ) (hm : ∀ s, k s ≠ m → (1/2 : ℝ) ≤ |(k s : ℝ) - lam / z|) :
    ∀ s, |v s| ≤ (2 * R / z) ^ (Hh m - d s) := by
  intro s
  by_cases h : d s ≤ Hh m
  · exact dec_decay_aux K k d Hh hop run R hR z hz lam v hv hb m hm (Hh m - d s) s (by omega)
  · have h1 : Hh m - d s = 0 := by omega
    rw [h1, pow_zero]
    exact hb s

/-! ### Counting the clusters of an orthogonal matrix -/

/-- One half of `cluster_count`: the cluster `m` has at most as many columns as rows. Only the
normalization of the columns and of the rows of `U` is used. -/
theorem dec_cluster_le {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (U : Matrix ι ι ℝ)
    (hcol : ∀ l, ∑ s, U s l ^ 2 = 1) (hrow : ∀ s, ∑ l, U s l ^ 2 = 1)
    (cl : ι → ℕ) (δ : ℝ) (hsmall : (Fintype.card ι : ℝ) ^ 2 * δ ^ 2 < 1)
    (hdec : ∀ s l, k s ≠ cl l → |U s l| ≤ δ) (m : ℕ) :
    (univ.filter fun l => cl l = m).card ≤ (univ.filter fun s => k s = m).card := by
  set A : Finset ι := univ.filter fun l => cl l = m with hA
  set S : Finset ι := univ.filter fun s => k s = m with hS
  have h1 : (A.card : ℝ) = ∑ l ∈ A, ∑ s, U s l ^ 2 := by
    rw [sum_congr rfl fun l _ => hcol l, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∀ l, ∑ s, U s l ^ 2 = ∑ s ∈ S, U s l ^ 2 + ∑ s ∈ Sᶜ, U s l ^ 2 := fun l =>
    (sum_add_sum_compl S fun s => U s l ^ 2).symm
  have h3 : ∑ l ∈ A, ∑ s ∈ S, U s l ^ 2 ≤ (S.card : ℝ) := by
    rw [sum_comm]
    calc ∑ s ∈ S, ∑ l ∈ A, U s l ^ 2 ≤ ∑ s ∈ S, ∑ l, U s l ^ 2 :=
          sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg (subset_univ A)
            fun l _ _ => sq_nonneg _
      _ = (S.card : ℝ) := by
          rw [sum_congr rfl fun s _ => hrow s, sum_const, nsmul_eq_mul, mul_one]
  have h4 : ∑ l ∈ A, ∑ s ∈ Sᶜ, U s l ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * δ ^ 2 := by
    calc ∑ l ∈ A, ∑ s ∈ Sᶜ, U s l ^ 2 ≤ ∑ l ∈ A, ∑ s ∈ Sᶜ, δ ^ 2 := by
          refine sum_le_sum fun l hl => sum_le_sum fun s hs => ?_
          have hl' : cl l = m := (mem_filter.mp hl).2
          have hs' : k s ≠ cl l := by
            intro h
            exact (mem_compl.mp hs) (mem_filter.mpr ⟨mem_univ _, h.trans hl'⟩)
          have h5 := abs_le.mp (hdec s l hs')
          exact sq_le_sq' h5.1 h5.2
      _ = (A.card : ℝ) * ((Sᶜ.card : ℝ) * δ ^ 2) := by
          simp only [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * δ ^ 2) := by
          have hA' : (A.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ A
          have hS' : (Sᶜ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ Sᶜ
          have hd : 0 ≤ δ ^ 2 := sq_nonneg δ
          exact mul_le_mul hA' (mul_le_mul_of_nonneg_right hS' hd)
            (mul_nonneg (Nat.cast_nonneg _) hd) (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) ^ 2 * δ ^ 2 := by ring
  have h5 : (A.card : ℝ) < S.card + 1 := by
    rw [h1, sum_congr rfl fun l _ => h2 l, sum_add_distrib]
    linarith
  have h6 : A.card < S.card + 1 := by exact_mod_cast h5
  omega

theorem cluster_count {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (U : Matrix ι ι ℝ)
    (hU : U.transpose * U = 1) (cl : ι → ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) ^ 2 * δ ^ 2 < 1)
    (hdec : ∀ s l, k s ≠ cl l → |U s l| ≤ δ) (m : ℕ) :
    (univ.filter fun l => cl l = m).card = (univ.filter fun s => k s = m).card := by
  -- `hδ` is not needed: wherever `hdec` applies, it already gives `0 ≤ δ`.
  have _ := hδ
  have hU' : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  have hcol : ∀ l, ∑ s, U s l ^ 2 = 1 := by
    intro l
    have h1 := congrFun (congrFun hU l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine Eq.trans (sum_congr rfl fun s _ => ?_) h1
    rw [Matrix.transpose_apply, sq]
  have hrow : ∀ s, ∑ l, U s l ^ 2 = 1 := by
    intro s
    have h1 := congrFun (congrFun hU' s) s
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine Eq.trans (sum_congr rfl fun l _ => ?_) h1
    rw [Matrix.transpose_apply, sq]
  refine le_antisymm (dec_cluster_le k U hcol hrow cl δ hsmall hdec m) ?_
  refine dec_cluster_le cl U.transpose (fun l => ?_) (fun s => ?_) k δ hsmall
    (fun l s h => ?_) m
  · simpa only [Matrix.transpose_apply] using hrow l
  · simpa only [Matrix.transpose_apply] using hcol s
  · rw [Matrix.transpose_apply]
    exact hdec s l (Ne.symm h)

/-! ### Sums over clusters -/

/-- A sum of a function of `g` is the sum over the values, weighted by the fibres. -/
theorem dec_sum_fiber {ι : Type*} [Fintype ι] (g : ι → ℕ) (f : ℕ → ℕ) (T : Finset ℕ)
    (hT : ∀ i, g i ∈ T) :
    ∑ i, f (g i) = ∑ j ∈ T, (univ.filter fun i => g i = j).card * f j := by
  rw [← sum_fiberwise_of_maps_to' (g := g) (t := T) (fun i _ => hT i) f]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, smul_eq_mul]

theorem sum_cluster {ι : Type*} [Fintype ι] [DecidableEq ι] (k cl : ι → ℕ)
    (h : ∀ m : ℕ, (univ.filter fun l => cl l = m).card = (univ.filter fun s => k s = m).card)
    (f : ℕ → ℕ) : ∑ l, f (cl l) = ∑ s, f (k s) := by
  rw [dec_sum_fiber cl f (univ.image cl ∪ univ.image k)
      fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i)),
    dec_sum_fiber k f (univ.image cl ∪ univ.image k)
      fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))]
  exact sum_congr rfl fun j _ => by rw [h j]

/-! ### Degrees from growth -/

theorem natDegree_le_of_eventually_le (p q : ℝ[X]) (c : ℝ) (hp : p ≠ 0)
    (h0 : ∀ᶠ z in Filter.atTop, 0 ≤ p.eval z)
    (h : ∀ᶠ z in Filter.atTop, p.eval z ≤ c * q.eval z) :
    p.natDegree ≤ q.natDegree := by
  by_contra hlt
  have hdeg : q.degree < p.degree := degree_lt_degree (not_le.mp hlt)
  have hlim : Filter.Tendsto (fun x => q.eval x / p.eval x) Filter.atTop (nhds 0) :=
    div_tendsto_atTop_zero_of_degree_lt hdeg
  have hlim' : Filter.Tendsto (fun x => c * (q.eval x / p.eval x)) Filter.atTop (nhds 0) := by
    have h1 := hlim.const_mul c
    rwa [mul_zero] at h1
  have hev : ∀ᶠ x in Filter.atTop, (1 : ℝ) ≤ c * (q.eval x / p.eval x) := by
    filter_upwards [h0, h, eventually_atTop_not_isRoot hp] with x hx0 hx hxr
    have hpos : 0 < p.eval x := lt_of_le_of_ne hx0 fun h1 => hxr h1.symm
    rw [← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    exact hx
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim' hev
  linarith

end XXZ.Step37
