import XXZ.PhaseThreeDouble

/-! Step 61 rank, §§3–4. Vary one pair of nodes t,-t while keeping
all other nodes fixed. Only two rows contribute positive degrees.
When t meets a previously selected pair, each of the two moving rows
agrees with a different fixed row. Subtracting both gives two factors
of the corresponding linear polynomial. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Double
open Step37
variable {n b : ℕ}

def polyMatrix (r : Fin n → ℕ) (x : Fin n → ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X] :=
  Matrix.of fun i j => (Chebyshev.S ℝ (r j : ℤ)).comp (x i)

theorem polyMatrix_eval (r : Fin n → ℕ) (x : Fin n → ℝ[X]) (t : ℝ) :
    (polyMatrix r x).det.eval t = alt r (fun i => (x i).eval t) := by
  rw [← coe_evalRingHom, RingHom.map_det, alt]
  congr 1
  ext i j
  simp [polyMatrix, eval_comp]

private theorem divide_row (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ)
    {i j : Fin n} (hne : i ≠ j) (he : ∀ k, (A i k).eval t = (A j k).eval t) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ[X], A.det = (X-C t) * B.det ∧
      ∀ k, k ≠ i → B k = A k := by
  have hd (k : Fin n) : X-C t ∣ A i k - A j k := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, he, sub_self]
  choose u hu using hd
  have hu' : A i + (-1 : ℝ[X]) • A j = (X-C t) • u := by
    funext k
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg] using hu k
  refine ⟨A.updateRow i u, ?_, fun k hk => Matrix.updateRow_ne hk⟩
  rw [← Matrix.det_updateRow_add_smul_self A hne (-1), hu', det_updateRow_smul]

private theorem two_roots (r : Fin n → ℕ) (x : Fin n → ℝ[X]) (t : ℝ)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hki : k ≠ i) (hli : l ≠ i)
    (he : (x i).eval t = (x j).eval t) (he' : (x k).eval t = (x l).eval t) :
    (X-C t)^2 ∣ (polyMatrix r x).det := by
  obtain ⟨A,hA,hrow⟩ := divide_row (polyMatrix r x) t hij (by
    intro a
    simp [polyMatrix, eval_comp, he])
  obtain ⟨B,hB,_⟩ := divide_row A t hkl (by
    intro a
    rw [hrow _ hki, hrow _ hli]
    simp [polyMatrix, eval_comp, he'])
  exact ⟨B.det, by rw [hA, hB, sq, mul_assoc]⟩

private theorem degree_bound (r : Fin n → ℕ) (x : Fin n → ℝ[X]) (s : Fin n → ℕ)
    (hs : ∀ i j, r j * (x i).natDegree ≤ s i) :
    (polyMatrix r x).det.natDegree ≤ ∑ i, s i := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∏ i, polyMatrix r x (σ i) i).natDegree ≤ ∑ i, s i := by
    refine (natDegree_prod_le _ _).trans ?_
    rw [← Equiv.sum_comp σ s]
    apply Finset.sum_le_sum
    intro i _
    rw [polyMatrix, Matrix.of_apply]
    exact natDegree_comp_le.trans (by rw [natDegree_S]; exact hs _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
  · rwa [hσ,one_smul]
  · rwa [hσ,Units.neg_smul,one_smul,natDegree_neg]

theorem alt_poly (hb : 2*b ≤ n) (v : Fin b.centralBinom)
    (y : Fin (n-2*b) → ℝ) (z : Fin b → ℝ) (i : Fin b) :
    ∃ P : ℝ[X], (∀ t : ℝ, P.eval t = alt (d hb v) (points hb y (Function.update z i t))) ∧
      P.natDegree ≤ 2*n + 2*b - 2 ∧
      ∀ j : Fin b, j ≠ i → (X - C (z j))^2 ∣ P ∧ (X - C (-z j))^2 ∣ P := by
  let x := fun k : Fin n =>
    if k = plus hb i then (X : ℝ[X])
    else if k = minus hb i then -X else C (points hb y z k)
  have hx (t : ℝ) : (fun j => (x j).eval t) = points hb y (Function.update z i t) := by
    funext j
    rcases indices hb j with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · have hn : plus hb k ≠ minus hb i := by simp only [plus,minus,ne_eq,Fin.mk.injEq]; omega
      by_cases hki : k = i
      · subst k; simp [x]
      · have he : plus hb k ≠ plus hb i := by simp only [plus,ne_eq,Fin.mk.injEq]; omega
        simp [x, hn, he, hki]
    · have hn : minus hb k ≠ plus hb i := by simp only [plus,minus,ne_eq,Fin.mk.injEq]; omega
      by_cases hki : k = i
      · subst k; simp [x, hn]
      · have he : minus hb k ≠ minus hb i := by simp only [minus,ne_eq,Fin.mk.injEq]; omega
        simp [x, hn, he, hki]
    · have hp : single hb k ≠ plus hb i := by simp only [single,plus,ne_eq,Fin.mk.injEq]; omega
      have hm : single hb k ≠ minus hb i := by simp only [single,minus,ne_eq,Fin.mk.injEq]; omega
      simp [x,hp,hm]
  refine ⟨(polyMatrix (d hb v) x).det, fun t => by rw [polyMatrix_eval, hx], ?_, ?_⟩
  · let s := fun j => (if j = plus hb i then n+b-1 else 0) +
        (if j = minus hb i then n+b-1 else 0)
    refine (degree_bound _ _ s ?_).trans ?_
    · intro k j
      have hj := d_lt hb v j
      by_cases hp : k = plus hb i
      · simp only [x, s, ite_eq_left hp, natDegree_X, mul_one]
        omega
      by_cases hm : k = minus hb i
      · simp only [x, s, ite_eq_right hp, ite_eq_left hm, natDegree_neg, natDegree_X, mul_one]
        omega
      simp [x,hp,hm]
    · simp only [s,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      omega
  · intro j hji
    have hxp (t : ℝ) (k : Fin b) : (x (plus hb k)).eval t = Function.update z i t k :=
      (congrFun (hx t) _).trans (points_plus _ _ _ _)
    have hxm (t : ℝ) (k : Fin b) : (x (minus hb k)).eval t = -Function.update z i t k :=
      (congrFun (hx t) _).trans (points_minus _ _ _ _)
    constructor
    · apply two_roots _ _ _ (i := plus hb i) (j := plus hb j)
        (k := minus hb i) (l := minus hb j)
      all_goals first | (simp only [plus,minus,ne_eq,Fin.mk.injEq]; omega) | simp [hxp,hxm,hji]
    · apply two_roots _ _ _ (i := plus hb i) (j := minus hb j)
        (k := minus hb i) (l := plus hb j)
      all_goals first | (simp only [plus,minus,ne_eq,Fin.mk.injEq]; omega) | simp [hxp,hxm,hji]

end XXZ.Step61.Fixed.Double
