import XXZ.PhaseThreeExtendRoots
import XXZ.PhaseThreeDoublePoly

/-! Step 61 rank, §3. The alternating determinants on pairs
(zᵢ,−zᵢ) are odd in zᵢ, and vanish on repeated points. Extending a
linear relation from the 2b allowed nodes one coordinate at a time
uses the degree bound and the double roots at the other pairs. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Double

variable {n b : ℕ}

private theorem alt_eq_zero {x : Fin n → ℝ} (h : ¬ Function.Injective x) (r : Fin n → ℕ) :
    alt r x = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,hij⟩ := h
  apply Matrix.det_zero_of_row_eq hij
  ext k
  simp only [Matrix.of_apply,e]

private theorem plus_inj (hb : 2*b ≤ n) : Function.Injective (plus hb) := by
  intro i j e
  simp only [plus,Fin.mk.injEq] at e
  omega

private theorem pm_ne (hb : 2*b ≤ n) (i j : Fin b) : plus hb i ≠ minus hb j := by
  simp only [plus,minus,ne_eq,Fin.mk.injEq]
  omega

private theorem alt_neg (hb : 2*b ≤ n) (r : Fin n → ℕ) (y : Fin (n-2*b) → ℝ)
    (z : Fin b → ℝ) (i : Fin b) (t : ℝ) :
    alt r (points hb y (Function.update z i (-t))) =
      -alt r (points hb y (Function.update z i t)) := by
  let x := points hb y (Function.update z i t)
  have e : points hb y (Function.update z i (-t)) =
      x ∘ Equiv.swap (plus hb i) (minus hb i) := by
    funext a
    rw [Function.comp_apply]
    rcases indices hb a with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · by_cases h : j = i
      · subst j
        simp [x]
      rw [Equiv.swap_apply_of_ne_of_ne ((plus_inj hb).ne h) (pm_ne hb j i)]
      simp [x,h]
    · by_cases h : j = i
      · subst j
        simp [x]
      have h' : minus hb j ≠ minus hb i := by simp only [minus,ne_eq,Fin.mk.injEq]; omega
      rw [Equiv.swap_apply_of_ne_of_ne (pm_ne hb i j).symm h']
      simp [x,h]
    have h : single hb j ≠ plus hb i := by simp only [single,plus,ne_eq,Fin.mk.injEq]; omega
    have h' : single hb j ≠ minus hb i := by simp only [single,minus,ne_eq,Fin.mk.injEq]; omega
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    simp [x]
  rw [e]
  let A := Matrix.of fun k l : Fin n => (Chebyshev.S ℝ (r l : ℤ)).eval (x k)
  change (A.submatrix (Equiv.swap (plus hb i) (minus hb i)) id).det = -A.det
  rw [Matrix.det_permute,Equiv.Perm.sign_swap (pm_ne hb i i)]
  simp

private theorem one_coord (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ) (Z : Finset ℝ)
    (hy : Function.Injective y) (hyp : ∀ i j, y i ≠ -y j)
    (hZ : Z.card = 2*b) (hZp : ∀ r ∈ Z, ∀ t ∈ Z, r ≠ -t)
    (hdis : ∀ r ∈ Z, ∀ i, y i ≠ r ∧ y i ≠ -r)
    (c : Fin b.centralBinom → ℝ) (z : Fin b → ℝ) (i : Fin b)
    (hc : ∀ t ∈ Z, ∑ v, c v * alt (d hb v) (points hb y (Function.update z i t)) = 0) :
    ∑ v, c v * alt (d hb v) (points hb y z) = 0 := by
  by_cases hx : Function.Injective (points hb y z)
  swap
  · simp [alt_eq_zero hx]
  have hz : Function.Injective z := by
    intro j k e
    apply plus_inj hb
    exact hx (by rw [points_plus,points_plus,e])
  have hzp (j k : Fin b) : z j ≠ -z k := fun e =>
    pm_ne hb j k (hx (by rw [points_plus,points_minus,e]))
  choose F hF hdeg hroot using fun v => alt_poly hb v y z i
  let P : ℝ[X] := ∑ v, C (c v) * F v
  have hP (t : ℝ) : P.eval t = ∑ v, c v * alt (d hb v) (points hb y (Function.update z i t)) := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,hF]
  have hneg (t : ℝ) : P.eval (-t) = -P.eval t := by
    simp only [hP,alt_neg,mul_neg,sum_neg_distrib]
  have h0 : P = 0 := by
    refine paired_zero hb y Z hy hyp hZ hZp hdis z i hz hzp P ?_ ?_ ?_ ?_ hneg ?_
    · apply natDegree_sum_le_of_forall_le
      intro v _
      exact (natDegree_C_mul_le _ _).trans (hdeg v)
    · have h := hneg 0
      rw [neg_zero] at h
      linarith
    · intro k
      have h : ¬ Function.Injective (points hb y (Function.update z i (y k))) := by
        intro hinj
        have hne : plus hb i ≠ single hb k := by simp only [plus,single,ne_eq,Fin.mk.injEq]; omega
        exact hne (hinj (by simp))
      simp [hP,alt_eq_zero h]
    · intro t ht
      rw [hP]
      exact hc t ht
    · intro j hji
      constructor
      · exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (hroot v j hji).1 _
      exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (hroot v j hji).2 _
  simpa [h0] using (hP (z i)).symm

theorem extend (hb : 2*b ≤ n) (y : Fin (n-2*b) → ℝ) (Z : Finset ℝ)
    (hy : Function.Injective y) (hyp : ∀ i j, y i ≠ -y j)
    (hZ : Z.card = 2*b) (hZp : ∀ r ∈ Z, ∀ t ∈ Z, r ≠ -t)
    (hdis : ∀ r ∈ Z, ∀ i, y i ≠ r ∧ y i ≠ -r)
    (c : Fin b.centralBinom → ℝ)
    (hc : ∀ z : Fin b → ℝ, Function.Injective z → (∀ i, z i ∈ Z) →
      ∑ v, c v * alt (d hb v) (points hb y z) = 0) :
    ∀ z, ∑ v, c v * alt (d hb v) (points hb y z) = 0 := by
  have h (S : Finset (Fin b)) (z : Fin b → ℝ) (hz : ∀ i ∉ S, z i ∈ Z) :
      ∑ v, c v * alt (d hb v) (points hb y z) = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      by_cases hx : Function.Injective (points hb y z)
      · apply hc z _ (fun i => hz i (notMem_empty _))
        intro j k e
        exact plus_inj hb (hx (by rw [points_plus,points_plus,e]))
      simp [alt_eq_zero hx]
    | @insert i S _ ih =>
      apply one_coord hb y Z hy hyp hZ hZp hdis c z i
      intro t ht
      apply ih
      intro j hj
      by_cases e : j = i
      · simpa [e] using ht
      rw [Function.update_of_ne e]
      exact hz j (by simp [e,hj])
  exact fun z => h univ z (by simp)

end XXZ.Step61.Fixed.Double
