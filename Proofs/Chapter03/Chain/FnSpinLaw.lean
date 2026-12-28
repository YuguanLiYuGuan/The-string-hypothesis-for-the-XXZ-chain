import FnSpin

/-! Thermal §3.1, lines 90–95. Condition on the spins outside a set S
of nonadjacent sites. At sites of S with two empty records the joint
probabilities factor, with a lower bound for each of the two outcomes. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord.SpinVariance
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ} {B : Fin L → UnrestrictedRecord} {i : Fin L} {x : Bits L}

/-- The indicator of a given outcome minus its centered value. -/
def probability (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L)
    (x : Bits L) (a : Bool) : ℝ :=
  (if x i = a then 1 else 0) - (if a then 1 else -1) * centered b z Δ B i x

theorem probability_sum (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L)
    (x : Bits L) : probability b z Δ B i x false + probability b z Δ B i x true = 1 := by
  cases h : x i <;> simp [probability,h]

private theorem probability_flip (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L)
    (x : Bits L) (a : Bool) :
    probability b z Δ B i (flip i x) a = probability b z Δ B i x a := by
  have h := centered_diff b z Δ B i x
  cases a <;> cases hx : x i <;> simp [probability,hx,direction] at h ⊢ <;> linarith

theorem probability_lower (b z Δ : ℝ)
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (hx : Accept x x B) (a : Bool) :
    1 / (1 + Real.exp (|z| + |b * Δ| * 2)) ≤ probability b z Δ B i x a := by
  have aux (y : Bits L) (hy : Accept y y B) (ha : y i ≠ a) :
      1 / (1 + Real.exp (|z| + |b * Δ| * 2)) ≤ probability b z Δ B i y a := by
    have hp : probability b z Δ B i y a = 1 / (1 + Real.exp (energyDiff b z Δ B i y)) := by
      cases a <;> cases h : y i <;> simp [probability,centered,direction,h,neg_div] at ha ⊢
    rw [hp]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (Real.exp_le_exp.mpr (energyDiff_bound b z Δ hi hy)))
  by_cases h : x i = a
  · rw [← probability_flip b z Δ B i x a]
    exact aux _ (accept_flip hi hx) (by simp [h])
  · exact aux _ hx h

private theorem invariant (f : Bits L → ℝ) (S : Finset (Fin L))
    (hf : ∀ j ∈ S, ∀ y, f (flip j y) = f y)
    (x y : Bits L) (hxy : ∀ j ∉ S, x j = y j) : f x = f y := by
  induction S using Finset.induction_on generalizing x with
  | empty => rw [show x = y from funext fun j => hxy j (by simp)]
  | @insert j S _ ih =>
    have h' : ∀ k ∈ S, ∀ w, f (flip k w) = f w :=
      fun k hk => hf k (Finset.mem_insert_of_mem hk)
    by_cases h : x j = y j
    · apply ih h'
      intro k hk
      by_cases he : k = j
      · exact he.symm ▸ h
      · exact hxy k (by simp [he,hk])
    · rw [← hf j (Finset.mem_insert_self ..) x]
      apply ih h'
      intro k hk
      by_cases he : k = j
      · subst k
        cases hx : x j <;> cases hy : y j <;> simp [hx,hy] at h ⊢
      · exact (flip_other he _).trans (hxy k (by simp [he,hk]))

theorem probability_eq (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (S : Finset (Fin L))
    (hs : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → j.val + 1 ≠ k.val)
    (hi : i ∈ S) (x y : Bits L) (hxy : ∀ j ∉ S, x j = y j) (a : Bool) :
    probability b z Δ B i x a = probability b z Δ B i y a := by
  refine invariant (fun w => probability b z Δ B i w a) S ?_ x y hxy
  intro j hj w
  by_cases h : i = j
  · subst j
    exact probability_flip b z Δ B i w a
  · simp only [probability,flip_other h,
      centered_other b z Δ B w h (hs i hi j hj h) (hs j hj i hi (Ne.symm h))]

def pinned (S T : Finset (Fin L)) (x₀ a x : Bits L) : Prop :=
  (∀ j ∉ S, x j = x₀ j) ∧ (∀ j ∈ T, x j = a j)

/-- Total weight when spins outside S agree with x₀ and those in T agree with a. -/
def mass (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (S T : Finset (Fin L))
    (x₀ a : Bits L) : ℝ :=
  ∑ x, if pinned S T x₀ a x then amplitude b z Δ x x B else 0

private theorem mass_insert (b z Δ : ℝ) (S T : Finset (Fin L)) (x₀ a : Bits L)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → j.val + 1 ≠ k.val)
    (hi : i ∈ S) (ht : i ∉ T)
    (he : records B i.val = vacuum ∧ records B (i.val+1) = vacuum) :
    mass b z Δ B S (insert i T) x₀ a =
      mass b z Δ B S T x₀ a * probability b z Δ B i x₀ (a i) := by
  let f : Bits L → ℝ := fun x => if pinned S T x₀ a x then 1 else 0
  have hf (x : Bits L) : f (flip i x) = f x := by
    have ho (j : Fin L) (hj : j ∉ S) : flip i x j = x j :=
      flip_other (fun (e : j = i) => hj (e.symm ▸ hi)) _
    have ht' (j : Fin L) (hj : j ∈ T) : flip i x j = x j :=
      flip_other (fun (e : j = i) => ht (e ▸ hj)) _
    have h : pinned S T x₀ a (flip i x) ↔ pinned S T x₀ a x :=
      ⟨fun u => ⟨fun j hj => (ho j hj).symm.trans (u.1 j hj),
         fun j hj => (ht' j hj).symm.trans (u.2 j hj)⟩,
       fun u => ⟨fun j hj => (ho j hj).trans (u.1 j hj),
         fun j hj => (ht' j hj).trans (u.2 j hj)⟩⟩
    simp only [f,h]
  have ho := orthogonal b z Δ he f hf
  calc
    _ = mass b z Δ B S T x₀ a * probability b z Δ B i x₀ (a i) +
        (∑ x, amplitude b z Δ x x B * centered b z Δ B i x * f x) *
          (if a i then 1 else -1) := by
      simp only [mass,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : pinned S (insert i T) x₀ a x ↔ pinned S T x₀ a x ∧ x i = a i := by
        simp only [pinned,Finset.forall_mem_insert]
        tauto
      by_cases hu : pinned S T x₀ a x
      · rw [← probability_eq b z Δ B S hs hi x x₀ hu.1 (a i)]
        simp only [heq,hu,true_and,ite_true,probability,f]
        split <;> ring
      · simp [heq,f,hu]
    _ = _ := by rw [ho,zero_mul,add_zero]

/-- Joint conditional law before dividing by the total weight of the exterior data. -/
theorem conditional_product (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord)
    (S T : Finset (Fin L)) (x₀ a : Bits L)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → j.val + 1 ≠ k.val)
    (ht : T ⊆ S)
    (he : ∀ i ∈ T, records B i.val = vacuum ∧ records B (i.val+1) = vacuum) :
    mass b z Δ B S T x₀ a =
      mass b z Δ B S ∅ x₀ a * ∏ i ∈ T, probability b z Δ B i x₀ (a i) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty,mul_one]
  | @insert i T hi ih =>
    have hm : i ∈ insert i T := Finset.mem_insert_self ..
    rw [mass_insert b z Δ S T x₀ a hs (ht hm) hi (he i hm),
      ih (fun _ hj => ht (Finset.mem_insert_of_mem hj))
        (fun j hj => he j (Finset.mem_insert_of_mem hj)),Finset.prod_insert hi]
    ring

theorem conditional_probability (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord)
    (S T : Finset (Fin L)) (x₀ a : Bits L)
    (hs : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → j.val + 1 ≠ k.val)
    (ht : T ⊆ S)
    (he : ∀ i ∈ T, records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (hx : 0 < amplitude b z Δ x₀ x₀ B) :
    mass b z Δ B S T x₀ a / mass b z Δ B S ∅ x₀ a =
      ∏ i ∈ T, probability b z Δ B i x₀ (a i) := by
  have hm : 0 < mass b z Δ B S ∅ x₀ a := by
    refine Finset.sum_pos' (fun x _ => ?_) ⟨x₀,Finset.mem_univ _,?_⟩
    · split
      · exact spin_amplitude_nonneg b z Δ x B
      · exact le_rfl
    · simpa [pinned] using hx
  rw [conditional_product b z Δ B S T x₀ a hs ht he,mul_comm,mul_div_cancel_right₀ _ hm.ne']

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord.SpinVariance
end
