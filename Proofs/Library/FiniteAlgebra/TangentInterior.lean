import XXZ.PhaseThreeTangentShift

/-! The two end terms in an active row, now for divided differences.
The proof follows the finite sum in FusionPhysicalFrozenRows.fused. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}




private theorem lift_weight (h : Pair p p' f b δ D)
    {e a : ℤ} {j : ℕ} {z x y : ℂ} (haj : a < FusionPhysicalFrozenRows.weight f j)
    (ha : Jet atTop δ (fun i => (p i).q^a * V (p i) e z)
      (fun i => (p' i).q^a * V (p' i) e z) x y) :
    Jet atTop δ (fun i => scaledV (p i) f j e z)
      (fun i => scaledV (p' i) f j e z) 0 0 := by
  have hv := (Jet.diagonal (δ := δ) (positive_pow h.small (sub_pos.mpr haj))).mul ha
  simp only [zero_mul,add_zero] at hv
  apply hv.congr
  · filter_upwards with i
    rw [← mul_assoc,← zpow_add₀ (p i).q_ne,sub_add_cancel]
    rfl
  · filter_upwards with i
    rw [h.same,← mul_assoc,← zpow_add₀ (p' i).q_ne,sub_add_cancel]
    rfl

private theorem reflect {e : ℤ} {j : ℕ} {z x y : ℂ} (nz : z ≠ 0)
    (he : Jet atTop δ (fun i => scaledV (p i) f j e z⁻¹)
      (fun i => scaledV (p' i) f j e z⁻¹) x y) :
    Jet atTop δ (fun i => scaledV (p i) f j (-e) z)
      (fun i => scaledV (p' i) f j (-e) z) (-x) (-y) := by
  have hh (a : Line n) : -scaledV a f j e z⁻¹ = scaledV a f j (-e) z := by
    simp only [scaledV,V,FusionWidePhysical.flip _ a.q_ne nz _
      (fun _ he => Fused.baxter_reciprocal a he),mul_neg]
  exact he.neg.congr (Eventually.of_forall fun i => hh (p i))
    (Eventually.of_forall fun i => hh (p' i))

private theorem inner_nonneg (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0)
    {r : ℕ} (active : ∃ i, (r:ℤ) ≤ f i) {e : ℤ} (he : 0 ≤ e) (le : e ≤ r)
    (hz : e = 0 → 0 < r) : ∀ᶠ z in cofinite,
    Jet atTop δ (fun i => scaledV (p i) f (r+1) e z)
      (fun i => scaledV (p' i) f (r+1) e z) 0 0 := by
  by_cases h₀ : e = 0
  · subst e
    filter_upwards [h.center nz] with z hc
    obtain ⟨x,y,hxy⟩ := hc
    apply lift_weight h _ hxy
    obtain ⟨i,_⟩ := active
    have mono (k : ℤ) (hk : 1 ≤ k) : order f 1 ≤ order f k :=
      sum_le_sum fun _ _ => min_le_min_right _ hk
    unfold FusionPhysicalFrozenRows.weight
    have h₁ := mono ((r+1:ℕ)-1:ℤ) (by omega)
    have h₂ := mono ((r+1:ℕ)+1:ℤ) (by omega)
    have hn := i.isLt
    omega
  obtain ⟨u,hu⟩ : ∃ u : ℕ, e = ((u+1:ℕ):ℤ) := ⟨e.toNat-1,by omega⟩
  subst e
  filter_upwards [h.positive nz u] with z hu
  apply lift_weight (a := FusionPhysicalFrozenRows.weight f (u+1:ℕ)) h _ hu
  exact weight_lt f (by omega) (by simpa using active)

def lead (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ) (r : ℕ) (z : ℂ) :=
  -2/(layer f b r z*layer f b (r+2:ℕ) z)

def slope (f : Fin (2*n) → ℤ) (b : Fin (2*n) → ℂ) (D : ℕ → Polynomial ℂ)
    (r : ℕ) (z : ℂ) :=
  (2*((D r).eval z*layer f b (r+2:ℕ) z+layer f b r z*(D (r+2)).eval z)) /
    ((layer f b r z*layer f b (r+2:ℕ) z)*(layer f b r z*layer f b (r+2:ℕ) z))

def scaledW (a : Line n) (f : Fin (2*n) → ℤ) (j : ℕ) (z : ℂ) :=
  ∑ i ∈ range (j+1), scaledV a f j (2*(i:ℤ)-j) z

private def both (j : ℕ) (v : ℂ → ℂ) (z : ℂ) (i : ℕ) :=
  (if i = 0 then -v z⁻¹ else 0) + (if i = j then v z else 0)

private theorem sum_both (j : ℕ) (v : ℂ → ℂ) (z : ℂ) :
    ∑ i ∈ range (j+1), both j v z i = v z - v z⁻¹ := by
  simp [both,sum_add_distrib,sub_eq_add_neg,add_comm]

theorem Pair.ends (h : Pair p p' f b δ D) (nz : ∀ i, b i ≠ 0)
    (r : ℕ) (active : ∃ i, (r:ℤ) ≤ f i) : ∀ᶠ z in cofinite,
    Jet atTop δ (fun i => scaledW (p i) f (r+1) z) (fun i => scaledW (p' i) f (r+1) z)
      (lead f b r z - lead f b r z⁻¹) (slope f b D r z - slope f b D r z⁻¹) := by
  let j := r+1
  have pos : 0 < j := Nat.succ_pos r
  let a (p : ℕ → Line n) (k : ℕ) (z : ℂ) (i : ℕ) :=
    scaledV (p i) f j (2*(k:ℤ)-j) z
  have each (i : ℕ) (hi : i ∈ range (j+1)) : ∀ᶠ z in cofinite,
      Jet atTop δ (a p i z) (a p' i z)
        (both j (lead f b r) z i) (both j (slope f b D r) z i) := by
    have ij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases zero : i = 0
    · subst i
      filter_upwards [cofinite_inv.eventually (h.positive nz r),eventually_cofinite_ne 0] with z hz hz₀
      simp only [both,ite_true,ite_eq_right pos.ne,add_zero,a,Nat.cast_zero,mul_zero,zero_sub]
      exact reflect hz₀ hz
    by_cases last : i = j
    · subst i
      filter_upwards [h.positive nz r] with z hz
      simp only [both,ite_true,ite_eq_right pos.ne',zero_add,a,show 2*(j:ℤ)-j=j by omega]
      exact hz
    let e := 2*(i:ℤ)-j
    have hz : e = 0 → 0 < r := by dsimp [e,j]; omega
    simp only [both,ite_eq_right zero,ite_eq_right last,add_zero]
    rcases le_or_gt 0 e with ep | en
    · exact inner_nonneg h nz active ep (by dsimp [e,j]; omega) hz
    have inv := inner_nonneg h nz active (e := -e) (by omega) (by dsimp [e,j]; omega) (by omega)
    filter_upwards [cofinite_inv.eventually inv,eventually_cofinite_ne 0] with z hv hz₀
    have H := reflect hz₀ hv
    rw [neg_neg,neg_zero] at H
    exact H
  filter_upwards [(eventually_all_finset _).mpr each] with z hz
  have hv := Jet.sum (a := fun i => a p i z) (b := fun i => a p' i z)
    (v := both j (lead f b r) z) (w := both j (slope f b D r) z) _ hz
  rw [sum_both,sum_both] at hv
  exact hv

end XXZ.Step61.Fixed.Anchor.RowDiff
