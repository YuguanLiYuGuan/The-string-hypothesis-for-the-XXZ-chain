import XXZ.PhaseThreeNearCount

/-! Step 64, local §§1–2. The X-coordinate nodes of different reduced
denominators are disjoint. The separation estimate on a finite union
uses the ordinary sine lower bound, as in PhaseThreeFreeNodes. -/

noncomputable section
open Finset Real Filter
namespace XXZ.Arithmetic.Near

def node (s k : ℕ) := 2 * cos (k * π / s)

def nodes (s : ℕ) : Finset ℝ :=
  ((Ico 1 s).filter (fun k => k.Coprime s)).image (node s)

theorem nodes_mem {s : ℕ} {x : ℝ} (hx : x ∈ nodes s) :
    ∃ k : ℕ, 0 < k ∧ k < s ∧ k.Coprime s ∧ x = node s k := by
  obtain ⟨k,h,rfl⟩ := mem_image.mp hx
  obtain ⟨h,hc⟩ := mem_filter.mp h
  exact ⟨k,(mem_Ico.mp h).1,(mem_Ico.mp h).2,hc,rfl⟩

private theorem gap {s t a b : ℕ} (ha : a < s) (hb : b < t) (hlt : b*s < a*t)
    {R : ℝ} (hs : (s:ℝ) ≤ R) (ht : (t:ℝ) ≤ R) :
    4 * (1 / R^2)^2 ≤ node t b - node s a := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hR := hs'.trans_le hs
  let x := (a:ℝ) * π / s
  let y := (b:ℝ) * π / t
  have hx : x ≤ π := by
    unfold x
    rw [div_le_iff₀ hs',mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le) pi_pos.le
  have hy : 0 ≤ y := by unfold y; positivity
  have hg : 1 / R^2 ≤ 2 / π * ((x-y)/2) := by
    have hst : (s:ℝ)*t ≤ R^2 := by
      rw [sq]
      gcongr
    refine (one_div_le_one_div_of_le (by positivity) hst).trans ?_
    have h₁ : (b:ℝ)*s + 1 ≤ (a:ℝ)*t := by exact_mod_cast hlt
    unfold x y
    have := pi_pos
    field_simp
    linarith
  have hxy : y ≤ x := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 2 / π)
      (div_neg_of_neg_of_pos (sub_neg.mpr h) (by norm_num : (0:ℝ)<2))
    exact (not_lt_of_ge (by positivity : 0 ≤ 1/R^2)) (hg.trans_lt this)
  have h₁ : 1 / R^2 ≤ sin ((x-y)/2) :=
    hg.trans (mul_le_sin (by linarith) (by linarith))
  have h₂ : 1 / R^2 ≤ sin ((x+y)/2) := by
    by_cases h : (x+y)/2 ≤ π/2
    · exact hg.trans ((mul_le_mul_of_nonneg_left (by linarith : (x-y)/2 ≤ (x+y)/2)
        (by positivity)).trans (mul_le_sin (by linarith) h))
    rw [← sin_pi_sub]
    exact hg.trans ((mul_le_mul_of_nonneg_left (by linarith : (x-y)/2 ≤ π - (x+y)/2)
      (by positivity)).trans (mul_le_sin (by linarith) (by linarith)))
  have h := mul_le_mul h₂ h₁ (by positivity) ((by positivity : 0 ≤ 1/R^2).trans h₂)
  change _ ≤ 2*cos y - 2*cos x
  linarith [cos_sub_cos x y]

theorem nodes_disjoint (D : Finset ℕ) : Set.PairwiseDisjoint (↑D) nodes := by
  intro s _ t _ hne
  apply Finset.disjoint_left.mpr
  intro x hs ht
  obtain ⟨a,_,ha,hac,rfl⟩ := nodes_mem hs
  obtain ⟨b,_,hb,hbc,h⟩ := nodes_mem ht
  let R := (s:ℝ) + t
  have hp : 0 < R := by
    have : 0 < s := by omega
    unfold R
    positivity
  have hs' : (s:ℝ) ≤ R := by unfold R; simp
  have ht' : (t:ℝ) ≤ R := by unfold R; simp
  rcases lt_trichotomy (b*s) (a*t) with hlt|he|hlt
  · have := gap ha hb hlt hs' ht'
    linarith [show 0 < 4*(1/R^2)^2 by positivity]
  · exact hne (Nat.dvd_antisymm (hac.symm.dvd_of_dvd_mul_left
      (by rw [← he]; exact dvd_mul_left _ _))
      (hbc.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)))
  · have := gap hb ha hlt ht' hs'
    linarith [show 0 < 4*(1/R^2)^2 by positivity]

theorem separation {D : Finset ℕ} {R : ℝ} (hD : ∀ s ∈ D, (s:ℝ) ≤ R)
    {x y : ℝ} (hx : x ∈ D.biUnion nodes) (hy : y ∈ D.biUnion nodes) (hne : x ≠ y) :
    4 * (1/R^2)^2 ≤ |x-y| := by
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  obtain ⟨t,ht,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,_,ha,_,rfl⟩ := nodes_mem hx
  obtain ⟨b,_,hb,_,rfl⟩ := nodes_mem hy
  rcases lt_trichotomy (b*s) (a*t) with hlt|he|hlt
  · rw [abs_sub_comm]
    exact (gap ha hb hlt (hD _ hs) (hD _ ht)).trans (le_abs_self _)
  · exfalso
    apply hne
    unfold node
    have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
    have h : (b:ℝ)*s = (a:ℝ)*t := by exact_mod_cast he
    rw [show (a:ℝ)*π/s = (b:ℝ)*π/t by
      field_simp
      linear_combination -h]
  · exact (gap hb ha hlt (hD _ ht) (hD _ hs)).trans (le_abs_self _)

theorem sum_nodes_le_count (n : ℕ) (D : Finset ℕ) {R r K : ℝ}
    (hD : ∀ s ∈ D, (s:ℝ) ≤ R) (hr : 0 < r) (hr' : r ≤ 1)
    (hsep : 2*r ≤ 4*(1/R^2)^2) (hK : 0 ≤ K)
    (hd : ∀ z ∈ zeros n, ∀ x ∈ D.biUnion nodes, exp (-K) ≤ ‖(x:ℂ)-z‖) :
    (∑ s ∈ D, ∑ x ∈ nodes s, I n x r) ≤ K * count n (D.biUnion nodes) r / W n := by
  rw [← sum_biUnion (nodes_disjoint D)]
  exact sum_le_count n _ hr hr' hK (fun _ hx _ hy hne =>
    hsep.trans (separation hD hx hy hne)) hd

end XXZ.Arithmetic.Near
