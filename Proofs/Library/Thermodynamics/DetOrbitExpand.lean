import XXZ.PhaseFourDetOrbitProjection

/-! Step 65 orbit §2. Expansion in 1,x,...,x^(s-1) over the
polynomial ring in λ. Track the offset i in each degree bound. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m a N : ℕ} {L R G P : ℂ[X]} {r g : Rows s}

structure Expanded (L R : ℂ[X]) (r : Rows s) (m : ℕ) : Prop where
  eq : R = ∑ i, X^i.val * (r i).comp L
  bound : ∀ i, r i ≠ 0 → i.val + s*(r i).natDegree ≤ m

def initial (s : ℕ) (R : ℂ[X]) : Rows s := fun i => C (R.coeff i.val)

theorem initial_expanded (L : ℂ[X]) (hR : R.natDegree < s) (hm : R.natDegree ≤ m) :
    Expanded L R (initial s R) m := by
  constructor
  · apply (R.as_sum_range_C_mul_X_pow' hR).trans
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [initial,C_comp,mul_comm]
  intro i hi
  have hi' : R.coeff i.val ≠ 0 := by
    intro he
    exact hi (by rw [initial,he,map_zero])
  rw [initial,natDegree_C,Nat.mul_zero,Nat.add_zero]
  exact (le_natDegree_of_ne_zero hi').trans hm

theorem expand (hs : 0 < s) (hl : L.Monic) (hd : L.natDegree = s)
    (hr : R.natDegree ≤ m) : ∃ r : Rows s, Expanded L R r m := by
  induction m using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hm : m < s
    · exact ⟨_,initial_expanded L (hr.trans_lt hm) hr⟩
    have hq : (R /ₘ L).natDegree ≤ m-s := by
      rw [natDegree_divByMonic R hl,hd]
      omega
    obtain ⟨q,hq⟩ := ih (m-s) (by omega) hq
    have ht : (R %ₘ L).natDegree < s := by
      by_cases ht : R %ₘ L = 0
      · simpa [ht] using hs
      apply (natDegree_lt_iff_degree_lt ht).mpr
      rw [←hd,←degree_eq_natDegree hl.ne_zero]
      exact degree_modByMonic_lt R hl
    have h₀ := initial_expanded L ht (natDegree_modByMonic_le_left.trans hr)
    refine ⟨fun i => initial s (R %ₘ L) i + X*q i,?_,?_⟩
    · apply (modByMonic_add_div R L).symm.trans
      nth_rw 1 [h₀.eq]
      rw [hq.eq,Finset.mul_sum,←Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [add_comp,mul_comp,X_comp]
      ring
    intro i hi
    by_cases hz : q i = 0
    · rw [hz,mul_zero,add_zero] at hi ⊢
      exact h₀.bound i hi
    have hh := hq.bound i hz
    have hb := natDegree_add_le (initial s (R %ₘ L) i) (X*q i)
    rw [initial,natDegree_C,natDegree_X_mul hz,max_eq_right (Nat.zero_le _)] at hb
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left s hb) i.val).trans
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem Expanded.subtract (hg : Expanded L G g N) (hr : Expanded L R r m)
    (hs : 0 < s) (hn : N+1 = m+a*s) (hp : P.degree < a) :
    Expanded L (G-P.comp L*R) (fun i => g i-P*r i) N := by
  constructor
  · rw [hg.eq,hr.eq,Finset.mul_sum,←Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_comp,mul_comp]
    ring
  intro i hi
  by_cases hz : P*r i = 0
  · rw [hz,sub_zero] at hi ⊢
    exact hg.bound i hi
  obtain ⟨hP,hR⟩ := mul_ne_zero_iff.mp hz
  have hb := hr.bound i hR
  have ht := Nat.mul_le_mul_left s ((natDegree_lt_iff_degree_lt hP).mpr hp)
  rw [Nat.mul_succ,Nat.mul_comm s a] at ht
  have hx : i.val+s*(P*r i).natDegree ≤ N := by
    rw [natDegree_mul hP hR,Nat.mul_add]
    omega
  by_cases hy : g i = 0
  · rw [hy,zero_sub,natDegree_neg]
    exact hx
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left s (natDegree_sub_le _ _)) _).trans
  rcases max_choice (g i).natDegree (P*r i).natDegree with he | he
  · rw [he]
    exact hg.bound i hy
  rw [he]
  exact hx

end XXZ.Step65.Orbits.Annulus
