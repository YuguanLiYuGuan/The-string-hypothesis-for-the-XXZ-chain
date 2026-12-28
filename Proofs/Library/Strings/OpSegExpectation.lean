import StringsIX.OpSegThreshold
import StringsIX.Large

/-! For a fixed set S of starting indices the number of exceptions
is at most one on the good event and at most |S| everywhere.
This gives the expectation bound before integration in the angle. -/
noncomputable section
namespace XXZ.StringsIX
open Filter Finset
open scoped Topology Classical
set_option maxHeartbeats 1000000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]

namespace Prob

def expected_count (w : Weights ι) (S : Finset ℕ) (e : Sigma ι → ℕ → Prop) (L : ℕ) :=
  ∑ a ∈ S, ∑ i : ι L, if e ⟨L,i⟩ a then w.p L i else 0

theorem expected_count_eq (w : Weights ι) (S : Finset ℕ) (e : Sigma ι → ℕ → Prop) (L : ℕ) :
    expected_count w S e L = ∑ i : ι L, ((S.filter (e ⟨L,i⟩)).card:ℝ) * w.p L i := by
  rw [expected_count,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem expected_count_le_one (w : Weights ι) (S : Finset ℕ) (e : Sigma ι → ℕ → Prop)
    (hg : ∀ᶠ x in large w, (S.filter (e x)).card ≤ 1) :
    limsup (expected_count w S e) atTop ≤ 1 := by
  let G := {x : Sigma ι | (S.filter (e x)).card ≤ 1}
  have hh : Tendsto (fail w G) atTop (𝓝 0) := hg
  have ht : Tendsto (fun L => 1+(S.card:ℝ)*fail w G L) atTop (𝓝 1) := by
    simpa using (hh.const_mul (S.card:ℝ)).const_add 1
  have hu : atTop.IsCoboundedUnder (· ≤ ·) (expected_count w S e) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x:=0) (Eventually.of_forall ?_)
    intro L
    rw [expected_count_eq]
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (w.pos L i)
  refine (limsup_le_limsup ?_ hu ht.isBoundedUnder_le).trans ht.limsup_eq.le
  filter_upwards [w.total] with L hL
  rw [expected_count_eq,← hL,fail,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hwi := w.pos L i
  by_cases h : (⟨L,i⟩ : Sigma ι) ∈ G
  · rw [ite_eq_left h,mul_zero,add_zero]
    have hc : ((S.filter (e ⟨L,i⟩)).card:ℝ) ≤ 1 := by
      exact_mod_cast (show (S.filter (e ⟨L,i⟩)).card ≤ 1 from h)
    exact mul_le_of_le_one_left hwi hc
  rw [ite_eq_right h]
  have hc : ((S.filter (e ⟨L,i⟩)).card:ℝ) ≤ S.card := by
    exact_mod_cast card_filter_le S (e ⟨L,i⟩)
  exact (mul_le_mul_of_nonneg_right hc hwi).trans (le_add_of_nonneg_left hwi)

end Prob

namespace Segment.Data
variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {d : Data T (Sigma ι)} {i j : ℕ}

private theorem card_filter_change (p : ℕ → Prop) {D E : DecidablePred p}
    (S : Finset ℕ) (h : (@Finset.filter ℕ p D S).card ≤ 1) :
    (@Finset.filter ℕ p E S).card ≤ 1 := by
  have hd : D = E := Subsingleton.elim _ _
  subst E
  exact h

theorem Comparisons.expected_exceptions (c : Comparisons d i j) (t : T) (w : Prob.Weights ι)
    (hw : d.law t = Prob.large w)
    (hL : ∀ᶠ x in d.law t, (x.1:ℝ) ≤ d.s t x)
    (D : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, i ≤ a ∧ a+D ≤ j) :
    limsup (Prob.expected_count w S fun x a =>
      Strict d.H a (a+D) ∧ Real.exp (-Real.sqrt x.1) <
        ‖Z (d.q t x) (d.h t x) a (a+D)-1‖ + ‖W (d.q t x) (d.h t x) a (a+D)-1‖)
      atTop ≤ 1 := by
  apply Prob.expected_count_le_one
  rw [← hw]
  filter_upwards [c.count_exp t hL D S hS] with x hx
  exact card_filter_change _ _ hx

end Segment.Data

#print axioms XXZ.StringsIX.Prob.expected_count_eq
#print axioms XXZ.StringsIX.Prob.expected_count_le_one
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.expected_exceptions
end XXZ.StringsIX
end
