import StringsIX.CumulIXSupport

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

def supported (S : Finset (Fin R)) (M : Product.Physical R) : Prop :=
  ∀ i : Fin R, i ∉ S → Away M i.val

theorem change_site (k : Fin R) (h : Away A₁ k.val) (x y : Spins R)
    (he : ∀ j, j ≠ k → x j = y j) : A₁ x x = A₁ y y := by
  have he₁ : E R k.val (x k) (y k) x y = 1 := by
    simp only [E,tensor,Matrix.of_apply]
    refine prod_eq_one fun j _ => ?_
    by_cases hj : j = k
    · subst j; simp
    · rw [ite_eq_right (show j.val ≠ k.val from fun hv => hj (Fin.ext hv)),he j hj]
      exact Matrix.one_apply_eq _
  have hh := Matrix.ext_iff.mpr (h (x k) (y k)).eq x y
  rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_single_of_mem x (mem_univ x),
    sum_eq_single_of_mem y (mem_univ y),he₁,one_mul,mul_one] at hh
  · exact hh
  · intro z _ hz
    apply mul_eq_zero_of_left
    by_contra hne
    obtain ⟨_,a,b⟩ := E_support hne
    apply hz
    funext j
    by_cases hj : j = k
    · subst j; exact a.symm
    · exact (b j hj).symm.trans (he j hj)
  intro z _ hz
  apply mul_eq_zero_of_right
  by_contra hne
  obtain ⟨a,_,b⟩ := E_support hne
  apply hz
  funext j
  by_cases hj : j = k
  · subst j; exact a.symm
  · exact (b j hj).trans (he j hj).symm

theorem agrees (h : supported S A₁) (x y : Spins R)
    (he : ∀ i ∈ S, x i = y i) : A₁ x x = A₁ y y := by
  suffices ∀ T : Finset (Fin R), ∀ w : Spins R, (∀ i ∉ T, w i = y i) →
      (∀ i ∈ S, w i = y i) → A₁ w w = A₁ y y from
    this univ x (by simp) he
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w hw _
    rw [show w = y from funext fun j => hw j (notMem_empty _)]
  | @insert k T hk ih =>
    intro w hw hw'
    by_cases hs : k ∈ S
    · refine ih w (fun i hi => ?_) hw'
      by_cases heq : i = k
      · exact hw' i (heq.symm ▸ hs)
      · exact hw i (by simp [heq,hi])
    let w' := Function.update w k (y k)
    refine (change_site k (h k hs) w w' (fun j hj => by simp [w',hj])).trans ?_
    refine ih w' (fun i hi => ?_) (fun i hi => ?_)
    · by_cases heq : i = k
      · simp [w',heq]
      · simpa [w',heq] using hw i (by simp [heq,hi])
    · have hn : i ≠ k := fun e => hs (e ▸ hi)
      simpa [w',hn] using hw' i hi

theorem product_diag (h₁ : supported S A₁) (h₂ : supported Sᶜ A₂) (x : Spins R) :
    (A₁*A₂) x x = A₁ x x * A₂ x x := by
  rw [Matrix.mul_apply]
  apply sum_eq_single_of_mem x (mem_univ _)
  intro y _ hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  by_cases hm : i ∈ S
  · exact mul_eq_zero_of_right _ (away_entry i (h₂ i (by simp [hm])) y x hi)
  · exact mul_eq_zero_of_left (away_entry i (h₁ i hm) x y hi.symm) _

#print axioms product_diag
end XXZ.StringsIX.FiniteDifference
end
