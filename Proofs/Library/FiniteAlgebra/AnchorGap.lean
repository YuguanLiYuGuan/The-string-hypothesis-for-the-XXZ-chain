import XXZ.PhaseThreeAnchorCost

/-! The same column weights work for every choice of endpoint signs. -/
noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Anchor
variable {L : ℕ}

private theorem gain {a b : ℤ} {t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 2*(b-a)^2 + t*(b-a) ∧ (a ≠ b → 0 < 2*(b-a)^2 + t*(b-a)) := by
  rcases lt_trichotomy b a with h|h|h
  · have h1 : 0 < 2*(b-a)^2 + t*(b-a) := by
      nlinarith [show b + 1 ≤ a by omega]
    exact ⟨h1.le,fun _ => h1⟩
  · simp [h]
  have h1 : 0 < 2*(b-a)^2 + t*(b-a) := by nlinarith
  exact ⟨h1.le,fun _ => h1⟩

theorem cost_strict {a b : Shape L} {S : Finset (Fin L)}
    (ha : ∀ j ∈ S, 0 < a j) (he : ∀ j ∈ S, 2 ∣ H a j)
    (hb : ∀ j ∈ S, 2 ∣ H b j) (hm : mass a = mass b) (hne : b ≠ a) :
    cost a a S + energy a - energy b < cost a b S := by
  let diff (i : Fin L) : ℤ := (col b i:ℤ) - col a i
  have hd : ∑ i, diff i = 0 := by
    rw [show (∑ i, diff i) = (mass b:ℤ) - mass a by simp [mass,diff,sum_sub_distrib],hm,sub_self]
  have hin : col a ≠ col b := fun e => hne (col_inj e.symm)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hin
  let t (i : Fin L) : ℤ := ((before S i).card%2:ℕ)
  have hpos : 0 < ∑ i, (2*(diff i)^2 + t i * diff i) := by
    have hg (i : Fin L) := gain (a := col a i) (b := col b i) (t := t i)
      (by dsimp [t]; omega) (by dsimp [t];omega)
    refine sum_pos' (fun i _ => (hg i).1) ⟨j,mem_univ j,(hg j).2 ?_⟩
    exact_mod_cast hj
  have heq : 2*cost a b S - 2*cost a a S + 2*(energy b-energy a) =
      4 * (∑ j, (a j:ℤ)) * (∑ i, diff i) + ∑ i, (2*(diff i)^2 + t i * diff i) := by
    rw [cost_eq ha hb,cost_eq ha he,energy,energy,← sum_sub_distrib,← sum_sub_distrib,
      Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [diff,t]
    ring
  rw [hd,mul_zero,zero_add] at heq
  omega

end XXZ.Step61.Fixed.Anchor

