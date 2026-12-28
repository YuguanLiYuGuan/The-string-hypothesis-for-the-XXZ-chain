import XXZ.FcPermuteSector
import XXZ.FcPermuteAnalytic
import XXZ.FcDirectionsCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Along an analytic family of shifts, move one chosen shift to the
innermost site by successive adjacent exchanges and reverse its sign
there. This is the particular signed permutation of finite.tex §Degree
needed for the cyclic arrangements of the tangents. -/

noncomputable section
open Complex XXZ.Step37
open scoped Matrix.Norms.Operator

namespace XXZ.Bethe

variable {L : ℕ}

theorem checkedR_analyticAt (M : ℕ) (j k : Fin L) {η : ℂ} (hη : sinh η ≠ 0)
    {v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0) (h0 : v 0 = 0) :
    AnalyticAt ℂ (fun t => checkedR M j k η (v t)) 0 := by
  have ha : AnalyticAt ℂ (fun t => sinh (v t + η) / sinh η) 0 :=
    (analyticAt_sinh.comp (hv.add (analyticAt_const (v := η)))).div_const
  have hb : AnalyticAt ℂ (fun t => sinh (v t) / sinh η) 0 :=
    (analyticAt_sinh.comp hv).div_const
  have hn : sinh (v 0 + η) / sinh η ≠ 0 := by simp [h0,hη]
  apply matrix_analyticAt_of_entries
  intro s r
  simp only [checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv hn).mul
  by_cases h : sectorBits s j = sectorBits s k
  · simp only [ite_eq_left h]
    exact ha.mul analyticAt_const
  · simp only [ite_eq_right h]
    exact (hb.mul analyticAt_const).add analyticAt_const

theorem fcShiftCycle_step {p q : Fin L} (hpq : p.val + 1 = q.val) (d : Fin L → ℂ) :
    fcShiftCycle p d = fcShiftCycle q (d ∘ Equiv.swap p q) := by
  funext j
  unfold fcShiftCycle
  by_cases hp : j < p
  · rw [ite_eq_left hp, ite_eq_left (show j < q by omega), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  rw [ite_eq_right hp]
  by_cases hq : j < q
  · have e : j = p := by omega
    subst j
    rw [dite_eq_left (show p.val + 1 < L by omega), ite_eq_left hq, Function.comp_apply,
      Equiv.swap_apply_left]
    exact congrArg d (Fin.ext hpq)
  rw [ite_eq_right hq]
  split
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (by intro e; have he : j.val + 1 = p.val := congrArg Fin.val e; omega)
      (by intro e; have he : j.val + 1 = q.val := congrArg Fin.val e; omega)]
  · rw [Function.comp_apply, Equiv.swap_apply_right]

theorem fcShiftCycle_last (p : Fin L) (hp : p.val + 1 = L) (d : Fin L → ℂ) :
    fcShiftCycle p d = Function.update d p (-d p) := by
  funext j
  by_cases h : j < p
  · rw [fcShiftCycle,ite_eq_left h,Function.update_of_ne h.ne]
  · have e : j = p := by omega
    subst j
    simp [fcShiftCycle,hp]

/-- The same analytic matrix intertwines every spectral parameter.
Its value at zero is the identity in this fixed sector. -/
theorem inhomogeneousSectorTransfer_cycle (M : ℕ) (p : Fin L) {η : ℂ}
    (hη : sinh η ≠ 0) (δ : ℂ → Fin L → ℂ) (hδ : ∀ i, AnalyticAt ℂ (fun t => δ t i) 0)
    (h0 : ∀ i, δ 0 i = 0) :
    ∃ U : ℂ → Matrix (Sector L M) (Sector L M) ℂ, U 0 = 1 ∧ AnalyticAt ℂ U 0 ∧
      ∀ u t, inhomogeneousSectorTransfer L M η (fcShiftCycle p (δ t)) u * U t =
        U t * inhomogeneousSectorTransfer L M η (δ t) u := by
  suffices go : ∀ m (p : Fin L), L ≤ p.val + m → ∀ (d : ℂ → Fin L → ℂ),
      (∀ i, AnalyticAt ℂ (fun t => d t i) 0) → (∀ i, d 0 i = 0) →
        ∃ U : ℂ → Matrix (Sector L M) (Sector L M) ℂ, U 0 = 1 ∧ AnalyticAt ℂ U 0 ∧
          ∀ u t, inhomogeneousSectorTransfer L M η (fcShiftCycle p (d t)) u * U t =
            U t * inhomogeneousSectorTransfer L M η (d t) u from
    go L p (by omega) δ hδ h0
  intro m
  induction m with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp d hd hz
    by_cases h : p.val + 1 < L
    · let q : Fin L := ⟨p.val + 1,h⟩
      have hpq : p.val + 1 = q.val := rfl
      obtain ⟨V,hV0,hV,hT⟩ := ih q (by omega) (fun t => d t ∘ Equiv.swap p q)
        (fun i => hd _) (fun i => hz _)
      let R := fun t => checkedR M p q η (d t q - d t p)
      have hr : AnalyticAt ℂ R 0 :=
        checkedR_analyticAt M p q hη ((hd q).sub (hd p)) (by simp [hz])
      have hr0 : R 0 = 1 := by simp [R,hz,checkedR_zero _ _ _ hη]
      refine ⟨fun t => V t * R t, by simp [hV0,hr0], hV.mul hr, ?_⟩
      intro u t
      rw [fcShiftCycle_step hpq,← mul_assoc,hT,mul_assoc,
        show inhomogeneousSectorTransfer L M η (d t ∘ Equiv.swap p q) u * R t =
          R t * inhomogeneousSectorTransfer L M η (d t) u from
          inhomogeneousSectorTransfer_adjacent M hpq hη (d t) u,mul_assoc]
    · have he : p.val + 1 = L := by omega
      refine ⟨fun _ => 1,rfl,analyticAt_const,?_⟩
      intro u t
      rw [fcShiftCycle_last p he,inhomogeneousSectorTransfer_last_sign M p he,
        mul_one,one_mul]

end XXZ.Bethe
