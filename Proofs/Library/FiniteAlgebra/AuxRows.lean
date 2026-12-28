import XXZ.PhaseThreeAuxFibres

/-! Use only the fibres that occur in a row. There is no finiteness
assumption on auxiliary fibres at unused parameter values. -/
noncomputable section
open MvPolynomial Finset
namespace XXZ.Step61.Auxiliary
open PhaseThreeCount

abbrev localFintype {k r : ℕ} {y : Values k r}
    (h : r ≤ k → eval y (badCenter k r) ≠ 0) :
    Fintype (localFibre k r y) := by
  classical
  by_cases he : r ≤ k
  · let e := ((center_restriction he).2 y (h he)).1.some
    let g : localFibre k r y ≃ Fibre (atCenter k r) y :=
      ⟨fun x => ⟨x.1,x.2.2⟩, fun x => ⟨x.1,he,x.2⟩,fun _ => rfl,fun _ => rfl⟩
    exact Fintype.ofEquiv _ (e.trans g.symm)
  haveI : IsEmpty (localFibre k r y) := ⟨fun x => he x.2.1⟩
  exact Fintype.ofFinite _

theorem rows_of_equations {n s : ℕ} (hs : 0 < s) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) (A : ℕ → Type) [∀ k, Fintype (A k)]
    (C : (r : ℕ) → Values n (r*s))
    (f : (r k : ℕ) → A k → Values k r)
    (hC : ∀ r ≤ n/s, eval (C r) (badSite (z r) n (r*s)) ≠ 0)
    (hf : ∀ r ≤ n/s, ∀ k ≤ n/s, ∀ a : A k, r ≤ k →
      eval (f r k a) (badCenter k r) ≠ 0)
    (idx : ∀ r, r ≤ n/s →
      (Σ k : Fin (n/s+1), Σ a : A k.val, localFibre k.val r (f r k.val a)) ≃
        Fibre (atSite (z r) n (r*s)) (C r)) :
    Rows n s (fun k => Fintype.card (A k)) := by
  intro r hr
  obtain ⟨e⟩ := ((site_restriction (hz r hr) ((Nat.le_div_iff_mul_le hs).mp hr)).2
    (C r) (hC r hr)).1
  let : ∀ k : Fin (n/s+1), ∀ a : A k.val, Fintype (localFibre k.val r (f r k.val a)) :=
    fun k a => localFintype (hf r hr _ (by omega) a)
  have ht := Fintype.card_congr ((idx r hr).trans e.symm)
  rw [Fintype.card_fin] at ht
  rw [extend_row, ← ht, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.card_sigma]
  have hx (a : A k.val) := local_card (hf r hr k.val (Nat.le_of_lt_succ k.isLt) a)
  simp only [hx,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

end XXZ.Step61.Auxiliary

