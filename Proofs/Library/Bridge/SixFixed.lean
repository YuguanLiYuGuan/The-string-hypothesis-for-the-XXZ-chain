import Bridge.SixStrong

/-!
Theorem 6.2 (13c_distinct.tex, l. 2-7; proof, l. 246-271) from the loss of few strings.

* `fits_sub`: if strings with few members altogether are removed, the statements of Theorem A(ii) remain true up to ε + κ;
* `far`: the strings of type i with centre in K and with a deviation larger than δ.

The theorem itself, for exponents chosen before h, is `fixed_of_rates` in `SixRates`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

theorem sum_biUnion_le {α β : Type*} [DecidableEq β] {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) (F : Finset α) (t : α → Finset β) :
    ∑ b ∈ F.biUnion t, f b ≤ ∑ a ∈ F, ∑ b ∈ t a, f b := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := F.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ F.biUnion t) => hf b]

/-! ### Removing strings -/

section Sub
variable {X Z ι : Type*} {len : ι → ℕ} {n : ℕ}

theorem sub_total (S : Strings len X n) (A : Finset (Fin S.m)) (F : ι → X → ℝ) :
    ∑ s, F ((S.sub A).t s) ((S.sub A).c s) = ∑ s ∈ A, F (S.t s) (S.c s) := by
  change ∑ s : Fin A.card, F (S.t (A.orderEmbOfFin rfl s)) (S.c (A.orderEmbOfFin rfl s)) = _
  rw [← Finset.sum_image (f := fun s => F (S.t s) (S.c s)) (s := Finset.univ) (g := A.orderEmbOfFin rfl)
    fun a _ b _ h => (A.orderEmbOfFin rfl).injective h]
  congr 1
  ext s
  simp

/-- The strings of S.sub A are strings of S. -/
theorem sub_all {S : Strings len X n} {A : Finset (Fin S.m)} {Φ : ∀ i : ι, X → (Fin (len i) → Fin n) → Prop}
    (h : ∀ s ∈ A, Φ (S.t s) (S.c s) (S.a s)) (s : Fin (S.sub A).m) : Φ ((S.sub A).t s) ((S.sub A).c s) ((S.sub A).a s) :=
  h _ (A.orderEmbOfFin_mem rfl s)

theorem sub_sep {S : Strings len X n} (h : Sep S) (A : Finset (Fin S.m)) : Sep (S.sub A) := fun s s' h1 h2 =>
  (A.orderEmbOfFin rfl).injective (h (A.orderEmbOfFin rfl s) (A.orderEmbOfFin rfl s') h1 h2)

variable [PseudoMetricSpace X] [PseudoMetricSpace Z] {hgt : ι → ℕ → Z} {w : Fin n → Option (X × Z)} {G : Set X}

theorem sub_near {S : Strings len X n} {δ : ℝ} (h : S.Near hgt G w δ) (A : Finset (Fin S.m)) : (S.sub A).Near hgt G w δ :=
  ⟨sub_all (Φ := fun _ c _ => c ∈ G) fun s _ => h.1 s,
    sub_all (Φ := fun i c m => ∀ k, ∃ q, w (m k) = some q ∧ q.1 ∈ G ∧ dist q (c, hgt i (k+1)) ≤ δ) fun s _ => h.2 s⟩

/-- The strings of type i with centre in K whose largest deviation is larger than δ. -/
def far (S : Strings len X n) (hgt : ι → ℕ → Z) (w : Fin n → Option (X × Z)) (i : ι) (K : Set X) (δ : ℝ) : Set (Fin S.m) :=
  {s | S.t s = i ∧ S.c s ∈ K ∧ ¬ ∀ k, ∃ q, w (S.a s k) = some q ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ δ}

variable [MeasurableSpace X] {lam : Measure X} {ρ : ι → X → ℝ} {N : ℕ} {ε κ : ℝ}

theorem fits_mono {S : Strings len X n} (h : Fits lam len hgt ρ G N w ε S) (hε : ε ≤ κ) : Fits lam len hgt ρ G N w κ S :=
  ⟨h.near.mono hε, h.rest.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)),
    fun i hi f h1 h2 => (h.cen i hi f h1 h2).trans hε⟩

/-- **Removing strings with at most κN members altogether** changes the error by at most κ. -/
theorem fits_sub {S : Strings len X n} (h : Fits lam len hgt ρ G N w ε S) (hκ : 0 ≤ κ) {A : Finset (Fin S.m)}
    (hA : ∑ s ∈ Aᶜ, (len (S.t s) : ℝ) ≤ κ * N) : Fits lam len hgt ρ G N w (ε + κ) (S.sub A) := by
  classical
  have h1 := sub_near h.near A
  refine ⟨h1.mono (by linarith), ?_, fun i hi f hf hf1 => ?_⟩
  · have h2 := Strings.count h.near
    have h3 := Strings.count h1
    have h4 : ∑ s, (len ((S.sub A).t s) : ℝ) = ∑ s ∈ A, (len (S.t s) : ℝ) := sub_total S A fun i _ => (len i : ℝ)
    have h5 := Finset.sum_add_sum_compl A fun s => (len (S.t s) : ℝ)
    have h6 : ((S.rest G w).ncard : ℝ) + ∑ s, (len (S.t s) : ℝ) + hits w ((closure G)ᶜ ×ˢ univ) = n := by exact_mod_cast h2
    have h7 : (((S.sub A).rest G w).ncard : ℝ) + ∑ s, (len ((S.sub A).t s) : ℝ) + hits w ((closure G)ᶜ ×ˢ univ) = n := by
      exact_mod_cast h3
    rw [h4] at h7
    linarith [h.rest]
  · have h2 : (S.sub A).sum i f = S.sum i f - ∑ s ∈ Aᶜ, if S.t s = i then f (S.c s) else 0 := by
      rw [sum_eq, sum_eq]
      have e1 : ∑ s, (if (S.sub A).t s = i then f ((S.sub A).c s) else 0) = ∑ s ∈ A, if S.t s = i then f (S.c s) else 0 := by
        convert sub_total S A fun j x => if j = i then f x else 0
      have e2 := Finset.sum_add_sum_compl A fun s => if S.t s = i then f (S.c s) else 0
      have e3 : ∑ s, (open Classical in if (S.sub A).t s = i then f ((S.sub A).c s) else 0) =
          ∑ s, if (S.sub A).t s = i then f ((S.sub A).c s) else 0 := Finset.sum_congr rfl fun s _ => by congr
      have e4 : ∑ s, (open Classical in if S.t s = i then f (S.c s) else 0) = ∑ s, if S.t s = i then f (S.c s) else 0 :=
        Finset.sum_congr rfl fun s _ => by congr
      rw [e3, e4, e1, ← e2]
      ring
    have h3 : |∑ s ∈ Aᶜ, if S.t s = i then f (S.c s) else 0| ≤ κ * N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => ?_).trans hA)
      have h4 : (1:ℝ) ≤ len (S.t s) := by exact_mod_cast S.pos s
      split_ifs
      · exact (hf1 _).trans h4
      · rw [abs_zero]; linarith
    have h4 : |(∑ s ∈ Aᶜ, if S.t s = i then f (S.c s) else 0) / N| ≤ κ := by
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ h3
    have h5 := h.cen i hi f hf hf1
    rw [h2, sub_div, sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add h5 h4)

end Sub

#print axioms fits_sub
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
