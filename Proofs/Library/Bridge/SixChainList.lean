import Bridge.SixState
import AnnalsGibbs.ClaudeTBAMainE3

/-!
Two lists of the string types for 0 < α ≤ 1/2: the recorded triples j = 1, 2, … of Definition 1.1 (`Main.Listed`), which the
statement files use, and the types U_j, V_J of the library (`Sp`).

* `rename`: strings with other names of the types; `StrongStrings.rename`, `FixedWith.rename`, `ExpWith.rename` and
  `occupied_rename`: the assertions of Theorems 6.1 and 6.2 do not depend on the names.
* `kinds`: the bijection between the two lists; `kinds_len`, `kinds_angle`, `kinds_rho`, `kinds_tot`: the lengths, the angles
  and the densities are the same.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main

/-! ### Other names of the types -/

section Rename
variable {ι κ : Type*} (φ : κ ≃ ι) {u : ι → ℕ} {u' : κ → ℕ} (hu : ∀ j, u' j = u (φ j))

theorem rename_len (i : ι) (hu : ∀ j, u' j = u (φ j)) : u' (φ.symm i) = u i := by rw [hu, φ.apply_symm_apply]

/-- The same strings, where the type i has the name φ⁻¹(i). -/
def rename {m : ℕ} (S : Choice u m) : Choice u' m where
  num := S.num
  typ s := φ.symm (S.typ s)
  cen := S.cen
  mem s k := S.mem s (Fin.cast (rename_len φ _ hu) k)
  pos s := (rename_len φ _ hu).symm ▸ S.pos s
  inj := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ h
    have h1 := S.inj (a₁ := ⟨s, Fin.cast (rename_len φ _ hu) k⟩) (a₂ := ⟨s', Fin.cast (rename_len φ _ hu) k'⟩) h
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.1 h1
    subst h2
    rw [Fin.cast_injective _ (eq_of_heq h3)]

variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {θ : ι → ℕ → ℝ} {θ' : κ → ℕ → ℝ} (hθ : ∀ j k, θ' j k = θ (φ j) k) {ρ : ι → ℝ → ℝ}
  {ρ' : κ → ℝ → ℝ} (hρ : ∀ j, ρ' j = ρ (φ j)) {S : ∀ n ω, Choice u (m n ω)}

include hθ in
theorem rename_tight {n : ℕ} {ω : Ω n} {ε : ℝ} {s : Fin (S n ω).num} (h : R.Tight θ (w n ω) (S n ω) ε s) :
    R.Tight θ' (w n ω) (rename φ hu (S n ω)) ε s := fun k => by
  obtain ⟨x, h1, l, h2⟩ := h (Fin.cast (rename_len φ _ hu) k)
  refine ⟨x, h1, l, ?_⟩
  change ‖x - (((S n ω).cen s : ℂ) + (θ' (φ.symm ((S n ω).typ s)) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ ε
  rw [hθ, φ.apply_symm_apply]
  exact h2

open Classical in
include hθ hρ in
theorem cover_rename (h : R.StringsCover P e w u θ ρ S) : R.StringsCover P e w u' θ' ρ' fun n ω => rename φ hu (S n ω) := by
  refine ⟨fun ε hε => (h.dev ε hε).congr fun n => ?_, fun ε hε => (h.rest ε hε).congr fun n => ?_, fun j hj g h1 h2 h3 ε hε => ?_⟩
  · congr 1
    ext ω
    refine not_congr (forall_congr' fun s => and_congr Iff.rfl ?_)
    have h4 : ∀ k : ℕ, θ' (φ.symm ((S n ω).typ s)) k = θ ((S n ω).typ s) k := fun k => by rw [hθ, φ.apply_symm_apply]
    constructor
    · intro h5 k
      obtain ⟨x, h6, h7, l, h8⟩ := h5 (Fin.cast (rename_len φ _ hu) k)
      refine ⟨x, h6, h7, l, ?_⟩
      change ‖x - (((S n ω).cen s : ℂ) + (θ' (φ.symm ((S n ω).typ s)) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ ε
      rw [h4]; exact h8
    · intro h5 k
      obtain ⟨x, h6, h7, l, h8⟩ := h5 (Fin.cast (rename_len φ _ hu).symm k)
      refine ⟨x, h6, h7, l, ?_⟩
      change ‖x - (((S n ω).cen s : ℂ) + (θ' (φ.symm ((S n ω).typ s)) (k+1) : ℂ) * Complex.I) - l * R.p‖ ≤ ε at h8
      rw [h4] at h8; exact h8
  · congr 1
    ext ω
    have h4 : ∀ i, (∀ s k, (S n ω).mem s k ≠ i) ↔ ∀ s k, (rename φ hu (S n ω)).mem s k ≠ i := fun i =>
      ⟨fun h5 s k => h5 s _, fun h5 s k => h5 s (Fin.cast (rename_len φ _ hu).symm k)⟩
    simp only [h4, mem_ofPred_eq]
  · have h4 := h.cen (φ j) (by rw [← hu]; exact hj) g h1 h2 h3 ε hε
    refine h4.congr fun n => ?_
    congr 1
    ext ω
    have h5 : ∀ s : Fin (S n ω).num, (if φ.symm ((S n ω).typ s) = j then g ((S n ω).cen s) else 0) =
        if (S n ω).typ s = φ j then g ((S n ω).cen s) else 0 := fun s =>
      ite_congr (propext φ.symm_apply_eq) (fun _ => rfl) fun _ => rfl
    have h6 := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => h5 s
    change _ ↔ ε ≤ |(∑ s : Fin (S n ω).num, if φ.symm ((S n ω).typ s) = j then g ((S n ω).cen s) else 0) / _ - _|
    rw [h6, hρ]
    exact Iff.rfl

include hθ hρ in
/-- `StrongStrings` with other names of the types. -/
theorem StrongStrings.rename {A : ∀ n, Ω n → ι → Set ℝ} {A' : ∀ n, Ω n → κ → Set ℝ} (hA : ∀ n ω j, A n ω (φ j) ⊆ A' n ω j)
    {h : ℕ → ℝ} (hS : StrongStrings R P e w u θ ρ A h S) :
    StrongStrings R P e w u' θ' ρ' A' h fun n ω => Six.rename φ hu (S n ω) := by
  have mono : ∀ {A B : ∀ n, Set (Ω n)}, Tendsto (fun n => P n (A n)) atTop (𝓝 0) → (∀ n, B n ⊆ A n) →
      Tendsto (fun n => P n (B n)) atTop (𝓝 0) := fun h1 h2 =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => measure_mono (h2 n)
  refine ⟨cover_rename φ hu hθ hρ hS.cover, mono hS.dev fun n ω h1 h2 => h1 fun s => rename_tight φ hu hθ (h2 s),
    mono hS.pos fun n ω h1 h2 => h1 fun s => hA _ _ _ ?_, mono hS.sep fun n ω h1 h2 => h1 fun s s' h3 h4 =>
      h2 s s' (φ.symm.injective h3) h4⟩
  change (S n ω).cen s ∈ A n ω (φ (φ.symm ((S n ω).typ s)))
  rw [φ.apply_symm_apply]
  exact h2 s

include hθ in
theorem FixedWith.rename {c : ι → ℝ → ℝ → ℝ} (h : FixedWith R P e w u θ c S) :
    FixedWith R P e w u' θ' (fun j => c (φ j)) fun n ω => Six.rename φ hu (S n ω) := fun j hj a₁ a₂ ha =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (φ j) (by rw [← hu]; exact hj) a₁ a₂ ha) (fun _ => zero_le)
    fun _ => measure_mono fun _ h1 h2 => h1 fun s h3 h4 => rename_tight φ hu hθ (h2 s (φ.symm_apply_eq.1 h3) h4)

include hθ in
theorem ExpWith.rename {c : ℝ → ℝ → ℝ} (h : ExpWith R P e w u θ c S) :
    ExpWith R P e w u' θ' c fun n ω => Six.rename φ hu (S n ω) := fun a₁ a₂ ha =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h a₁ a₂ ha) (fun _ => zero_le)
    fun _ => measure_mono fun _ h1 h2 => h1 fun s h4 => rename_tight φ hu hθ (h2 s h4)

theorem occupied_rename (j : κ) : occupiedBy (fun n ω => Six.rename φ hu (S n ω)) j = occupiedBy S (φ j) := by
  funext n ω
  ext x
  exact exists_congr fun s => and_congr φ.symm_apply_eq Iff.rfl
end Rename

/-! ### The two lists for 0 < α ≤ 1/2 -/

section Kinds
open Plane
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {Λ : ℕ∞} (hΛ : Λ = len α)

/-- The recorded triples of Definition 1.1 and the types of a table with Λ rows. -/
def kinds : {j : ℕ // Main.Listed α j} ≃ Sp Λ :=
  (listEquiv h0 h).trans (Equiv.subtypeEquivRight fun i => by rw [hΛ])

theorem kinds_val (j : {j : ℕ // Main.Listed α j}) : (kinds h0 h hΛ j).1 = kind α j := rfl

theorem kinds_symm (i : Sp Λ) : kind α ((kinds h0 h hΛ).symm i) = i.1 :=
  congrArg Subtype.val ((kinds h0 h hΛ).apply_symm_apply i)

theorem kinds_len (j : {j : ℕ // Main.Listed α j}) : (entry α j).u = (kinds h0 h hΛ j).1.len α := (entry_eq j.2).1

theorem kinds_angle (j : {j : ℕ // Main.Listed α j}) (k : ℕ) : theta α j k = angle α (kinds h0 h hΛ j).1 k := theta_eq j.2 k

include h0 h hΛ in
theorem kinds_pos (i : Sp Λ) : 1 ≤ i.1.len α := by
  subst hΛ
  exact (Species.data (isLen_len h0 h) i.1 (Species.idx_mem i.2)).len_pos

theorem kinds_rho {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) (j : {j : ℕ // Main.Listed α j}) :
    rhoP α z l T j = spd (rhoE Λ α b z) (tauE Λ α b z) (kinds h0 h hΛ j).1 := by
  subst hΛ
  exact rhoP_eq h0 h hS j.2

theorem kinds_tot {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) (j : {j : ℕ // Main.Listed α j}) :
    totP α T j = TE α b z (kinds h0 h hΛ j).1.idx := by
  have h1 := Species.idx_mem (listed_mem h0 h j.2)
  rw [totP_eq h0 h j.2]
  exact (hS.eq_lib h0 h h1.1 h1.2).2.1
end Kinds

#print axioms StrongStrings.rename
#print axioms kinds_rho
#print axioms kinds_tot
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
