import AnnalsGibbs.ClaudeTBAFrac
import AnnalsGibbs.ClaudeTBAAsgA

/-!
Theorem 6.1, the last step (13b_precision.tex, l. 324-327): from strings over short intervals of centres to strings over all of G.

* `OnPiece`: strings over one open set J of centres, with types in a finite set T, a maximum deviation η and, up to δN, N∫_J ρ_i
  strings of each type i ∈ T;
* `glue`: the union of finitely many families that use different roots;
* `Exhausts`: finitely many disjoint small members of the family 𝒥 of open sets carry all but δ of finitely many of the
  integrals ∫_G ρ_i;
* `fits_of_pieces`: if for every J ∈ 𝒥, every finite T and every δ > 0 there are such strings with probability tending to one,
  then for every ε > 0 there are, with probability tending to one, strings with the error ε in the sense of Theorem A(ii) (`Fits`)
  and the maximum deviation η_L.  A property Φ of the single strings and the difference of the centres of strings of one type are
  preserved.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Function ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw

/-! ### The union of families of strings -/

section Glue
variable {X Z ι 𝔻 : Type*} {len : ι → ℕ} {n : ℕ}

/-- Strings of the same type have different centres. -/
def Sep (S : Strings len X n) : Prop := ∀ s s', S.t s = S.t s' → S.c s = S.c s' → s = s'

/-- The numbering of the strings of all families S a, a ∈ A. -/
def idx (A : Finset 𝔻) (S : 𝔻 → Strings len X n) : Fin (Fintype.card (Σ a : A, Fin (S a).m)) ≃ Σ a : A, Fin (S a).m :=
  (Fintype.equivFin _).symm

theorem idx_inj {A : Finset 𝔻} {S : 𝔻 → Strings len X n}
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ s k s' k', (S a).a s k ≠ (S b).a s' k') (p p' : Σ a : A, Fin (S a).m)
    (k : Fin (len ((S p.1).t p.2))) (k' : Fin (len ((S p'.1).t p'.2))) (h : (S p.1).a p.2 k = (S p'.1).a p'.2 k') :
    p = p' ∧ k.1 = k'.1 := by
  obtain ⟨⟨a, ha⟩, s⟩ := p
  obtain ⟨⟨a', ha'⟩, s'⟩ := p'
  by_cases e : a = a'
  · subst e
    have h1 := (S a).inj (a₁ := ⟨s, k⟩) (a₂ := ⟨s', k'⟩) h
    rw [Sigma.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    exact ⟨rfl, congrArg Fin.val (eq_of_heq h2)⟩
  · exact absurd h (hd a ha a' ha' e _ _ _ _)

/-- The strings of the families S a, a ∈ A, as one family, if no root is used by two of them. -/
def glue (A : Finset 𝔻) (S : 𝔻 → Strings len X n)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ s k s' k', (S a).a s k ≠ (S b).a s' k') : Strings len X n where
  m := Fintype.card (Σ a : A, Fin (S a).m)
  t s := (S (idx A S s).1).t (idx A S s).2
  c s := (S (idx A S s).1).c (idx A S s).2
  a s k := (S (idx A S s).1).a (idx A S s).2 k
  pos s := (S (idx A S s).1).pos _
  inj := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ h
    obtain ⟨h1, h2⟩ := idx_inj hd (idx A S s) (idx A S s') k k' h
    obtain rfl := (idx A S).injective h1
    rw [Fin.ext h2]

variable {A : Finset 𝔻} {S : 𝔻 → Strings len X n} {hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ s k s' k', (S a).a s k ≠ (S b).a s' k'}

/-- A property of single strings (type, centre, members) passes to the union. -/
theorem glue_all {Φ : ∀ i : ι, X → (Fin (len i) → Fin n) → Prop} (h : ∀ a ∈ A, ∀ s, Φ ((S a).t s) ((S a).c s) ((S a).a s))
    (s : Fin (glue A S hd).m) : Φ ((glue A S hd).t s) ((glue A S hd).c s) ((glue A S hd).a s) :=
  h _ (idx A S s).1.2 (idx A S s).2

theorem glue_total (F : ι → X → ℝ) : ∑ s, F ((glue A S hd).t s) ((glue A S hd).c s) =
    ∑ a ∈ A, ∑ s, F ((S a).t s) ((S a).c s) := by
  have h1 : ∑ s, F ((glue A S hd).t s) ((glue A S hd).c s) =
      ∑ p : Σ a : A, Fin (S a).m, F ((S p.1).t p.2) ((S p.1).c p.2) :=
    (idx A S).sum_comp fun p => F ((S p.1).t p.2) ((S p.1).c p.2)
  rw [h1, Fintype.sum_sigma]
  exact Finset.sum_coe_sort A fun a => ∑ s, F ((S a).t s) ((S a).c s)

theorem sum_eq (S : Strings len X n) (i : ι) (f : X → ℝ) :
    S.sum i f = ∑ s, open Classical in if S.t s = i then f (S.c s) else 0 := by
  unfold Strings.sum
  rw [Finset.sum_filter]

theorem glue_sum (i : ι) (f : X → ℝ) : (glue A S hd).sum i f = ∑ a ∈ A, (S a).sum i f := by
  classical
  simp only [sum_eq]
  exact glue_total fun j x => if j = i then f x else 0

/-- Strings of one type in the union have different centres if this holds in each family and no two families have a common
centre. -/
theorem glue_sep (h : ∀ a ∈ A, Sep (S a)) (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ s s', (S a).c s ≠ (S b).c s') :
    Sep (glue A S hd) := by
  intro s s' h1 h2
  refine (idx A S).injective ?_
  change (S (idx A S s).1).t (idx A S s).2 = (S (idx A S s').1).t (idx A S s').2 at h1
  change (S (idx A S s).1).c (idx A S s).2 = (S (idx A S s').1).c (idx A S s').2 at h2
  generalize idx A S s = p at h1 h2 ⊢
  generalize idx A S s' = p' at h1 h2 ⊢
  obtain ⟨⟨a, ha⟩, s⟩ := p
  obtain ⟨⟨a', ha'⟩, s'⟩ := p'
  by_cases e : a = a'
  · subst e
    rw [h a ha s s' h1 h2]
  · exact absurd h2 (hc a ha a' ha' e _ _)

end Glue

/-! ### Strings over one piece -/

section Piece
variable {X Z ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Z]

/-- Strings over the piece J: their types lie in T and their centres in J, every member lies over J at a distance at most η from
its ideal position, and the number of the strings of each type i ∈ T divided by N differs from ∫_J ρ_i by at most δ. -/
structure OnPiece (lam : Measure X) (len : ι → ℕ) (hgt : ι → ℕ → Z) (ρ : ι → X → ℝ) (T : Finset ι) (J : Set X) (N : ℕ)
    {n : ℕ} (w : Fin n → Option (X × Z)) (η δ : ℝ) (S : Strings len X n) : Prop where
  typ : ∀ s, S.t s ∈ T ∧ S.c s ∈ J
  near : ∀ s k, ∃ q, w (S.a s k) = some q ∧ q.1 ∈ J ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ η
  num : ∀ i ∈ T, |S.sum i (fun _ => 1) / N - ∫ x in J, ρ i x ∂lam| ≤ δ

variable {lam : Measure X} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {T : Finset ι} {J : Set X} {N n : ℕ}
  {w : Fin n → Option (X × Z)} {η δ : ℝ}

theorem OnPiece.mono {S : Strings len X n} (h : OnPiece lam len hgt ρ T J N w η δ S) {η' δ' : ℝ} (hη : η ≤ η') (hδ : δ ≤ δ') :
    OnPiece lam len hgt ρ T J N w η' δ' S :=
  ⟨h.typ, fun s k => let ⟨q, h1, h2, h3⟩ := h.near s k; ⟨q, h1, h2, h3.trans hη⟩, fun i hi => (h.num i hi).trans hδ⟩

/-- Strings over disjoint pieces have no root in common. -/
theorem OnPiece.disjoint {J' : Set X} {S S' : Strings len X n} (h : OnPiece lam len hgt ρ T J N w η δ S)
    (h' : OnPiece lam len hgt ρ T J' N w η δ S') (hJ : Disjoint J J') (s : Fin S.m) (k) (s' : Fin S'.m) (k') :
    S.a s k ≠ S'.a s' k' := by
  intro e
  obtain ⟨q, h1, h2, -⟩ := h.near s k
  obtain ⟨q', h3, h4, -⟩ := h'.near s' k'
  rw [e, h3] at h1
  rw [Option.some.inj h1] at h4
  exact disjoint_left.1 hJ h2 h4

/-- The number of the members of strings with types in T. -/
theorem size_eq {S : Strings len X n} (h : ∀ s, S.t s ∈ T) :
    ∑ s, (len (S.t s) : ℝ) = ∑ i ∈ T, (len i : ℝ) * S.sum i fun _ => 1 := by
  classical
  simp only [sum_eq, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (h s)]

theorem sum_one_nonneg (S : Strings len X n) (i : ι) : 0 ≤ S.sum i fun _ => 1 :=
  Finset.sum_nonneg fun _ _ => zero_le_one

/-- The sum of a 1-Lipschitz function over the centres in a small piece. -/
theorem OnPiece.sum_err {S : Strings len X n} (h : OnPiece lam len hgt ρ T J N w η δ S) {c : X} {δ₁ : ℝ}
    (hc : ∀ x ∈ J, dist x c ≤ δ₁) {f : X → ℝ} (hf : LipschitzWith 1 f) (i : ι) :
    |S.sum i f / N - S.sum i (fun _ => 1) / N * f c| ≤ δ₁ * (S.sum i (fun _ => 1) / N) := by
  classical
  have h1 : S.sum i f - S.sum i (fun _ => 1) * f c = ∑ s with S.t s = i, (f (S.c s) - f c) := by
    unfold Strings.sum
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
    simp
  have h2 : |S.sum i f - S.sum i (fun _ => 1) * f c| ≤ δ₁ * S.sum i fun _ => 1 := by
    rw [h1]
    unfold Strings.sum
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    have h3 := hf.dist_le_mul (S.c s) c
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h3
    rw [mul_one]
    exact h3.trans (hc _ (h.typ s).2)
  rw [show S.sum i f / N - S.sum i (fun _ => 1) / N * f c = (S.sum i f - S.sum i (fun _ => 1) * f c) / N by ring, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)

end Piece

/-! ### From the pieces to Theorem A(ii) up to ε -/

section Fits
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}

/-- **The union of the strings over finitely many pieces** satisfies the statements of Theorem A(ii) up to ε, if the pieces are
small and carry almost all strings, and if the numbers of all roots and of the roots over the exterior of G are correct up to
δN. -/
theorem fits_glue (hD : Dn lam len ρ) (hG0 : lam (frontier G) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset ι) (δ₁ : ℝ), (∀ i ∈ T, 1 ≤ len i) ∧ 0 < δ₁ ∧ ∀ (A : Finset ℕ) (I : ℕ → Set X) (c : ℕ → X),
      (∀ a ∈ A, IsOpen (I a) ∧ I a ⊆ G ∧ c a ∈ I a ∧ ∀ x ∈ I a, dist x (c a) ≤ δ₁) → Pairwise (Disjoint on I) →
      (∀ i ∈ T, |∫ x in G, ρ i x ∂lam - ∑ a ∈ A, ∫ x in I a, ρ i x ∂lam| ≤ δ₁) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (N n : ℕ) (w : Fin n → Option (X × Z)) (η : ℝ) (S : ℕ → Strings len X n), 0 < N → η ≤ ε →
        (strP lam len hgt ρ).real ((closure G)ᶜ ×ˢ univ) - δ ≤ (hits w ((closure G)ᶜ ×ˢ univ) : ℝ) / N →
        (n : ℝ) / N ≤ (strP lam len hgt ρ).real univ + δ → (∀ a ∈ A, OnPiece lam len hgt ρ T (I a) N w η δ (S a)) →
        ∃ hd, Fits lam len hgt ρ G N w ε (glue A S hd) ∧ (glue A S hd).Near hgt G w η := by
  classical
  set μ := strP lam len hgt ρ with hμ
  set ν := μ.real univ with hν
  set E : Set (X × Z) := (closure G)ᶜ ×ˢ univ with hE
  have hν0 : 0 ≤ ν := measureReal_nonneg
  obtain ⟨T, hT, hT1, hT2⟩ := types (hgt := hgt) hD hG0 (show 0 < ε/8 by positivity)
  rw [← hμ, ← hν, ← hE] at hT1
  set K : ℝ := ∑ i ∈ T, (len i : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set δ₁ := min 1 (ε / (8 * (K + 1) * (ν + 1))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
  have hd1 : δ₁ * (K + 1) ≤ ε/8 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hε.le (by positivity : 0 ≤ K + 1)) hν0]
  have hd2 : δ₁ * (ν + 1) ≤ ε/8 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hε.le (by positivity : 0 ≤ ν + 1)) hK0]
  refine ⟨T, δ₁, hT, hδ₁0, fun A I c hI hId hloss => ?_⟩
  set C : ℝ := A.card * K with hC
  have hC0 : 0 ≤ C := by positivity
  have hA0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  set δ := ε / (8 * (C + A.card + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hd3 : δ * (C + A.card + 1) = ε/8 := by rw [hδ]; field_simp
  refine ⟨δ, hδ0, fun N n w η S hN hη hU hn hS => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ s k s' k', (S a).a s k ≠ (S b).a s' k' := fun a ha b hb hab s k s' k' =>
    (hS a ha).disjoint (hS b hb) (hId hab) s k s' k'
  have hnear : (glue A S hd).Near hgt G w η :=
    ⟨glue_all (Φ := fun _ c _ => c ∈ G) fun a ha s => (hI a ha).2.1 ((hS a ha).typ s).2,
      glue_all (Φ := fun i c m => ∀ k, ∃ q, w (m k) = some q ∧ q.1 ∈ G ∧ dist q (c, hgt i (k+1)) ≤ η) fun a ha s k =>
        let ⟨q, h1, h2, h3⟩ := (hS a ha).near s k; ⟨q, h1, (hI a ha).2.1 h2, h3⟩⟩
  have htyp : ∀ s, (glue A S hd).t s ∈ T := glue_all (Φ := fun i _ _ => i ∈ T) fun a ha s => ((hS a ha).typ s).1
  -- the numbers y i a = N⁻¹ #{strings of type i over the piece a}
  set y : ι → ℕ → ℝ := fun i a => (S a).sum i (fun _ => 1) / N with hy
  have hy0 : ∀ i a, 0 ≤ y i a := fun i a => div_nonneg (sum_one_nonneg _ _) hN0.le
  have hyJ : ∀ i ∈ T, ∀ a ∈ A, |y i a - ∫ x in I a, ρ i x ∂lam| ≤ δ := fun i hi a ha => (hS a ha).num i hi
  refine ⟨hd, ⟨hnear.mono hη, ?_, fun i hi f hf hf1 => ?_⟩, hnear⟩
  · -- the remaining roots
    have h4 := Strings.count hnear
    rw [le_div_iff₀ hN0] at hU
    rw [div_le_iff₀ hN0] at hn
    have h6 : (((glue A S hd).rest G w).ncard : ℝ) + ∑ j, (len ((glue A S hd).t j) : ℝ) + hits w E = n := by exact_mod_cast h4
    rw [size_eq htyp] at h6
    have h7 : N * (∑ i ∈ T, (len i : ℝ) * ∫ x in G, ρ i x ∂lam - K * δ₁ - δ * C) ≤
        ∑ i ∈ T, (len i : ℝ) * (glue A S hd).sum i fun _ => 1 := by
      have h8 : ∀ i ∈ T, N * ((len i : ℝ) * ∫ x in G, ρ i x ∂lam - len i * δ₁ - δ * (A.card * len i)) ≤
          (len i : ℝ) * (glue A S hd).sum i fun _ => 1 := by
        intro i hi
        have h9 : ∑ a ∈ A, (∫ x in I a, ρ i x ∂lam - δ) ≤ ∑ a ∈ A, y i a :=
          Finset.sum_le_sum fun a ha => by linarith [(abs_le.1 (hyJ i hi a ha)).1]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, le_div_iff₀ hN0,
          ← glue_sum (hd := hd)] at h9
        have h10 := (abs_le.1 (hloss i hi)).2
        have h12 : (∫ x in G, ρ i x ∂lam - δ₁ - A.card * δ) * N ≤ (glue A S hd).sum i fun _ => 1 :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) hN0.le) h9
        calc _ = (len i : ℝ) * ((∫ x in G, ρ i x ∂lam - δ₁ - A.card * δ) * N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h8)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have h8 : δ₁ * K ≤ ε/8 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le) hd1
    have h9 : δ * (C + 1) ≤ ε/8 := by
      rw [← hd3]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have h10 : (((glue A S hd).rest G w).ncard : ℝ) ≤ N * (ε/8 + K * δ₁ + δ * C + 2 * δ) := by nlinarith
    refine h10.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hN0.le
  · rw [glue_sum, Finset.sum_div]
    by_cases hiT : i ∈ T
    · have h4 := cen_err (lam := lam) hδ₁0.le hI hId (hD.int i hi) (hD.nonneg i hi) (y := y i) (η := δ) (hyJ i hiT) hf hf1
      have h5 : |∑ a ∈ A, (S a).sum i f / N - ∑ a ∈ A, y i a * f (c a)| ≤ δ₁ * ∑ a ∈ A, y i a := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => (hS a ha).sum_err (hI a ha).2.2.2 hf i)
      have h6 := int_le_mass (hgt := hgt) hD hi G
      have h7 := abs_le.1 (hloss i hiT)
      have h8 : ∑ a ∈ A, y i a ≤ ∫ x in G, ρ i x ∂lam + δ₁ + A.card * δ := by
        have : ∑ a ∈ A, y i a ≤ ∑ a ∈ A, (∫ x in I a, ρ i x ∂lam + δ) :=
          Finset.sum_le_sum fun a ha => by linarith [(abs_le.1 (hyJ i hiT a ha)).2]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
        linarith [h7.1]
      have h9 : δ * A.card ≤ ε/8 := by
        rw [← hd3]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      have h10 : δ₁ * ∑ a ∈ A, y i a ≤ δ₁ * (ν + 1) + A.card * δ := by
        have a1 := mul_le_mul_of_nonneg_left h8 hδ₁0.le
        have a2 : δ₁ * (A.card * δ) ≤ 1 * (A.card * δ) := mul_le_mul_of_nonneg_right hδ₁1 (by positivity)
        have a3 : δ₁ * (∫ x in G, ρ i x ∂lam + δ₁) ≤ δ₁ * (ν + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le
        nlinarith
      have h11 : δ₁ * ∫ x in G, ρ i x ∂lam ≤ δ₁ * (ν + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le
      have h12 : δ₁ ≤ δ₁ * (ν + 1) := le_mul_of_one_le_right hδ₁0.le (by linarith)
      have h13 := abs_sub_le (∑ a ∈ A, (S a).sum i f / N) (∑ a ∈ A, y i a * f (c a)) (∫ x in G, f x * ρ i x ∂lam)
      linarith [h7.2]
    · have h4 : ∀ a ∈ A, (S a).sum i f / N = 0 := fun a ha => by
        rw [sum_eq, Finset.sum_eq_zero, zero_div]
        intro s _
        exact ite_eq_right (show ¬ (S a).t s = i from fun e => hiT (e ▸ ((hS a ha).typ s).1))
      rw [Finset.sum_eq_zero h4, zero_sub, abs_neg]
      refine (abs_int_le (hD.int i hi).integrableOn (ae_restrict_of_ae ((hD.nonneg i hi).mono fun x hx => ?_))).trans
        ((hT2 i hi hiT).trans (by linarith))
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_of_le_one_left hx (hf1 x)

/-- Finitely many disjoint members of 𝒥 with radius at most δ carry all but δ of finitely many of the integrals ∫_G ρ_i. -/
def Exhausts (lam : Measure X) (len : ι → ℕ) (ρ : ι → X → ℝ) (G : Set X) (𝒥 : Set (Set X)) : Prop :=
  ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → ∃ (A : Finset ℕ) (I : ℕ → Set X) (c : ℕ → X),
    (∀ a ∈ A, I a ∈ 𝒥 ∧ IsOpen (I a) ∧ I a ⊆ G ∧ c a ∈ I a ∧ ∀ x ∈ I a, dist x (c a) ≤ δ) ∧ Pairwise (Disjoint on I) ∧
    ∀ i ∈ T, |∫ x in G, ρ i x ∂lam - ∑ a ∈ A, ∫ x in I a, ρ i x ∂lam| ≤ δ

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {N : ℕ → ℕ}

/-- **From the pieces to all centres** (13b_precision.tex, l. 324-327).  Let the roots satisfy the weak convergence of Theorem
A(i), and let 𝒥 exhaust G.  Suppose that for every J ∈ 𝒥, every finite set T of types and every δ > 0, with probability tending
to one, there are strings over J with types in T, deviation at most η_L → 0 and the correct numbers up to δN, which have the
property Φ and different centres for strings of one type.  Then for every ε > 0, with probability tending to one, there are
strings with these properties that satisfy the statements of Theorem A(ii) up to ε. -/
theorem fits_of_pieces (hN : Tendsto N atTop atTop) (h : RootsTo P N w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    (hG0 : lam (frontier G) = 0) {𝒥 : Set (Set X)} (h𝒥 : Exhausts lam len ρ G 𝒥) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    {Φ : ∀ L ω (i : ι), X → (Fin (len i) → Fin (n L ω)) → Prop}
    (hP : ∀ J ∈ 𝒥, ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ → Tendsto (fun L => P L {ω | ¬ ∃ S,
      OnPiece lam len hgt ρ T J (N L) (w L ω) (η L) δ S ∧ (∀ s, Φ L ω (S.t s) (S.c s) (S.a s)) ∧ Sep S}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ¬ ∃ S, Fits lam len hgt ρ G (N L) (w L ω) ε S ∧ S.Near hgt G (w L ω) (η L) ∧
      (∀ s, Φ L ω (S.t s) (S.c s) (S.a s)) ∧ Sep S}) atTop (𝓝 0) := by
  classical
  obtain ⟨T, δ₁, hT, hδ₁, key⟩ := fits_glue (hgt := hgt) hD hG0 hε
  obtain ⟨A, I, c, hI, hId, hloss⟩ := h𝒥 T hT δ₁ hδ₁
  obtain ⟨δ, hδ, key⟩ := key A I c (fun a ha => (hI a ha).2) hId hloss
  set E : Set (X × Z) := (closure G)ᶜ ×ˢ univ with hE
  have hEo : IsOpen E := isClosed_closure.isOpen_compl.prod isOpen_univ
  let B : ℕ → ∀ L, Set (Ω L) := fun a L => {ω | ¬ ∃ S, OnPiece lam len hgt ρ T (I a) (N L) (w L ω) (η L) δ S ∧
    (∀ s, Φ L ω (S.t s) (S.c s) (S.a s)) ∧ Sep S}
  have h1 : Tendsto (fun L => ∑ a ∈ A, P L (B a L) + (P L {ω | (hits (w L ω) E : ℝ) / N L < (strP lam len hgt ρ).real E - δ} +
      P L {ω | δ ≤ |(n L ω : ℝ) / N L - (strP lam len hgt ρ).real univ|})) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (f := fun a L => P L (B a L)) A fun a ha => hP (I a) (hI a ha).1 T hT δ hδ
    have h3 := h2.add ((h.lower E hEo δ hδ).add (h.total δ hδ))
    rwa [Finset.sum_const_zero, add_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun L => zero_le) ?_
  filter_upwards [hN.eventually_gt_atTop 0, hη.eventually (Iic_mem_nhds hε)] with L hL hηL
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le (⋃ a ∈ A, B a L) _).trans
    (add_le_add (measure_biUnion_finset_le _ _) (measure_union_le _ _)))
  by_contra hn
  simp only [B, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_le, exists_prop, not_and, not_forall,
    not_not] at hn
  obtain ⟨h2, h3, h4⟩ := hn
  have h5 : ∀ a, ∃ S : Strings len X (n L ω), a ∈ A → OnPiece lam len hgt ρ T (I a) (N L) (w L ω) (η L) δ S ∧
      (∀ s, Φ L ω (S.t s) (S.c s) (S.a s)) ∧ Sep S := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨S, a1, a2, a3⟩ := h2 a ha
      exact ⟨S, fun _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨noStrings len X _, fun h => absurd h ha⟩
  choose S hS using h5
  obtain ⟨hd, h6, h7⟩ := key (N L) (n L ω) (w L ω) (η L) S hL hηL h3 (by linarith [(abs_lt.1 h4).2]) fun a ha => (hS a ha).1
  refine hω ⟨_, h6, h7, glue_all fun a ha s => (hS a ha).2.1 s,
    glue_sep (fun a ha => (hS a ha).2.2) fun a ha b hb hab s s' e => ?_⟩
  exact disjoint_left.1 (hId hab) ((hS a ha).1.typ s).2 (e ▸ ((hS b hb).1.typ s').2)

end Fits

#print axioms fits_glue
#print axioms fits_of_pieces
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
