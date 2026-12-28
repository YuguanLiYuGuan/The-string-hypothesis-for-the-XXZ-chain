import Bridge.SixStrong
import AnnalsGibbs.ClaudeTBALargeR
import AnnalsGibbs.ClaudeTBABaxB

/-!
Theorems 6.1 and 6.2 for 1/2 < α < 1 from the statements at 1-α (01_statement.tex:103-107, 02_spectrum.tex:268-284).

The chain at α has the roots iπ - w̃, where w̃ are the roots of the transformed chain at 1-α.  The strings of the transformed
chain give strings of the chain at α with the lengths and angles of Definition 1.1.

* `turn`: the strings with the centres f(c) and new numbers of the roots and of the members;
* `Strong.turn`, `nearOn_turn`: the conclusion `Strong` of the first part of Theorem 6.1 and the exponential bound on compact
  sets, which is the conclusion of the second part and of Theorem 6.2, are preserved if the positions of the roots are transformed
  by isometries f, g of the two coordinates;
* `strong_neg`, `nearOn_neg`: the map w̃ ↦ iπ - w̃, for periodic ends; a string with the centre c gives one with the centre -c;
* `strong_shift`, `nearOn_shift`: the map w̃ ↦ w̃ + iπ; the centres are the same, and the order of the members is reversed.  For
  open ends the roots occur in pairs ±w̃ (`exists_mirror`), and iπ - w̃ is the image of the other root of the pair;
* `negS_nearOn`, `shiftS_nearOn`: the bounds of the deviations at one sample, for exponents chosen before the strings.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg

/-! ### Isometries of the two coordinates -/

section Turn
variable {X Z ι : Type*} {len len' : ι → ℕ}

/-- The strings with the centres f(c).  The k-th member of a string of type i is the root σ(a), where a is the member with the
number κ(k) of the given string. -/
def turn {n : ℕ} (S : Strings len X n) (f : X → X) (σ : Equiv.Perm (Fin n)) (κ : ∀ i, Fin (len' i) ≃ Fin (len i)) :
    Strings len' X n where
  m := S.m
  t := S.t
  c s := f (S.c s)
  a s k := σ (S.a s (κ _ k))
  pos s := by
    have h := Fintype.card_congr (κ (S.t s))
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h ▸ S.pos s
  inj := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ h
    have h1 := S.inj (a₁ := ⟨s, κ _ k⟩) (a₂ := ⟨s', κ _ k'⟩) (σ.injective h)
    rw [Sigma.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    rw [(κ _).injective (eq_of_heq h2)]

variable [PseudoMetricSpace X] [MetricSpace Z] {hgt hgt' : ι → ℕ → Z} {f : X ≃ᵢ X} {g : Z → Z} (hg : Isometry g)
  {κ : ∀ i, Fin (len' i) ≃ Fin (len i)} (hκ : ∀ i (k : Fin (len' i)), hgt' i ((k:ℕ)+1) = g (hgt i ((κ i k : ℕ)+1))) {G G' : Set X}
  (hG : f ⁻¹' G' = G)

section One
variable {n : ℕ} {w w' : Fin n → Option (X × Z)} {σ : Equiv.Perm (Fin n)} (hw : ∀ i, w' (σ i) = (w i).map (Prod.map f g))
  {S : Strings len X n} {ε : ℝ}
include hg hκ hw

theorem turn_dist {i : ι} {c : X} {k : Fin (len' i)} {a : Fin n}
    (h : ∃ q, w a = some q ∧ dist q (c, hgt i ((κ i k : ℕ)+1)) ≤ ε) :
    ∃ q, w' (σ a) = some q ∧ dist q (f c, hgt' i ((k:ℕ)+1)) ≤ ε := by
  obtain ⟨q, h1, h2⟩ := h
  refine ⟨(f q.1, g q.2), by rw [hw, h1]; rfl, ?_⟩
  rw [hκ, Prod.dist_eq]
  rw [Prod.dist_eq] at h2
  change max (dist (f q.1) (f c)) (dist (g q.2) (g _)) ≤ ε
  rwa [f.dist_eq, hg.dist_eq]

theorem nearOn_turn_one {i : ι} {K : Set X} (h : S.NearOn hgt w i (f ⁻¹' K) ε) :
    (turn S f σ κ).NearOn hgt' w' i K ε := fun s h1 h2 k => by
  subst h1
  exact turn_dist hg hκ hw (h s rfl h2 (κ _ k))

include hG

theorem near_turn (h : S.Near hgt G w ε) : (turn S f σ κ).Near hgt' G' w' ε := by
  refine ⟨fun s => (hG ▸ h.1 s : S.c s ∈ f ⁻¹' G'), fun s k => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := h.2 s (κ _ k)
  obtain ⟨q', h4, h5⟩ := turn_dist (k := k) hg hκ hw ⟨q, h1, h3⟩
  refine ⟨q', h4, ?_, h5⟩
  rw [hw, h1] at h4
  rw [← Option.some.inj h4]
  exact (hG ▸ h2 : q.1 ∈ f ⁻¹' G')

theorem rest_turn : ((turn S f σ κ).rest G' w').ncard ≤ (S.rest G w).ncard := by
  rw [← ncard_image_of_injective (S.rest G w) σ.injective]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro i ⟨h1, h2⟩
  refine ⟨σ.symm i, ⟨fun s k h => h1 s ((κ _).symm k) ?_, fun q hq => ?_⟩, σ.apply_symm_apply i⟩
  · change σ (S.a s (κ _ ((κ _).symm k))) = i
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
  · have h3 := h2 (f q.1, g q.2) (by rw [← σ.apply_symm_apply i, hw, hq]; rfl)
    rw [← hG]
    exact (f.toHomeomorph.preimage_closure G').subset h3
end One

variable [MeasurableSpace X] [BorelSpace X] {lam : Measure X} (hf : MeasurePreserving f lam lam) {ρ ρ' : ι → X → ℝ}
  (hρ : ∀ i x, ρ' i (f x) = ρ i x) {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w w' : ∀ L ω, Fin (n L ω) → Option (X × Z)} {σ : ∀ L ω, Equiv.Perm (Fin (n L ω))}
  (hw : ∀ L ω i, w' L ω (σ L ω i) = (w L ω i).map (Prod.map f g)) {S : ∀ L ω, Strings len X (n L ω)}
include hg hκ hw hG

include hf hρ in
/-- **Theorem 6.1, first part, under isometries f, g of the two coordinates.** -/
theorem Strong.turn {r : ℕ} {Pos Pos' : ∀ L, Ω L → ι → X → Prop} {h : ℕ → ℝ} (hS : Strong P r lam len hgt ρ G w Pos h S)
    (hP : ∀ L ω i c, Pos L ω i c → Pos' L ω i (f c)) :
    Strong P r lam len' hgt' ρ' G' w' Pos' h fun L ω => turn (S L ω) f (σ L ω) κ := by
  have hsub : ∀ {A B : ∀ L, Set (Ω L)}, Tendsto (fun L => P L (B L)) atTop (𝓝 0) → (∀ L, A L ⊆ B L) →
      Tendsto (fun L => P L (A L)) atTop (𝓝 0) := fun h h' =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun L => measure_mono (h' L)
  refine ⟨⟨fun ε hε => hsub (hS.cover.dev ε hε) fun L ω h1 h2 => h1 (near_turn hg hκ hG (hw L ω) h2),
    fun ε hε => hsub (hS.cover.rest ε hε) fun L ω h1 => ?_, fun i hi φ ε hε => ?_⟩,
    hsub hS.dev fun L ω h1 h2 => h1 (near_turn hg hκ hG (hw L ω) h2),
    hsub hS.pos fun L ω h1 h2 => h1 fun s => hP _ _ _ _ (h2 s),
    hsub hS.sep fun L ω h1 h2 => h1 fun s s' h3 h4 => h2 s s' h3 (f.injective h4)⟩
  · rw [mem_ofPred_eq] at h1 ⊢
    exact h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (rest_turn hg hκ hG (hw L ω))) (Nat.cast_nonneg _))
  · have hi' : 1 ≤ len i := by
      have h1 := Fintype.card_congr (κ i)
      rw [Fintype.card_fin, Fintype.card_fin] at h1
      exact h1 ▸ hi
    have e : ∫ x in G', φ x * ρ' i x ∂lam = ∫ x in G, φ (f x) * ρ i x ∂lam := by
      rw [← hf.setIntegral_preimage_emb f.toHomeomorph.measurableEmbedding (fun x => φ x * ρ' i x) G', hG]
      simp only [hρ]
    rw [e]
    exact hS.cover.cen i hi' (φ.compContinuous ⟨f, f.continuous⟩) ε hε

/-- **Theorem 6.1, second part, and Theorem 6.2, under isometries f, g of the two coordinates.** -/
theorem nearOn_turn {E E' : Set X} (hE : f ⁻¹' E' = E)
    (h : ∀ i, ∀ K : Set X, IsCompact K → K ⊆ G \ E → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn hgt (w L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0)) :
    ∀ i, ∀ K : Set X, IsCompact K → K ⊆ G' \ E' → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun L => P L {ω | ¬ (turn (S L ω) f (σ L ω) κ).NearOn hgt' (w' L ω) i K (Real.exp (-c * L))}) atTop (𝓝 0) := by
  intro i K hK hK'
  obtain ⟨c, hc, h1⟩ := h i (f ⁻¹' K) (f.toHomeomorph.isCompact_preimage.2 hK) (by
    rw [← hG, ← hE, ← preimage_sdiff]; exact preimage_mono hK')
  exact ⟨c, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun L =>
    measure_mono fun ω h2 h3 => h2 (nearOn_turn_one hg hκ (hw L ω) h3)⟩
end Turn

/-! ### The angles α and 1-α -/

section Large
open Ang Plane Axis Lim
variable {α : ℝ}

theorem lenR_large (h : 1/2 < α) (i : Species) : lenR α i = i.len (1-α) := ite_eq_right (not_le.2 h)

theorem angleR_large (h : 1/2 < α) (i : Species) (k : ℕ) : angleR α i k = angle (1-α) i (i.len (1-α) + 1 - k) + π :=
  ite_eq_right (not_le.2 h)

theorem posP_shift (x : ℂ ⊕ Bool) :
    posP (shiftP x) = (posP x).map (Prod.map (IsometryEquiv.refl ℝ) fun θ => θ + ((π:ℝ) : Circ)) := by
  rcases x with w | b
  · change some ((w + (π:ℝ) * Complex.I).re, (((w + (π:ℝ) * Complex.I).im : ℝ) : Circ)) = some (w.re, ((w.im : ℝ) : Circ) + _)
    rw [← AddCircle.coe_add]
    simp
  · rfl

theorem posP_neg (x : ℂ ⊕ Bool) :
    posP (shiftP (negP x)) = (posP x).map (Prod.map (IsometryEquiv.neg ℝ) fun θ => -θ + ((π:ℝ) : Circ)) := by
  rcases x with w | b
  · change some ((-w + (π:ℝ) * Complex.I).re, (((-w + (π:ℝ) * Complex.I).im : ℝ) : Circ)) =
      some (-w.re, -((w.im : ℝ) : Circ) + _)
    rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
    simp
  · rfl

variable {K : ℕ∞} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}
  {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} {ρ : Sp K → ℝ → ℝ} {G : Set ℝ}
  {S : ∀ L ω, Strings (fun i : Sp K => i.1.len (1-α)) ℝ (n L ω)}

/-- The strings of the roots iπ - w̃. -/
def negS (h : 1/2 < α) {n : ℕ} (S : Strings (fun i : Sp K => i.1.len (1-α)) ℝ n) : Strings (fun i : Sp K => lenR α i.1) ℝ n :=
  turn S (IsometryEquiv.neg ℝ) (Equiv.refl _) fun i => finCongr (lenR_large h i.1)

/-- The strings of the roots w̃ + iπ, if the root with the number i is w̃_{σ(i)} + iπ. -/
def shiftS (h : 1/2 < α) {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Strings (fun i : Sp K => i.1.len (1-α)) ℝ n) :
    Strings (fun i : Sp K => lenR α i.1) ℝ n :=
  turn S (IsometryEquiv.refl ℝ) σ.symm fun i => (finCongr (lenR_large h i.1)).trans Fin.revPerm

theorem hgt_neg (h : 1/2 < α) (i : Sp K) (k : Fin (lenR α i.1)) : ((angleR α i.1 ((k:ℕ)+1) : ℝ) : Circ) =
    -((angle (1-α) i.1 ((finCongr (lenR_large h i.1) k : ℕ)+1) : ℝ) : Circ) + ((π:ℝ) : Circ) := by
  have h1 : (k:ℕ) + 1 ≤ i.1.len (1-α) + 1 := by have := k.2.trans_eq (lenR_large h i.1); omega
  rw [angleR_large h, AddCircle.coe_add, angle_flip _ _ h1]
  rfl

theorem hgt_shift (h : 1/2 < α) (i : Sp K) (k : Fin (lenR α i.1)) : ((angleR α i.1 ((k:ℕ)+1) : ℝ) : Circ) =
    ((angle (1-α) i.1 (((finCongr (lenR_large h i.1)).trans Fin.revPerm k : ℕ)+1) : ℝ) : Circ) + ((π:ℝ) : Circ) := by
  have h1 : (k:ℕ) < i.1.len (1-α) := k.2.trans_eq (lenR_large h i.1)
  rw [angleR_large h, AddCircle.coe_add]
  congr 4
  change _ = (Fin.rev (finCongr (lenR_large h i.1) k) : ℕ) + 1
  rw [Fin.val_rev]
  change _ = i.1.len (1-α) - ((k:ℕ)+1) + 1
  omega

/-- **Theorem 6.1, first part, for 1/2 < α < 1 and periodic ends**: the strings of the roots iπ - w̃. -/
theorem strong_neg (h : 1/2 < α) (hρ : ∀ i x, ρ i (-x) = ρ i x) (hG : ∀ x, -x ∈ G ↔ x ∈ G) {q : ℕ}
    {Pos : ∀ L, Ω L → Sp K → ℝ → Prop} {h' : ℕ → ℝ}
    (hS : Strong P q volume (fun i : Sp K => i.1.len (1-α)) (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) ρ G
      (fun L ω i => posP (r L ω i)) Pos h' S) :
    Strong P q volume (fun i : Sp K => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ)) ρ G
      (fun L ω i => posP (shiftP (negP (r L ω i)))) (fun L ω i c => Pos L ω i (-c)) h' fun L ω => negS h (S L ω) :=
  Strong.turn (f := IsometryEquiv.neg ℝ) (g := fun θ : Circ => -θ + ((π:ℝ) : Circ)) (σ := fun _ _ => Equiv.refl _)
    ((isometry_add_right _).comp (IsometryEquiv.neg Circ).isometry) (hgt_neg h) (Set.ext hG)
    (Measure.measurePreserving_neg volume) (fun i x => hρ i x) (fun _ _ _ => posP_neg _) hS
    fun L ω i c hc => by change Pos L ω i (- -c); rwa [neg_neg]

/-- The deviations of the strings with centres in C of the roots iπ - w̃, at one sample. -/
theorem negS_nearOn (h : 1/2 < α) {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {S : Strings (fun i : Sp K => i.1.len (1-α)) ℝ n} {i : Sp K}
    {C : Set ℝ} {η : ℝ}
    (hS : S.NearOn (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) (fun j => posP (r j)) i (Neg.neg ⁻¹' C) η) :
    (negS h S).NearOn (fun i k => ((angleR α i.1 k : ℝ) : Circ)) (fun j => posP (shiftP (negP (r j)))) i C η :=
  nearOn_turn_one (f := IsometryEquiv.neg ℝ) (g := fun θ : Circ => -θ + ((π:ℝ) : Circ)) (σ := Equiv.refl _)
    ((isometry_add_right _).comp (IsometryEquiv.neg Circ).isometry) (hgt_neg h) (fun _ => posP_neg _) hS

/-- **Theorem 6.1, second part, and Theorem 6.2 for 1/2 < α < 1 and periodic ends.** -/
theorem nearOn_neg (h : 1/2 < α) (hG : ∀ x, -x ∈ G ↔ x ∈ G)
    (hS : ∀ i : Sp K, ∀ C : Set ℝ, IsCompact C → C ⊆ G \ {0} → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn
      (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i C (Real.exp (-c * L))}) atTop (𝓝 0)) :
    ∀ i : Sp K, ∀ C : Set ℝ, IsCompact C → C ⊆ G \ {0} → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ (negS h (S L ω)).NearOn
      (fun i k => ((angleR α i.1 k : ℝ) : Circ)) (fun i => posP (shiftP (negP (r L ω i)))) i C (Real.exp (-c * L))})
        atTop (𝓝 0) :=
  nearOn_turn (f := IsometryEquiv.neg ℝ) (g := fun θ : Circ => -θ + ((π:ℝ) : Circ)) (σ := fun _ _ => Equiv.refl _)
    ((isometry_add_right _).comp (IsometryEquiv.neg Circ).isometry) (hgt_neg h) (Set.ext hG) (fun _ _ _ => posP_neg _)
    (E := {0}) (Set.ext fun x => neg_eq_zero (a := x)) hS

/-- The deviations of the strings with centres in C of the roots w̃ + iπ, at one sample. -/
theorem shiftS_nearOn (h : 1/2 < α) {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {S : Strings (fun i : Sp K => i.1.len (1-α)) ℝ n} {i : Sp K}
    {C : Set ℝ} {η : ℝ} {w' : Fin n → Option (ℝ × Circ)} {σ : Equiv.Perm (Fin n)} (hσ : ∀ j, w' j = posP (shiftP (r (σ j))))
    (hS : S.NearOn (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) (fun j => posP (r j)) i C η) :
    (shiftS h σ S).NearOn (fun i k => ((angleR α i.1 k : ℝ) : Circ)) w' i C η :=
  nearOn_turn_one (f := IsometryEquiv.refl ℝ) (g := fun θ : Circ => θ + ((π:ℝ) : Circ)) (σ := σ.symm)
    (isometry_add_right _) (hgt_shift h) (fun j => by rw [hσ, Equiv.apply_symm_apply, posP_shift]) hS

section Shift
variable {w' : ∀ L ω, Fin (n L ω) → Option (ℝ × Circ)} {σ : ∀ L ω, Equiv.Perm (Fin (n L ω))}
  (hσ : ∀ L ω i, w' L ω i = posP (shiftP (r L ω (σ L ω i))))
include hσ

theorem shift_eq (L : ℕ) (ω : Ω L) (i : Fin (n L ω)) : w' L ω ((σ L ω).symm i) =
    (posP (r L ω i)).map (Prod.map (IsometryEquiv.refl ℝ) fun θ => θ + ((π:ℝ) : Circ)) := by
  rw [hσ, Equiv.apply_symm_apply, posP_shift]

/-- **Theorem 6.1, first part, for 1/2 < α < 1**: the strings of the roots w̃ + iπ. -/
theorem strong_shift (h : 1/2 < α) {q : ℕ} {Pos : ∀ L, Ω L → Sp K → ℝ → Prop} {h' : ℕ → ℝ}
    (hS : Strong P q volume (fun i : Sp K => i.1.len (1-α)) (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) ρ G
      (fun L ω i => posP (r L ω i)) Pos h' S) :
    Strong P q volume (fun i : Sp K => lenR α i.1) (fun i k => ((angleR α i.1 k : ℝ) : Circ)) ρ G w' Pos h'
      fun L ω => shiftS h (σ L ω) (S L ω) :=
  Strong.turn (f := IsometryEquiv.refl ℝ) (g := fun θ : Circ => θ + ((π:ℝ) : Circ)) (σ := fun L ω => (σ L ω).symm)
    (isometry_add_right _) (hgt_shift h) rfl (MeasurePreserving.id volume) (fun _ _ => rfl) (shift_eq hσ) hS fun _ _ _ _ hc => hc

/-- **Theorem 6.1, second part, and Theorem 6.2 for 1/2 < α < 1**: the strings of the roots w̃ + iπ. -/
theorem nearOn_shift (h : 1/2 < α)
    (hS : ∀ i : Sp K, ∀ C : Set ℝ, IsCompact C → C ⊆ G \ {0} → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ (S L ω).NearOn
      (fun i k => ((angle (1-α) i.1 k : ℝ) : Circ)) (fun i => posP (r L ω i)) i C (Real.exp (-c * L))}) atTop (𝓝 0)) :
    ∀ i : Sp K, ∀ C : Set ℝ, IsCompact C → C ⊆ G \ {0} → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω |
      ¬ (shiftS h (σ L ω) (S L ω)).NearOn (fun i k => ((angleR α i.1 k : ℝ) : Circ)) (w' L ω) i C (Real.exp (-c * L))})
        atTop (𝓝 0) :=
  nearOn_turn (f := IsometryEquiv.refl ℝ) (g := fun θ : Circ => θ + ((π:ℝ) : Circ)) (σ := fun L ω => (σ L ω).symm)
    (isometry_add_right _) (hgt_shift h) rfl (shift_eq hσ) rfl hS
end Shift

/-- The roots of an even function Q (open ends) occur in pairs ±w̃ on the cylinder, with multiplicities. -/
theorem exists_mirror {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {C : ℂ} (hC : C ≠ 0) (h : ∀ w, Qplane r (-w) = C * Qplane r w) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = cylP (negP (r i)) := by
  have h1 : ∀ x : ℂ ⊕ Bool, ∃ c : ℂ, c ≠ 0 ∧ ∀ w, facP w (negP x) = c * facP (-w) x := fun x => by
    rcases x with v | b
    · refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun w => ?_⟩
      change Complex.sinh ((w - -v) / 2) = -1 * Complex.sinh ((-w - v) / 2)
      rw [neg_one_mul, ← Complex.sinh_neg]
      congr 1; ring
    · refine ⟨1, one_ne_zero, fun w => ?_⟩
      change Complex.exp _ = 1 * Complex.exp _
      rw [one_mul]
      congr 1
      cases b <;> simp <;> ring
  choose c h2 h3 using h1
  obtain ⟨σ, hσ⟩ := Bax.coord_plane.unique (r := r) (r' := fun i => negP (r i)) (C := (∏ i, c (r i)) * C) (C' := 1)
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h2 _) hC) one_ne_zero fun w => by
      have h4 : ∏ i, facP w (negP (r i)) = (∏ i, c (r i)) * Qplane r (-w) := by
        rw [Qplane, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => h3 _ _
      rw [one_mul, h4, h, mul_assoc]
      rfl
  exact ⟨σ, fun i => Bax.κP_cyl (hσ i)⟩

/-- For such a permutation the root iπ - w̃_i is w̃_{σ(i)} + iπ on the cylinder. -/
theorem posP_mirror {x y : ℂ ⊕ Bool} (h : cylP x = cylP (negP y)) : posP (shiftP (negP y)) = posP (shiftP x) := by
  have e : ∀ c, posP c = Sum.elim (fun p : Circ × ℝ => some (p.2, p.1)) (fun _ => none) (cylP c) := fun c => by
    rcases c with w | b <;> rfl
  rw [e, e, cylP_shift, cylP_shift, h]
end Large

#print axioms Strong.turn
#print axioms nearOn_turn
#print axioms strong_neg
#print axioms nearOn_neg
#print axioms strong_shift
#print axioms nearOn_shift
#print axioms exists_mirror
#print axioms negS_nearOn
#print axioms shiftS_nearOn
end XXZ.AnnalsGibbs.TBA.Bridge.Six
