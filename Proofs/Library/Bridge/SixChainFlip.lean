import Bridge.SixState
import Bridge.SixLarge
import Bridge.LinesBasis
import AnnalsGibbs.ClaudeTBAMainE3
import AnnalsGibbs.ClaudeTBAMainI8

/-!
The strings of a chain with Δ = cos πα, 1/2 < α < 1, from those of the transformed chain at the angle β = 1-α
(01_statement.tex, l. 32-34 and 103-107, 02_spectrum.tex, l. 262-284), in the notation of the statement files.

The chain has the roots iπ - w̃, where w̃ are the roots of the transformed chain.  For periodic chains a string of roots w̃ with
the centre c gives a string with the centre -c.  For open chains the roots occur in pairs ±w̃, and iπ - w̃ is, modulo 2πi, the
image of the other root of the pair under w̃ ↦ w̃ + iπ; a string with the centre c > 0 gives a string with the same centre.

* `sgn`: the sign s in the map c ↦ sc of the centres; `flip`: the strings with these centres.
* `flip_strong`, `flip_fixed`, `flip_exp`, `flip_density`: Theorem 6.1, first sentence, Theorem 6.2, and the second and the third
  sentence of Theorem 6.1, for the strings `flip`.
* `exists_pairing`: the numbers of the paired roots, for the roots of a joint eigenbasis.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines

/-! ### The centres -/

/-- The sign s in the map c ↦ sc of the centres: -1 for periodic and 1 for open chains. -/
def sgn (e : Bdry) : ℤ := if e.r = 1 then -1 else 1

theorem sgn_cases (e : Bdry) : (e.r = 1 ∧ sgn e = -1 ∧ ∀ β, (hyperbolic β).centres e = univ) ∨
    (e.r = 2 ∧ sgn e = 1 ∧ ∀ β, (hyperbolic β).centres e = Ioi 0) := by
  cases e with
  | periodic φ => exact Or.inl ⟨rfl, rfl, fun _ => rfl⟩
  | opened gm gp rev => exact Or.inr ⟨rfl, rfl, fun _ => rfl⟩

theorem sgn_sq (e : Bdry) : ((sgn e : ℤ) : ℝ) * ((sgn e : ℤ) : ℝ) = 1 := by
  rcases sgn_cases e with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> norm_num

theorem sgn_mul (e : Bdry) (x : ℝ) : (sgn e : ℝ) * ((sgn e : ℝ) * x) = x := by rw [← mul_assoc, sgn_sq, one_mul]

theorem sgn_norm (e : Bdry) (x : ℂ) : ‖((sgn e : ℤ) : ℂ) * x‖ = ‖x‖ := by
  rcases sgn_cases e with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp

theorem period_re (β : ℝ) : (hyperbolic β).p.re = 0 := by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp

theorem phys_sgn {α β : ℝ} {e : Bdry} {x y : ℂ} (h : y.re = sgn e * x.re) (hx : (hyperbolic β).Phys e x) :
    (hyperbolic α).Phys e y := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [period_re, mul_zero, add_zero] at hk ⊢
  rcases sgn_cases e with ⟨-, -, h2⟩ | ⟨-, h1, h2⟩
  · rw [h2]; exact mem_univ _
  · rw [h2] at hk ⊢; rwa [h, h1, Int.cast_one, one_mul]

theorem inner_sgn {α β : ℝ} {e : Bdry} {x : ℝ} (h : x ∈ (hyperbolic α).inner e) : (sgn e : ℝ) * x ∈ (hyperbolic β).inner e := by
  obtain ⟨h3, h4⟩ := h
  refine ⟨?_, fun k hk => h4 k ?_⟩
  · rcases sgn_cases e with ⟨-, -, h2⟩ | ⟨-, h1, h2⟩
    · rw [h2]; exact mem_univ _
    · rw [h2] at h3 ⊢; rwa [h1, Int.cast_one, one_mul]
  · rw [period_re, mul_zero] at hk ⊢
    have h5 := congrArg (fun y => (sgn e : ℝ) * y) hk
    simp only [mul_zero] at h5
    rwa [mul_left_comm, sgn_mul] at h5

/-! ### The strings -/

/-- The strings with the centres sc.  The k-th member of a string of the type j is the root σ(a), where a is the member with the
number κ(k) of the given string. -/
def flip {ι : Type*} {u u' : ι → ℕ} (s : ℤ) (κ : ∀ j, Fin (u' j) ≃ Fin (u j)) {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Choice u m) :
    Choice u' m where
  num := S.num
  typ := S.typ
  cen t := s * S.cen t
  mem t k := σ (S.mem t (κ _ k))
  pos t := by
    have h := Fintype.card_congr (κ (S.typ t))
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h ▸ S.pos t
  inj := by
    rintro ⟨t, k⟩ ⟨t', k'⟩ h
    have h1 := S.inj (a₁ := ⟨t, κ _ k⟩) (a₂ := ⟨t', κ _ k'⟩) (σ.injective h)
    rw [Sigma.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    rw [(κ _).injective (eq_of_heq h2)]

section Flip
variable {α β : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w w' : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ι : Type*} {u u' : ι → ℕ} {θ θ' : ι → ℕ → ℝ} {κ : ∀ j, Fin (u' j) ≃ Fin (u j)}
  {σ : ∀ n ω, Equiv.Perm (Fin (m n ω))} {S : ∀ n ω, Choice u (m n ω)}
  (hθ : ∀ j (k : Fin (u' j)), ∃ l : ℤ, θ' j ((k:ℕ)+1) = sgn e * θ j ((κ j k : ℕ)+1) + π + l * (2 * π))
  (hw : ∀ n ω i, (∀ x, w n ω i = .inl x → ∃ l : ℤ, w' n ω (σ n ω i) = .inl (sgn e * x + π * Complex.I + l * (hyperbolic α).p)) ∧
    ∀ a, w n ω i = .inr a → ∃ a', w' n ω (σ n ω i) = .inr a')
include hθ hw

/-- A root near its ideal position is mapped to a root near the new ideal position. -/
theorem flip_near {n : ℕ} {ω : Ω n} {i : Fin (m n ω)} {j : ι} {c δ : ℝ} {k : Fin (u' j)} {x : ℂ} (h1 : w n ω i = .inl x)
    (h2 : ∃ l : ℤ, ‖x - (c + (θ j ((κ j k : ℕ)+1) : ℂ) * Complex.I) - l * (hyperbolic β).p‖ ≤ δ) :
    ∃ y, w' n ω (σ n ω i) = .inl y ∧ y.re = sgn e * x.re ∧
      ∃ l : ℤ, ‖y - (((sgn e * c : ℝ) : ℂ) + (θ' j ((k:ℕ)+1) : ℂ) * Complex.I) - l * (hyperbolic α).p‖ ≤ δ := by
  obtain ⟨l, hl⟩ := h2
  obtain ⟨l₁, h3⟩ := (hw n ω i).1 x h1
  obtain ⟨l₂, h4⟩ := hθ j k
  refine ⟨_, h3, ?_, l₁ - l₂ + sgn e * l, ?_⟩
  · have h5 := period_re α
    simp [h5]
  · rw [← sgn_norm e] at hl
    refine le_of_eq_of_le (congrArg _ ?_) hl
    rw [h4]
    change _ = ((sgn e : ℤ) : ℂ) * (x - (c + (θ j ((κ j k : ℕ)+1) : ℂ) * Complex.I) - l * (((2 * π : ℝ) : ℂ) * Complex.I))
    change ((sgn e : ℤ) : ℂ) * x + π * Complex.I + l₁ * (((2 * π : ℝ) : ℂ) * Complex.I) - _ -
      _ * (((2 * π : ℝ) : ℂ) * Complex.I) = _
    push_cast
    ring

theorem flip_tight {n : ℕ} {ω : Ω n} {δ : ℝ} {t : Fin (S n ω).num} (h : (hyperbolic β).Tight θ (w n ω) (S n ω) δ t) :
    (hyperbolic α).Tight θ' (w' n ω) (flip (sgn e) κ (σ n ω) (S n ω)) δ t := fun k => by
  obtain ⟨x, h1, h2⟩ := h (κ _ k)
  obtain ⟨y, h3, -, h4⟩ := flip_near hθ hw h1 h2
  exact ⟨y, h3, h4⟩

include hθ in
/-- **Theorem A(ii) for the strings `flip`.** -/
theorem flip_cover {ρ : ι → ℝ → ℝ} (hρ : ∀ j x, ρ j (-x) = ρ j x) (hS : (hyperbolic β).StringsCover P e w u θ ρ S) :
    (hyperbolic α).StringsCover P e w' u' θ' ρ fun n ω => flip (sgn e) κ (σ n ω) (S n ω) := by
  classical
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun j hj g hg1 hg2 hg3 ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS.dev ε hε) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h1 => hω fun t => ⟨?_, fun k => ?_⟩
    · have h2 := (h1 t).1
      change (sgn e : ℝ) * (S n ω).cen t ∈ _
      rcases sgn_cases e with ⟨-, -, h3⟩ | ⟨-, h4, h3⟩
      · rw [h3]; exact mem_univ _
      · rw [h3] at h2 ⊢; rwa [h4, Int.cast_one, one_mul]
    · obtain ⟨x, h2, h3, h4⟩ := (h1 t).2 (κ _ k)
      obtain ⟨y, h5, h6, h7⟩ := flip_near hθ hw h2 h4
      exact ⟨y, h5, phys_sgn h6 h3, h7⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS.rest ε hε) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω ⊢
    refine hω.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _))
    refine le_trans ?_ (ncard_image_of_injective _ (σ n ω).injective).le
    refine ncard_le_ncard ?_ (toFinite _)
    rintro i ⟨h1, h2⟩
    refine ⟨(σ n ω).symm i, ⟨fun t k h3 => h1 t ((κ _).symm k) ?_, fun ⟨x, h3, h4, h5⟩ => h2 ?_⟩, (σ n ω).apply_symm_apply i⟩
    · change σ n ω ((S n ω).mem t (κ _ ((κ _).symm k))) = i
      rw [Equiv.apply_symm_apply, h3, Equiv.apply_symm_apply]
    · obtain ⟨l, h6⟩ := (hw n ω _).1 x h3
      rw [Equiv.apply_symm_apply] at h6
      refine ⟨_, h6, h4, phys_sgn (β := β) (x := -x) ?_ h5⟩
      have h7 := period_re α
      simp [h7]
  · have hj' : 1 ≤ u j := by
      have h := Fintype.card_congr (κ j)
      rw [Fintype.card_fin, Fintype.card_fin] at h
      exact h ▸ hj
    have h1 := hS.cen j hj' (fun x => g (sgn e * x)) (hg1.comp (by fun_prop)) (hg2.imp fun C h x => h _)
      (fun x => by rw [period_re, add_zero]) ε hε
    have h2 : ∫ x in (hyperbolic β).centres e, g (sgn e * x) * ρ j x = ∫ x in (hyperbolic α).centres e, g x * ρ j x := by
      rcases sgn_cases e with ⟨-, h4, h3⟩ | ⟨-, h4, h3⟩
      · rw [h3, h3, setIntegral_univ, setIntegral_univ, ← integral_neg_eq_self fun x => g x * ρ j x, h4]
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, hρ]
      · rw [h3, h3, h4]
        simp only [Int.cast_one, one_mul]
    simp only [h2] at h1
    exact h1

include hθ in
/-- **Theorem 6.1, first sentence, for the strings `flip`.** -/
theorem flip_strong {ρ : ι → ℝ → ℝ} (hρ : ∀ j x, ρ j (-x) = ρ j x) {A A' : ∀ n, Ω n → ι → Set ℝ} {h : ℕ → ℝ}
    (hA : ∀ n ω j, ∀ x ∈ A n ω j, (sgn e : ℝ) * x ∈ A' n ω j) (hS : StrongStrings (hyperbolic β) P e w u θ ρ A h S) :
    StrongStrings (hyperbolic α) P e w' u' θ' ρ A' h fun n ω => flip (sgn e) κ (σ n ω) (S n ω) := by
  refine ⟨flip_cover hθ hw hρ hS.cover, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.dev (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h1 => hω fun t => flip_tight hθ hw (h1 t)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.pos (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h1 => hω fun t => hA n ω _ _ (h1 t)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.sep (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h1 => hω fun t t' h2 h3 => h1 t t' h2 ?_
    have h4 := congrArg (fun x => (sgn e : ℝ) * x) h3
    change (sgn e : ℝ) * ((sgn e : ℝ) * (S n ω).cen t) = (sgn e : ℝ) * ((sgn e : ℝ) * (S n ω).cen t') at h4
    rwa [sgn_mul, sgn_mul] at h4
end Flip

/-- The exponent for the interval [a₁,a₂] from that for its image under x ↦ sx. -/
def flipC (e : Bdry) (c : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ) : ℝ := if e.r = 1 then c (-a₂) (-a₁) else c a₁ a₂

theorem flipC_pos (e : Bdry) {c : ℝ → ℝ → ℝ} (hc : ∀ a₁ a₂, 0 < c a₁ a₂) (a₁ a₂ : ℝ) : 0 < flipC e c a₁ a₂ := by
  unfold flipC; split <;> exact hc _ _

/-- The image of an interval under x ↦ sx. -/
theorem flip_Icc {α β : ℝ} {e : Bdry} {a₁ a₂ : ℝ} (h : Icc a₁ a₂ ⊆ (hyperbolic α).inner e) (c : ℝ → ℝ → ℝ) :
    ∃ b₁ b₂, Icc b₁ b₂ ⊆ (hyperbolic β).inner e ∧ flipC e c a₁ a₂ = c b₁ b₂ ∧
      ∀ x, (sgn e : ℝ) * x ∈ Icc a₁ a₂ ↔ x ∈ Icc b₁ b₂ := by
  have key : ∀ b₁ b₂, (∀ x, (sgn e : ℝ) * x ∈ Icc a₁ a₂ ↔ x ∈ Icc b₁ b₂) → Icc b₁ b₂ ⊆ (hyperbolic β).inner e :=
    fun b₁ b₂ h1 x hx => by
      have h2 := inner_sgn (β := β) (h ((h1 x).2 hx))
      rwa [sgn_mul] at h2
  rcases sgn_cases e with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · have h3 : ∀ x, (sgn e : ℝ) * x ∈ Icc a₁ a₂ ↔ x ∈ Icc (-a₂) (-a₁) := fun x => by
      rw [h2, Int.cast_neg, Int.cast_one, neg_one_mul, mem_Icc, mem_Icc]
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
    exact ⟨-a₂, -a₁, key _ _ h3, by unfold flipC; rw [ite_eq_left h1], h3⟩
  · have h3 : ∀ x, (sgn e : ℝ) * x ∈ Icc a₁ a₂ ↔ x ∈ Icc a₁ a₂ := fun x => by rw [h2, Int.cast_one, one_mul]
    exact ⟨a₁, a₂, key _ _ h3, by unfold flipC; rw [ite_eq_right (by rw [h1]; decide)], h3⟩

section Flip
variable {α β : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w w' : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ι : Type*} {u u' : ι → ℕ} {θ θ' : ι → ℕ → ℝ} {κ : ∀ j, Fin (u' j) ≃ Fin (u j)}
  {σ : ∀ n ω, Equiv.Perm (Fin (m n ω))} {S : ∀ n ω, Choice u (m n ω)}

section Bounds
variable (hθ : ∀ j (k : Fin (u' j)), ∃ l : ℤ, θ' j ((k:ℕ)+1) = sgn e * θ j ((κ j k : ℕ)+1) + π + l * (2 * π))
  (hw : ∀ n ω i, (∀ x, w n ω i = .inl x → ∃ l : ℤ, w' n ω (σ n ω i) = .inl (sgn e * x + π * Complex.I + l * (hyperbolic α).p)) ∧
    ∀ a, w n ω i = .inr a → ∃ a', w' n ω (σ n ω i) = .inr a')
include hθ hw

/-- **Theorem 6.2 for the strings `flip`.** -/
theorem flip_fixed {c : ι → ℝ → ℝ → ℝ} (hS : FixedWith (hyperbolic β) P e w u θ c S) :
    FixedWith (hyperbolic α) P e w' u' θ' (fun j => flipC e (c j)) fun n ω => flip (sgn e) κ (σ n ω) (S n ω) :=
  fun j hj a₁ a₂ ha => by
    have hj' : 1 ≤ u j := by
      have h := Fintype.card_congr (κ j)
      rw [Fintype.card_fin, Fintype.card_fin] at h
      exact h ▸ hj
    obtain ⟨b₁, b₂, h1, h2, h3⟩ := flip_Icc (β := β) ha (c j)
    simp only [h2]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS j hj' b₁ b₂ h1) (fun _ => zero_le) fun n =>
      measure_mono fun ω hω h4 => hω fun t h5 h6 => flip_tight hθ hw (h4 t h5 ((h3 _).1 h6))

/-- **Theorem 6.1, second sentence, for the strings `flip`.** -/
theorem flip_exp {c : ℝ → ℝ → ℝ} (hS : ExpWith (hyperbolic β) P e w u θ c S) :
    ExpWith (hyperbolic α) P e w' u' θ' (flipC e c) fun n ω => flip (sgn e) κ (σ n ω) (S n ω) := fun a₁ a₂ ha => by
  obtain ⟨b₁, b₂, h1, h2, h3⟩ := flip_Icc (β := β) ha c
  simp only [h2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS b₁ b₂ h1) (fun _ => zero_le) fun n =>
    measure_mono fun ω hω h4 => hω fun t h6 => flip_tight hθ hw (h4 t ((h3 _).1 h6))
end Bounds

/-- **Theorem 6.1, third sentence, for the positions x with sx ∈ A_n.** -/
theorem flip_density {A A' : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ} (hT : ∀ x, T (-x) = T x)
    (hA : ∀ n ω x, x ∈ A' n ω ↔ (sgn e : ℝ) * x ∈ A n ω) (hS : HasDensity (hyperbolic β) P e A T) :
    HasDensity (hyperbolic α) P e A' T := fun a₁ a₂ h1 ha ε hε => by
  rcases sgn_cases e with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
  · have hb : Icc (-a₂) (-a₁) ⊆ (hyperbolic β).inner e := fun x hx => by
      have h4 := inner_sgn (β := β) (ha (show -x ∈ Icc a₁ a₂ from ⟨by linarith [hx.2], by linarith [hx.1]⟩))
      rwa [h3, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg] at h4
    refine (hS (-a₂) (-a₁) (neg_le_neg h1) hb ε hε).congr fun n => ?_
    congr 1
    ext ω
    have h5 : A' n ω ∩ Icc a₁ a₂ = Neg.neg '' (A n ω ∩ Icc (-a₂) (-a₁)) := by
      ext x
      rw [mem_inter_iff, hA, h3, Int.cast_neg, Int.cast_one, neg_one_mul]
      constructor
      · rintro ⟨h6, h7⟩
        exact ⟨-x, ⟨h6, by linarith [h7.2], by linarith [h7.1]⟩, neg_neg x⟩
      · rintro ⟨y, ⟨h6, h7⟩, rfl⟩
        rw [neg_neg]
        exact ⟨h6, by linarith [h7.2], by linarith [h7.1]⟩
    have h6 : ∫ x in (-a₂)..(-a₁), T x = ∫ x in a₁..a₂, T x := by
      rw [← intervalIntegral.integral_comp_neg]
      simp only [hT]
    rw [mem_ofPred_eq, mem_ofPred_eq, h5, h6, ncard_image_of_injective _ neg_injective,
      finite_image_iff neg_injective.injOn]
  · have h4 : A' = A := by
      funext n ω
      ext x
      rw [hA, h3, Int.cast_one, one_mul]
    rw [h4]
    refine hS a₁ a₂ h1 (fun x hx => ?_) ε hε
    have h5 := inner_sgn (β := β) (ha hx)
    rwa [h3, Int.cast_one, one_mul] at h5

/-- The occupied positions of the strings `flip`. -/
theorem flip_occupied (j : ι) (n : ℕ) (ω : Ω n) (x : ℝ) :
    x ∈ occupiedBy (fun n ω => flip (u' := u') (sgn e) κ (σ n ω) (S n ω)) j n ω ↔ (sgn e : ℝ) * x ∈ occupiedBy S j n ω := by
  refine exists_congr fun t => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · change (sgn e : ℝ) * (S n ω).cen t = x at h
    rw [← h, sgn_mul]
  · change (sgn e : ℝ) * (S n ω).cen t = x
    rw [h, sgn_mul]
end Flip

/-! ### The roots and the positions -/

/-- The numbers of the paired roots: with the permutation σ, the root iπ - w̃_{σ(k)} is s·w̃_k + iπ modulo 2πi. -/
theorem exists_pairing {β J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}
    {B : JointBasis J h' (Main.turn neg (Real.cos (π * β))) e n}
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (h : Roots B r) (M : ℕ → ℕ) (i : Spins (n+2)) :
    ∃ σ : Equiv.Perm (Fin (e.r * B.minority i)), ∀ k,
      (∀ x, r i k = .inl x → ∃ l : ℤ, mirror (r i (σ k)) =
        .inl (sgn (e.conv J neg M) * x + π * Complex.I + l * (((2 * π : ℝ) : ℂ) * Complex.I))) ∧
      ∀ a, r i k = .inr a → ∃ a', mirror (r i (σ k)) = .inr a' := by
  obtain ⟨f, q, C, -, -, hC, h1⟩ := h i
  cases e with
  | twisted φ =>
    refine ⟨Equiv.refl _, fun k => ⟨fun x hx => ⟨0, ?_⟩, fun a ha => ⟨!a, ?_⟩⟩⟩
    · rw [Equiv.refl_apply, hx]
      change Sum.inl (π * Complex.I - x) = Sum.inl (((-1 : ℤ) : ℂ) * x + _ + _)
      congr 1
      push_cast; ring
    · rw [Equiv.refl_apply, ha]; rfl
  | fields hm hp =>
    have ev : ∀ x, Lim.Qplane (r i) (-x) = 1 * Lim.Qplane (r i) x := fun x => by
      have h2 := h1 x
      have h3 := h1 (-x)
      have h4 : (tq (n+2) (B.minority i) (π*β) f (((Boundary.fields hm hp).conv J neg fun _ => B.M i).at (n+2))).eval q (-x) =
          (tq (n+2) (B.minority i) (π*β) f (((Boundary.fields hm hp).conv J neg fun _ => B.M i).at (n+2))).eval q x := by
        change (Q.openEnds _ _ Complex.sinh Complex.cosh f _ _ _).eval q (-x) =
          (Q.openEnds _ _ Complex.sinh Complex.cosh f _ _ _).eval q x
        simp only [Q.Equation.eval, Q.openEnds, neg_div, Complex.sinh_neg, neg_sq]
      rw [h4, h2, ← Regime.Qplane_eq] at h3
      rw [one_mul]
      exact (mul_left_cancel₀ hC h3).symm
    obtain ⟨σ, hσ⟩ := exists_mirror one_ne_zero ev
    refine ⟨σ, fun k => ⟨fun x hx => ?_, fun a ha => ?_⟩⟩
    · have h2 := hσ k
      rw [hx] at h2
      rcases h3 : r i (σ k) with y | b
      · rw [h3] at h2
        have h4 := Prod.mk.inj (Sum.inl.inj h2)
        obtain ⟨l, hl⟩ := Regime.coe_eq h4.1
        refine ⟨l, ?_⟩
        change Sum.inl (π * Complex.I - y) = Sum.inl (((1 : ℤ) : ℂ) * x + _ + _)
        congr 1
        have h5 : y.re = -x.re := h4.2
        have h6 : y.im + l * (2 * π) = -x.im := hl
        refine Complex.ext ?_ ?_
        · simp [h5]
        · simp
          linarith
      · rw [h3] at h2; cases h2
    · have h2 := hσ k
      rw [ha] at h2
      rcases h3 : r i (σ k) with y | b
      · rw [h3] at h2; cases h2
      · exact ⟨!b, rfl⟩

section Positions
variable {R : Regime} {e : Bdry} {L : ℕ} {Q : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0)
include hC

/-- The sums (2.8) do not change if Q is multiplied by a constant. -/
theorem F_smul (i j : ℕ) (w : ℂ) : R.F e L (fun w => C * Q w) i j w = R.F e L Q i j w := by
  unfold Regime.F
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem posPlane_smul (β : ℝ) (m j : ℕ) : posPlane β e L (fun w => C * Q w) m j = posPlane β e L Q m j := by
  unfold posPlane rowPsi endPsi
  simp only [F_smul hC]
end Positions

/-- The positions at α in terms of the roots iπ - w of the transformed chain. -/
theorem posLarge_iff (α : ℝ) (e : Bdry) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (j : ℕ) (x : ℝ) :
    x ∈ posLarge α e L ((hyperbolic α).Q r) m j ↔
      (sgn e : ℝ) * x ∈ posPlane (1-α) e L ((hyperbolic (1-α)).Q fun k => mirror (r k)) m j := by
  obtain ⟨C, hC, h1⟩ := Q_mirror r
  have h2 : (fun w => (hyperbolic α).Q r (π * Complex.I - w)) = fun w => C * (hyperbolic (1-α)).Q (fun k => mirror (r k)) w := by
    funext w
    rw [← Regime.Qplane_eq, ← Regime.Qplane_eq]
    exact h1 w
  have h3 : (if e.r = 1 then -x else x) = (sgn e : ℝ) * x := by
    unfold sgn; split <;> simp
  unfold posLarge
  rw [mem_ofPred_eq, h2, posPlane_smul hC, h3]

#print axioms exists_pairing
#print axioms posLarge_iff
#print axioms flip_strong
#print axioms flip_fixed
#print axioms flip_exp
#print axioms flip_density
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
