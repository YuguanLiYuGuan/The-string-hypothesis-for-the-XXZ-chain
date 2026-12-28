import XXZ.PhaseThreeLinkRank
import XXZ.PhaseThreeLinkOrder

/-! Step 61 fixed, §§3–5. Apply the integer selection once per b to the
columns of (2), then apply the same operators as before selection. The
original rank statement is used only on the uncombined words. -/

noncomputable section
open Matrix Finset Filter
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

variable {n : ℕ}

/-- The tail estimate remaining from the decomposition into middle blocks
in §3. The levels of the compression are measured in units of 0.498 n. -/
def CompressedTail (n : ℕ) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (q : τ → ℕ),
    (Fintype.card τ : ℝ) ≤ outside n ^ 2 ∧
    (∀ j, (q j : ℝ) ≤ B n + η * n) ∧
    (Fintype.card {j // 1 < |levels n (scale n) (1 / 2) j|} : ℝ)
      ≤ ∑ j, blockBound n (q j)

/-- The exact qualitative rank statement required from step61_rank.md
for the window of step61_fixed.md. No integer combinations occur here. -/
def RankAtOne (n : ℕ) : Prop :=
  ∃ (w : WindowWords n) (T : WindowGroup n → Mat n),
    (∀ b i, initial (w b i)) ∧ (∀ j, T j ∈ directAtOne n) ∧ OriginalRank w T

theorem eventually_select_words :
    ∀ᶠ n : ℕ in atTop, CompressedTail n →
      ∀ w : WindowWords n, (∀ b i, initial (w b i)) →
      ∃ (k : ℕ → ℕ) (e : ∀ b : ↥(centralWindow n),
          Fin (k b.val) → Fin b.val.centralBinom → ℤ),
        (∀ b ∈ centralWindow n, (1 - relativeLoss n) * b.centralBinom ≤ (k b : ℝ)) ∧
        (∀ b, LinearIndependent ℝ (fun i => realVector (e b i))) ∧
        (∀ b i, GoodInput (combination (w b) (e b i))) := by
  classical
  filter_upwards [eventually_chain_overlap] with n ht
  rintro ⟨τ, inst, q, hτ, hq, hr⟩ w hw
  have hs (b : ↥(centralWindow n)) :
      ∃ k : ℕ, (1 - relativeLoss n) * b.val.centralBinom ≤ (k : ℝ) ∧
        ∃ e : Fin k → Fin b.val.centralBinom → ℤ,
          LinearIndependent ℝ (fun i => realVector (e i)) ∧
          (∀ i, GoodInput (combination (w b) (e i))) := by
    have hb := (mem_filter.mp b.property).2.2
    obtain ⟨k, e, hk, he, _, ho⟩ :=
      ht (w b) (hw b) (fun j => blockBound n (q j)) q hb (Fintype.card_fin _)
        hτ hq (fun _ => le_rfl) hr
    exact ⟨k, hk, e, he.independent, fun i => combination_good (w b) he i (ho i)⟩
  choose l hl he using hs
  let k (b : ℕ) := if hb : b ∈ centralWindow n then l ⟨b, hb⟩ else 0
  have hk (b : ↥(centralWindow n)) : k b.val = l b := by simp [k, b.property]
  have hu (b : ↥(centralWindow n)) :
      ∃ e : Fin (k b.val) → Fin b.val.centralBinom → ℤ,
        LinearIndependent ℝ (fun i => realVector (e i)) ∧
        (∀ i, GoodInput (combination (w b) (e i))) := by
    rw [hk b]
    exact he b
  choose e hli hgood using hu
  refine ⟨k, e, ?_, hli, hgood⟩
  intro b hb
  simpa only [k, dite_eq_left hb] using hl ⟨b, hb⟩

/-- A family of specialized members of the saturated order representing
the integral exterior product at X = 1. -/
def IntegralAtOne (n : ℕ) (P c : ℝ) : Prop :=
  0 < c ∧ ∃ a : Word n → order n,
    IntegralMinors (fun j => orderAtOne (a j)) ∧
      traceGram (fun j => orderAtOne (a j)) = c * P

/-- Construct all finite determinant data. In particular the orthogonal
frame, the eigenvalues and the independent images of the selected integer
vectors need no separate hypotheses. -/
theorem eventually_wedge_of_original :
    ∀ᶠ n : ℕ in atTop, ∀ {P c : ℝ}, 0 < P → IntegralAtOne n P c →
      RankAtOne n → CompressedTail n →
      ∃ (k : ℕ → ℕ) (a : WedgeData n (windowSize n k) P),
        (∀ b ∈ centralWindow n, (1 - relativeLoss n) * b.centralBinom ≤ (k b : ℝ)) ∧
        a.c = c := by
  classical
  filter_upwards [eventually_select_words, eventually_ge_atTop 1] with n hs hn
  rintro P c hp ⟨hc, a, hi, hg⟩ ⟨w, T, hw, hT, ht⟩ hr
  obtain ⟨k, e, hk, he, ho⟩ := hs hr w hw
  obtain ⟨U, β, E, hU, hb, hE, hd⟩ :=
    orderAtOne_frame hn a (hg.symm ▸ (mul_pos hc hp).ne')
  choose d hd' using fun j => hd (T j) (hT j)
  let r : Fin (windowSize n k) ≃ WindowColumn n k :=
    (Fintype.equivFinOfCardEq (card_windowColumn n k)).symm
  refine ⟨k, {
    A := fun j => orderAtOne (a j)
    U := U
    β := β
    E := E
    c := c
    y := fun i => combination (w (r i).1.1) (e (r i).1.1 (r i).2)
    d := fun i => d (r i).1
    pos := hp
    cpos := hc
    gram := hg
    integral := hi
    orthogonal := hU
    diagonal := hb
    eigen := hE
    good := fun i => ho _ _
    independent := ?_
  }, hk, rfl⟩
  have h := (ht.combinations e he).comp r r.injective
  simpa only [Function.comp_def, hd'] using h

end XXZ.Step61.Fixed
