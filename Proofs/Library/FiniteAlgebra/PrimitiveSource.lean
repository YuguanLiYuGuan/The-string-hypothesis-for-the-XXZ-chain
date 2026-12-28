import XXZ.PhaseThreePrimitiveRigidity

/-! Sufficiency of Step 20 (7) at infinitely many fixed spectral points.
The signs are read on the same subsequence for all columns. They need
not be supplied as extra labels. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison

variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

theorem source_core (m : I → Shape (2*n)) (O : I → J → Multiset ℂ)
    (B : I → J → ℂ[X]) (top : I → ℕ) (p : ℕ → Frame n)
    (total : ∀ a, mass (m a) = 2*n)
    (parity : ∀ a j, evenRow j = true → 2 ∣ H (m a) j)
    (card : ∀ a j, (O a j).card = m a j)
    (row : ∀ a j, 0 < m a j → Row (gridSize (m a) j) (evenRow j) (O a j) (B a j))
    (hconst : ∀ a j, 0 < m a j → (occ (O a j)).eval 0 = 1)
    (heven : ∀ a j, -1 ∈ O a j → evenRow j = true)
    (noMore : ∀ a (j : J), top a < j.val+1 → m a j = 0 ∧ H (m a) j = 0)
    (small : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (low : ∀ a (j : J), j.val+1 ≤ top a → ∃ S : Set ℂ, S.Infinite ∧ ∀ z ∈ S,
      Tendsto (fun i => ((p i).line a).q ^ (-(H (m a) j:ℤ)) *
        Fused.value ((p i).line a) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H (m a) j)*(B a j).eval z)))
    (high : ∀ a (j : J), top a < j.val+1 → ∃ S : Set ℂ, S.Infinite ∧
      ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖Fused.value ((p i).line a) (j.val+1) z‖ ≤ C)
    (hsuff : ∀ (φ : ℕ → ℕ) (r : I → J → ℂ) (b : I → ℂ), StrictMono φ →
      (∀ a j, evenRow j = true →
        Tendsto (fun i => endScaled (m a) j ((p (φ i)).line a)) atTop (𝓝 (r a j))) →
      (∀ a, Tendsto (fun i => globalValue ((p (φ i)).line a)) atTop (𝓝 (b a))) →
      (∀ a j, -1 ∈ O a j → (r a j)^2 = (B a j).eval (-1)/2) →
      ∀ a c, m a = m c → O a = O c → (∀ j, -1 ∈ O a j → r a j = r c j) →
        b a = b c → a = c) : Nonempty (Source n) := by
  have q (a : I) : Tendsto (fun i => ((p i).line a).q) atTop (𝓝 0) := by
    simpa only [Frame.q_eq] using small
  obtain ⟨φ,r,b,hφ,hr,hb,hb'⟩ := endpoint_selection m p
    (fun a j he => endScaled_bound (p := fun i => (p i).line a) (total a) he (parity a j he)
      (q a) (fun hh => (noMore a j hh).2) (low a j) (high a j))
  have hs : ∀ a j, -1 ∈ O a j → (r a j)^2 = (B a j).eval (-1)/2 := by
    intro a j hj
    have hl : j.val+1 ≤ top a := by
      by_contra! h
      have h0 := (card a j).trans (noMore a j h).1
      rw [Multiset.card_eq_zero.mp h0] at hj
      simp at hj
    obtain ⟨S,hS,hv⟩ := low a j hl
    have he := heven a j hj
    have he' : Even (j.val+1) := Nat.even_iff.mpr (of_decide_eq_true he)
    have hh := Fused.signed_sq (p := fun i => (p i).line a) (q a) he' (size_le (total a) j).2
      (parity a j he) hS hv
    exact tendsto_nhds_unique ((hr a j he).pow 2) (hh.comp hφ.tendsto_atTop)
  let labels : Labels n := ⟨m,total,parity,O,B,card,row,hconst,heven,r,hs,b,hb',
    hsuff φ r b hφ hr hb hs⟩
  choose D hd using fun j : J => Fused.interpolation n (j.val+1)
  refine ⟨⟨labels,p ∘ φ,small.comp hφ.tendsto_atTop,top,D,noMore,?_,?_,hr,hb⟩⟩
  · intro a j hl k
    obtain ⟨S,hS,ht⟩ := low a j hl
    exact ((hd j (fun i => (p i).line a) (q a)).1 _ _ _ (size_le (total a) j).2
      hS ht k).comp hφ.tendsto_atTop
  · intro a j hh k
    obtain ⟨S,hS,ht⟩ := high a j hh
    obtain ⟨C,hC⟩ := (hd j (fun i => (p i).line a) (q a)).2 _ hS ht k
    exact ⟨C,hφ.tendsto_atTop.eventually hC⟩

theorem primitive_source (m : I → Shape (2*n)) (O : I → J → Multiset ℂ)
    (B : I → J → ℂ[X]) (top : I → ℕ) (p : ℕ → Frame n)
    (total : ∀ a, mass (m a) = 2*n)
    (parity : ∀ a j, evenRow j = true → 2 ∣ H (m a) j)
    (card : ∀ a j, (O a j).card = m a j)
    (row : ∀ a j, 0 < m a j → Row (gridSize (m a) j) (evenRow j) (O a j) (B a j))
    (hconst : ∀ a j, 0 < m a j → (occ (O a j)).eval 0 = 1)
    (heven : ∀ a j, -1 ∈ O a j → evenRow j = true)
    (noMore : ∀ a (j : J), top a < j.val+1 → m a j = 0 ∧ H (m a) j = 0)
    (small : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (low : ∀ a (j : J), j.val+1 ≤ top a → ∃ S : Set ℂ, S.Infinite ∧ ∀ z ∈ S,
      Tendsto (fun i => ((p i).line a).q ^ (-(H (m a) j:ℤ)) *
        Fused.value ((p i).line a) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H (m a) j)*(B a j).eval z)))
    (high : ∀ a (j : J), top a < j.val+1 → ∃ S : Set ℂ, S.Infinite ∧
      ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖Fused.value ((p i).line a) (j.val+1) z‖ ≤ C)
    (sep : ∀ a b, a ≠ b → m a = m b → O a = O b → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ i in atTop, ε ≤ ‖globalValue ((p i).line a) - globalValue ((p i).line b)‖ ∨
        ∃ j, -1 ∈ O a j ∧ ε ≤ ‖endScaled (m a) j ((p i).line a) -
          endScaled (m b) j ((p i).line b)‖) : Nonempty (Source n) := by
  exact source_core m O B top p total parity card row hconst heven noMore small low high
    (fun _ _ _ hφ hr hb _ => endpoint_separate hφ heven hr hb sep)

theorem primitive_source_of_rigidity (m : I → Shape (2*n)) (O : I → J → Multiset ℂ)
    (B : I → J → ℂ[X]) (top : I → ℕ) (p : ℕ → Frame n)
    (total : ∀ a, mass (m a) = 2*n)
    (parity : ∀ a j, evenRow j = true → 2 ∣ H (m a) j)
    (card : ∀ a j, (O a j).card = m a j)
    (row : ∀ a j, 0 < m a j → Row (gridSize (m a) j) (evenRow j) (O a j) (B a j))
    (hconst : ∀ a j, 0 < m a j → (occ (O a j)).eval 0 = 1)
    (heven : ∀ a j, -1 ∈ O a j → evenRow j = true)
    (noMore : ∀ a (j : J), top a < j.val+1 → m a j = 0 ∧ H (m a) j = 0)
    (small : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (low : ∀ a (j : J), j.val+1 ≤ top a → ∃ S : Set ℂ, S.Infinite ∧ ∀ z ∈ S,
      Tendsto (fun i => ((p i).line a).q ^ (-(H (m a) j:ℤ)) *
        Fused.value ((p i).line a) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H (m a) j)*(B a j).eval z)))
    (high : ∀ a (j : J), top a < j.val+1 → ∃ S : Set ℂ, S.Infinite ∧
      ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖Fused.value ((p i).line a) (j.val+1) z‖ ≤ C)
    (rigid : Rigid m O p) : Nonempty (Source n) := by
  exact source_core m O B top p total parity card row hconst heven noMore small low high
    (fun _ _ _ hφ hr hb hs => rigid.separate hφ card row heven hr hb hs)

end XXZ.Step61.Fixed.Anchor
