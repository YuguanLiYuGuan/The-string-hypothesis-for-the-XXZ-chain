import StringsIX.OpSegBranch

/-! Counting exceptional segments in a fixed finite subdivision.
Only a comparison with the largest interior edge is used. Even if
several edges attain that maximum, no strict proper subsegment
can have the chosen maximum in its interior. -/
noncomputable section
namespace XXZ.StringsIX.Segment
set_option maxHeartbeats 1000000
variable {q h : ℕ → ℂ} {i k j : ℕ} {δ : ℝ} {H : ℕ → ℝ}

def Strict (H : ℕ → ℝ) (i j : ℕ) : Prop :=
  i < j ∧ ∀ k, i < k → k < j → H k < H i ∧ H k < H j

inductive Subdivision (q h : ℕ → ℂ) (δ : ℝ) (H : ℕ → ℝ) : ℕ → ℕ → Prop where
  | single (i : ℕ) : Subdivision q h δ H i (i+1)
  | split {i k j : ℕ} (s : Split q h δ i k j)
      (hm : ∀ n, i < n → n < j → H n ≤ H k)
      (left : Subdivision q h δ H i k) (right : Subdivision q h δ H k j) :
      Subdivision q h δ H i j

theorem Strict.location {a b : ℕ} (hs : Strict H a b) (hl : i ≤ a) (hr : b ≤ j)
    (hm : ∀ n, i < n → n < j → H n ≤ H k) :
    a = i ∧ b = j ∨ b ≤ k ∨ k ≤ a := by
  by_cases h1 : b ≤ k
  · exact Or.inr (Or.inl h1)
  by_cases h2 : k ≤ a
  · exact Or.inr (Or.inr h2)
  obtain ⟨ha,hb⟩ := hs.2 k (lt_of_not_ge h2) (lt_of_not_ge h1)
  left
  constructor
  · by_contra hne
    exact ha.not_ge (hm a (by omega) (by omega))
  · by_contra hne
    exact hb.not_ge (hm b (by omega) (by omega))

/-- If each nontrivial strict subsegment has a unique largest
interior edge and the estimates hold there, this supplies the
whole subdivision. -/
theorem Subdivision.of_strict (hs : Strict H i j)
    (he : ∀ a b, i ≤ a → b ≤ j → Strict H a b → a+1 < b →
      ∃ k, Split q h δ a k b ∧ ∀ n, a < n → n < b → n ≠ k → H n < H k) :
    Subdivision q h δ H i j := by
  have aux (d : ℕ) : ∀ a b, b-a ≤ d → i ≤ a → b ≤ j → Strict H a b →
      Subdivision q h δ H a b := by
    induction d with
    | zero =>
      intro a b hd _ _ h
      have hab := h.1
      omega
    | succ d ih =>
      intro a b hd ha hb ht
      have hab := ht.1
      by_cases h1 : b = a+1
      · rw [h1]
        exact .single _
      obtain ⟨k,s,hmax⟩ := he a b ha hb ht (by omega)
      have hak := s.ik
      have hkb := s.kj
      refine .split s ?_ (ih a k (by omega) ha (by omega) ⟨hak,?_⟩)
        (ih k b (by omega) (by omega) hb ⟨hkb,?_⟩)
      · intro n hn hn'
        by_cases hnk : n = k
        · exact hnk ▸ le_rfl
        exact (hmax n hn hn' hnk).le
      · intro n hn hn'
        exact ⟨(ht.2 n hn (by omega)).1,hmax n hn (by omega) hn'.ne⟩
      · intro n hn hn'
        exact ⟨hmax n (by omega) hn' hn.ne',(ht.2 n (by omega) hn').2⟩
  exact aux (j-i) i j le_rfl le_rfl le_rfl hs

theorem Subdivision.near_all (t : Subdivision q h δ H i j) (hd : δ ≤ 1/64)
    (hn : Near q h δ i j) :
    ∀ a b, i ≤ a → b ≤ j → Strict H a b → Near q h δ a b := by
  induction t with
  | single i =>
    intro a b hl hr hs
    have hab := hs.1
    rwa [show a=i by omega,show b=i+1 by omega]
  | @split i k j s hm _ _ ihl ihr =>
    intro a b hl hr hs
    obtain ⟨hz,hw⟩ := near_both hd hn
    obtain ⟨_,hL,hR⟩ := s.propagate hd
    rcases hs.location hl hr hm with ⟨rfl,rfl⟩ | h | h
    · exact hn
    · exact ihl (hL hz) a b hl h hs
    · exact ihr (hR hw) a b h hr hs

theorem Subdivision.nested (t : Subdivision q h δ H i j) (hd : δ ≤ 1/64) :
    ∀ a b c d, i ≤ a → b ≤ j → i ≤ c → d ≤ j → Strict H a b → Strict H c d →
      ¬Near q h δ a b → ¬Near q h δ c d → (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  induction t with
  | single i =>
    intro a b c d ha hb hc hd hs ht _ _
    have hab := hs.1
    have hcd := ht.1
    omega
  | @split i k j s hm l r ihl ihr =>
    intro a b c d ha hb hc hj hs ht hn hn'
    have h1 := hs.location ha hb hm
    have h2 := ht.location hc hj hm
    obtain ⟨hp,hL,hR⟩ := s.propagate hd
    rcases hp with hz | hw
    · have near := l.near_all hd (hL hz)
      rcases h1 with ⟨rfl,rfl⟩ | hl | hr
      · exact Or.inl ⟨hc,hj⟩
      · exact (hn (near a b ha hl hs)).elim
      rcases h2 with ⟨rfl,rfl⟩ | hl' | hr'
      · exact Or.inr ⟨ha,hb⟩
      · exact (hn' (near c d hc hl' ht)).elim
      exact ihr a b c d hr hb hr' hj hs ht hn hn'
    · have near := r.near_all hd (hR hw)
      rcases h1 with ⟨rfl,rfl⟩ | hl | hr
      · exact Or.inl ⟨hc,hj⟩
      · rcases h2 with ⟨rfl,rfl⟩ | hl' | hr'
        · exact Or.inr ⟨ha,hb⟩
        · exact ihl a b c d ha hl hc hl' hs ht hn hn'
        · exact (hn' (near c d hr' hj ht)).elim
      · exact (hn (near a b hr hb hs)).elim

open Classical in
theorem Subdivision.count (t : Subdivision q h δ H i j) (hd : δ ≤ 1/64)
    {ε : ℝ} (hε : 28*δ ≤ ε) (D : ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, i ≤ a ∧ a+D ≤ j) :
    (S.filter fun a => Strict H a (a+D) ∧
      ε < ‖Z q h a (a+D)-1‖ + ‖W q h a (a+D)-1‖).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha',h1,ha''⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',h2,hb''⟩ := Finset.mem_filter.mp hb
  obtain ⟨hai,haj⟩ := hS a ha'
  obtain ⟨hbi,hbj⟩ := hS b hb'
  have hh := t.nested hd a (a+D) b (b+D) hai haj hbi hbj h1 h2
    (fun he => ha''.not_ge (le_trans he hε)) (fun he => hb''.not_ge (le_trans he hε))
  omega

#print axioms XXZ.StringsIX.Segment.Strict.location
#print axioms XXZ.StringsIX.Segment.Subdivision.of_strict
#print axioms XXZ.StringsIX.Segment.Subdivision.near_all
#print axioms XXZ.StringsIX.Segment.Subdivision.nested
#print axioms XXZ.StringsIX.Segment.Subdivision.count
end XXZ.StringsIX.Segment
end
