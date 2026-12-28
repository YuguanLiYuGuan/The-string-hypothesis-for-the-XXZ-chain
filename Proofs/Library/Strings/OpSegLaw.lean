import StringsIX.OpSegComparisons
import StringsIX.XiInduction

/-! Apply the path argument simultaneously to the finitely many
comparisons inside one strict outer segment. The sampling law is
allowed to vary with the path parameter. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Data
open Filter Finset
open scoped Topology
set_option maxHeartbeats 1100000

variable {T α : Type} [TopologicalSpace T]
  {d : Data T α} {i j : ℕ}

structure Comparisons (d : Data T α) (i j : ℕ) : Prop where
  strict : Strict d.H i j
  distinct : Set.InjOn d.H (Set.Ioo i j)
  pairs : ∀ a b, i ≤ a → b ≤ j → Strict d.H a b → Nonempty (d.Pair a b)

namespace Comparisons
variable (c : Comparisons d i j)
include c

theorem children_strict {a b k : ℕ} (ha : i ≤ a) (hb : b ≤ j)
    (hs : Strict d.H a b) (hl : a < k) (hr : k < b)
    (hm : ∀ r, a < r → r < b → d.H r ≤ d.H k) :
    Strict d.H a k ∧ Strict d.H k b := by
  have hlt (r : ℕ) (h1 : a < r) (h2 : r < b) (hne : r ≠ k) : d.H r < d.H k :=
    (hm r h1 h2).lt_of_ne fun h =>
      hne (c.distinct ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ h)
  refine ⟨⟨hl,?_⟩,⟨hr,?_⟩⟩
  · intro r h1 h2
    exact ⟨(hs.2 r h1 (by omega)).1,hlt r h1 (by omega) h2.ne⟩
  · intro r h1 h2
    exact ⟨hlt r (by omega) h2 h1.ne',(hs.2 r (by omega) h2).2⟩

theorem trees {a b : ℕ} (ha : i ≤ a) (hb : b ≤ j)
    (hs : Strict d.H a b) (e : d.Pair a b) : Tree d e := by
  have aux (n : ℕ) : ∀ a b, b-a ≤ n → i ≤ a → b ≤ j → Strict d.H a b →
      ∀ e : d.Pair a b, Tree d e := by
    induction n with
    | zero =>
      intro a b hn _ _ ht e
      have hab := ht.1
      omega
    | succ n ih =>
      intro a b hn hi hj ht e
      by_cases hb' : b = a+1
      · exact .leaf hb'
      have hab := ht.1
      have hne : (Ioo a b).Nonempty :=
        ⟨a+1,mem_Ioo.mpr ⟨Nat.lt_succ_self a,by omega⟩⟩
      obtain ⟨k,hk,hm⟩ := exists_max_image (Ioo a b) d.H hne
      obtain ⟨hl,hr⟩ := mem_Ioo.mp hk
      obtain ⟨hL,hR⟩ := c.children_strict hi hj ht hl hr
        (fun r h1 h2 => hm r (mem_Ioo.mpr ⟨h1,h2⟩))
      obtain ⟨l⟩ := c.pairs a k hi (by omega) hL
      obtain ⟨r⟩ := c.pairs k b (by omega) hj hR
      obtain ⟨h1,h2⟩ := ht.2 k hl hr
      exact .join l r e h1 h2 (ih a k (by omega) hi (by omega) hL l)
        (ih k b (by omega) (by omega) hj hR r)
  exact aux (b-a) a b le_rfl ha hb hs e

variable [PreconnectedSpace T]

theorem subdivision (t : T) :
    ∀ᶠ x in d.law t, Subdivision (d.q t x) (d.h t x) (Real.exp (-d.γ*d.s t x)) d.H i j := by
  let peak (a b k : ℕ) := i ≤ a ∧ b ≤ j ∧ Strict d.H a b ∧ a < k ∧ k < b ∧
    ∀ r, a < r → r < b → d.H r ≤ d.H k
  have he (a b k : Fin (j+1)) : ∀ᶠ x in d.law t, peak a b k →
      ‖p (d.q t x) (d.h t x) a k - 1‖ ≤ Real.exp (-d.γ*d.s t x) ∧
      ‖p (d.q t x) (d.h t x) k b - 1‖ ≤ Real.exp (-d.γ*d.s t x) ∧
      ‖p (d.q t x) (d.h t x) a b - 1‖ ≤ Real.exp (-d.γ*d.s t x) ∧
      ‖xi (d.q t x) (d.h t x) a k b‖ ≤ 42*Real.exp (-d.γ*d.s t x) := by
    by_cases h : peak a b k
    · obtain ⟨ha,hb,hs,hl,hr,hm⟩ := h
      obtain ⟨hL,hR⟩ := c.children_strict ha hb hs hl hr hm
      obtain ⟨l⟩ := c.pairs a k ha (by omega) hL
      obtain ⟨r⟩ := c.pairs k b (by omega) hb hR
      obtain ⟨e⟩ := c.pairs a b ha hb hs
      have hx := decay l r e (c.trees ha (by omega) hL l) (c.trees (by omega) hb hR r) t
      filter_upwards [l.inversion t,r.inversion t,e.inversion t,hx] with x h1 h2 h3 h4
      refine fun _ => ⟨h1,h2,h3,?_⟩
      exact le_trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_add_of_nonneg_right (norm_nonneg _))) h4
    exact Eventually.of_forall fun _ h' => (h h').elim
  have H := eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr (he a b)
  filter_upwards [H,(d.tolerance t).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with x hx hδ
  refine .of_comparisons c.strict hδ.le c.distinct ?_
  intro a b k ha hb hs hl hr hm
  exact hx ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ⟨ha,hb,hs,hl,hr,hm⟩

theorem rational_near (t : T)
    (hn : ∀ᶠ x in d.law t, Near (d.q t x) (d.h t x) (Real.exp (-d.γ*d.s t x)) i j) :
    ∀ᶠ x in d.law t, ∀ a b, i ≤ a → b ≤ j → Strict d.H a b →
      Near (d.q t x) (d.h t x) (Real.exp (-d.γ*d.s t x)) a b := by
  filter_upwards [c.subdivision t,hn,(d.tolerance t).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with x hx h he
  exact hx.near_all he.le h

open Classical in
theorem count (t : T) {ε : α → ℝ}
    (he : ∀ᶠ x in d.law t, 28*Real.exp (-d.γ*d.s t x) ≤ ε x)
    (D : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, i ≤ a ∧ a+D ≤ j) :
    ∀ᶠ x in d.law t, (S.filter fun a => Strict d.H a (a+D) ∧
      ε x < ‖Z (d.q t x) (d.h t x) a (a+D)-1‖ +
        ‖W (d.q t x) (d.h t x) a (a+D)-1‖).card ≤ 1 := by
  filter_upwards [c.subdivision t,he,(d.tolerance t).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with x hx h hδ
  exact hx.count hδ.le h D S hS

#print axioms XXZ.StringsIX.Segment.Data.Comparisons.trees
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.subdivision
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.rational_near
#print axioms XXZ.StringsIX.Segment.Data.Comparisons.count
end Comparisons
end XXZ.StringsIX.Segment.Data
end
