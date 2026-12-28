import XXZ.PhaseThreePrimitiveSignals
import XXZ.PhaseThreePrimitiveSimple

/-! Translation of the limiting signs in anchor_signs. Equal global
limits give eventual exact equality. On each occupied, even row the
common limit of the scaled readings is nonzero, and their unscaled
Baxter values therefore have quotient tending to one. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n
local notation "J" => Fin (2*n)

theorem global_equal {x y : ℕ → Line n} {c : ℂ}
    (hx : Tendsto (fun i => globalValue (x i)) atTop (𝓝 c))
    (hy : Tendsto (fun i => globalValue (y i)) atTop (𝓝 c)) :
    ∀ᶠ i in atTop, globalValue (x i) = globalValue (y i) := by
  have hc : c^2 = ((4:ℂ)^n)^2 := by
    have h := hx.pow 2
    simp only [global_sq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hn : c ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ (0:ℕ))] at hc
    exact pow_ne_zero 2 (pow_ne_zero n (by norm_num : (4:ℂ) ≠ 0)) hc.symm
  have ht : c+c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hn
  filter_upwards [(hx.add hy).eventually_ne ht] with i hi
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (globalValue (x i) - globalValue (y i)) *
      (globalValue (x i) + globalValue (y i)) = 0 by
        rw [mul_comm,← sq_sub_sq,global_sq,global_sq,sub_self])).resolve_right
  exact hi

theorem end_ratio {x y : ℕ → Frame n} {a b : I} {m : Shape (2*n)} {j : J} {c : ℂ}
    (he : ∀ i, (x i).q = (y i).q)
    (hx : Tendsto (fun i => endScaled m j ((x i).line a)) atTop (𝓝 c))
    (hy : Tendsto (fun i => endScaled m j ((y i).line b)) atTop (𝓝 c))
    (hc : c ≠ 0) :
    Tendsto (fun i => endValue j ((x i).line a) / endValue j ((y i).line b)) atTop (𝓝 1) := by
  have hv := hx.div hy hc
  rw [div_self hc] at hv
  apply hv.congr'
  filter_upwards with i
  simp only [Pi.div_apply,endScaled,Frame.q_eq,he,mul_div_mul_left _ _ (zpow_ne_zero _ (y i).q_ne)]

/-- The remaining comparison in the real fibres. It concerns only
columns with identical occupation multisets and identical shape. -/
def Rigid (m : I → Shape (2*n)) (O : I → J → Multiset ℂ) (p : ℕ → Frame n) : Prop :=
  ∀ a b, m a = m b → O a = O b → ∀ φ : ℕ → ℕ, StrictMono φ →
    (∀ᶠ i in atTop, globalValue ((p (φ i)).line a) = globalValue ((p (φ i)).line b)) →
    (∀ j, -1 ∈ O a j → Tendsto (fun i => endValue j ((p (φ i)).line a) /
      endValue j ((p (φ i)).line b)) atTop (𝓝 1)) →
    ∃ᶠ i in atTop, FcWronskian.A n ((p (φ i)).line a).w = FcWronskian.A n ((p (φ i)).line b).w

theorem Rigid.separate {m : I → Shape (2*n)} {O : I → J → Multiset ℂ} {p : ℕ → Frame n}
    {φ : ℕ → ℕ} {root : I → J → ℂ} {bit : I → ℂ} {B : I → J → ℂ[X]} (h : Rigid m O p)
    (hφ : StrictMono φ)
    (card : ∀ a j, (O a j).card = m a j)
    (row : ∀ a j, 0 < m a j → Row (gridSize (m a) j) (evenRow j) (O a j) (B a j))
    (heven : ∀ a j, -1 ∈ O a j → evenRow j = true)
    (hr : ∀ a j, evenRow j = true →
      Tendsto (fun i => endScaled (m a) j ((p (φ i)).line a)) atTop (𝓝 (root a j)))
    (hg : ∀ a, Tendsto (fun i => globalValue ((p (φ i)).line a)) atTop (𝓝 (bit a)))
    (hs : ∀ a j, -1 ∈ O a j → (root a j)^2 = (B a j).eval (-1)/2) :
    ∀ a b, m a = m b → O a = O b → (∀ j, -1 ∈ O a j → root a j = root b j) →
      bit a = bit b → a = b := by
  intro a b hm ho hr' hg'
  suffices ∃ᶠ i in atTop, FcWronskian.A n ((p (φ i)).line a).w =
      FcWronskian.A n ((p (φ i)).line b).w by
    obtain ⟨i,hi⟩ := this.exists
    exact (p (φ i)).baxter_injective hi
  apply h a b hm ho φ hφ
  · exact global_equal (x := fun i => (p (φ i)).line a) (y := fun i => (p (φ i)).line b)
      (hg a) (by rw [hg']; exact hg b)
  intro j hj
  have hp : 0 < m a j := by
    rw [← card]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨_,hj⟩
  have hv := hr b j (heven a j hj)
  rw [← hm,← hr' j hj] at hv
  exact end_ratio (x := p ∘ φ) (y := p ∘ φ) (a := a) (b := b) (fun _ => rfl)
    (hr a j (heven a j hj)) hv ((row a j hp).endpoint hj (hs a j hj)).1

end XXZ.Step61.Fixed.Anchor
