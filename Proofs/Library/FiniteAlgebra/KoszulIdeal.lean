import XXZ.PhaseThreeKoszul
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-! Exactness in positive degree. Induct by reducing modulo one
non-zero-divisor in the ideal of the generators, then lifting boundaries. -/
noncomputable section
open Finset
namespace XXZ.Step37.WeightedMap.Koszul

variable {σ R : Type*} [LinearOrder σ] [Fintype σ] [CommRing R]
variable (q : σ → R) (I : Ideal R)

theorem d_sub (c b : Chains σ R) (s : Finset σ) :
    d q (c-b) s = d q c s - d q b s := by
  unfold d
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [face,hi,mul_sub]

theorem d_smul (u : R) (c : Chains σ R) (s : Finset σ) :
    d q (u • c) s = u * d q c s := by
  unfold d
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [face,hi]
  ring

theorem d_sum (c : σ → Chains σ R) (s : Finset σ) :
    d q (∑ i, c i) s = ∑ i, d q (c i) s := by
  unfold d
  rw [sum_comm (f := fun i j => face q j (c i) s)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [face,hi,mul_sum]

theorem d_mem {c : Chains σ R} {k : ℕ} (h : ∀ s : Finset σ, s.card = k+1 → c s ∈ I)
    (s : Finset σ) (hs : s.card = k) : d q c s ∈ I := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [face,hi]
  rw [face,if_neg hi]
  exact I.mul_mem_left _ (h _ (by rw [card_insert_of_notMem hi,hs]))

def Cycle (c : Chains σ R) (k : ℕ) : Prop :=
  ∀ s : Finset σ, s.card+1 = k → d q c s ∈ I

def Exact (k : ℕ) : Prop := ∀ c, Cycle q I c k →
  ∃ b, ∀ s : Finset σ, s.card = k → c s - d q b s ∈ I

variable {q I}

theorem Cycle.kill {c : Chains σ R} {k : ℕ} (h : Cycle q I c k)
    (x : R) (hx : x ∈ Ideal.span (Set.range q)) :
    ∃ b, ∀ s : Finset σ, s.card = k → x * c s - d q b s ∈ I := by
  obtain ⟨w,hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  refine ⟨∑ i, w i • raise i c,fun s hs => ?_⟩
  rw [← hw,d_sum,sum_mul,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [d_smul q, mul_assoc, ← mul_sub, ← d_raise, add_sub_cancel_left]
  apply I.mul_mem_left
  by_cases hi : i ∈ s
  · rw [raise,if_pos hi]
    exact I.mul_mem_left _ (h _ (by rw [card_erase_add_one hi,hs]))
  simp [raise,hi]

theorem lift_mem (I : Ideal R) (x : R) {z : R}
    (hz : z ∈ I ⊔ Ideal.span {x}) : ∃ v, z - x*v ∈ I := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hz
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨v,by rw [← e,← hv,add_sub_cancel_right];exact ha⟩

theorem exact_of_next {x : R} (hx : x ∈ Ideal.span (Set.range q))
    (reg : ∀ z, x*z ∈ I → z ∈ I) (k : ℕ)
    (H : Exact q (I ⊔ Ideal.span {x}) (k+1)) : Exact q I k := by
  classical
  intro c hc
  obtain ⟨b,hb⟩ := hc.kill x hx
  have hd : Cycle q (I ⊔ Ideal.span {x}) b (k+1) := by
    intro s hs
    have hm := (show I ≤ I ⊔ Ideal.span {x} from le_sup_left) (hb s (Nat.succ.inj hs))
    have ht : x * c s ∈ I ⊔ Ideal.span {x} :=
      (show Ideal.span {x} ≤ I ⊔ Ideal.span {x} from le_sup_right)
        (Ideal.mem_span_singleton.mpr ⟨_,rfl⟩)
    simpa using (I ⊔ Ideal.span {x}).sub_mem ht hm
  obtain ⟨a,ha⟩ := H b hd
  have hex (s : Finset σ) : ∃ v, s.card = k+1 → b s - d q a s - x*v ∈ I := by
    by_cases h : s.card = k+1
    · obtain ⟨v,hv⟩ := lift_mem I x (ha s h)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using hex
  refine ⟨v,fun s hs => reg _ ?_⟩
  have hmem := d_mem q I (c := b - d q a - x • v) hv s hs
  rw [d_sub,d_sub,dd,sub_zero,d_smul] at hmem
  rw [mul_sub,← sub_add_sub_cancel _ (d q b s)]
  exact I.add_mem (hb s hs) hmem

theorem exact_top {k : ℕ} (h : Fintype.card σ < k) : Exact q I k := by
  exact fun _ _ => ⟨0,fun s hs => (h.not_ge (hs ▸ card_le_univ s)).elim⟩

def alt (b : Chains σ R) (i j : σ) : R :=
  if j = i then 0 else sign {i} j * b {j,i}

omit [Fintype σ] in
theorem alt_skew (b : Chains σ R) (i j : σ) :
    alt b i j = -alt b j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [alt,h,h.ne,h.ne',sign,h.not_gt,pair_comm i j]
  · subst j; simp [alt]
  · simp [alt,h,h.ne,h.ne',sign,h.not_gt,pair_comm i j]

theorem first_syzygy (h : Exact q ⊥ 1) (c : σ → R) (hc : ∑ i, q i * c i = 0) :
    ∃ a : σ → σ → R, (∀ i j, a i j = -a j i) ∧ ∀ i, (∑ j, q j * a i j) = c i := by
  classical
  let b : Chains σ R := fun s => ∑ i ∈ s, c i
  have hb : Cycle q ⊥ b 1 := by
    intro s hs
    obtain rfl := card_eq_zero.mp (Nat.succ.inj hs)
    simpa [d,b,face,sign] using hc
  obtain ⟨v,hv⟩ := h b hb
  refine ⟨alt v,alt_skew v,fun i => ?_⟩
  have he := (sub_eq_zero.mp (Ideal.mem_bot.mp (hv {i} (card_singleton i)))).symm
  simpa [d,b,alt,face,mul_ite,mul_assoc] using he

end XXZ.Step37.WeightedMap.Koszul
