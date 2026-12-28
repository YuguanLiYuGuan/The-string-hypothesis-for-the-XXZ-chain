import XXZ.PhaseFourLineCoreGain
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set 
open scoped Topology
namespace XXZ.Step70.Angular
open Fusion
set_option maxHeartbeats 650000
def total (H l r : ℤ → ℝ) (k : ℤ) := H k-l k-r k

variable {z H l r : ℤ → ℝ} {a : ℝ} {i e k j : ℤ}

def Ranked (z H : ℤ → ℝ) := ∀ i j, z i < z j → H j < H i

lemma step_up (hf : Fits z H l r) (hg : FourGaps a z H) (ht : Ranked z H)
    (ha : Allowed z i j) (hk : Pivot z i k j) (he : Pivot z i e k) :
    gain a i e k j * (H k-H e) ≤ total H l r k - total H l r e := by
  have hl := (hk.children ha).1
  have hr := (hk.children ha).2
  obtain ⟨h₁,h₂⟩ := he.children hl
  have h₃ := hf _ _ h₁
  have h₄ := hf _ _ h₂
  have h₅ := hf _ _ hr
  have h₆ := hf _ _ ha
  obtain ⟨h₇,h₈⟩ := (hg _ _ _ ha hk).1 _ he
  have h₉ := mul_nonneg (sub_nonneg.mpr h₇)
    (sub_nonneg.mpr (ht _ _ (ha.2 k hk.1 hk.2.1).1).le)
  unfold total
  unfold mainA at h₃ h₄ h₅ h₆
  linarith only [h₃,h₄,h₅,h₆,h₈,h₉]

lemma step_down (hf : Fits z H l r) (hg : FourGaps a z H) (ht : Ranked z H)
    (ha : Allowed z i j) (hk : Pivot z i k j) (he : Pivot z k e j) :
    gain a (-j) (-e) (-k) (-i) * (H k-H e) ≤ total H l r k - total H l r e := by
  have hl := (hk.children ha).1
  have hr := (hk.children ha).2
  obtain ⟨h₁,h₂⟩ := he.children hr
  have h₃ := hf _ _ h₁
  have h₄ := hf _ _ h₂
  have h₅ := hf _ _ hl
  have h₆ := hf _ _ ha
  obtain ⟨h₇,h₈⟩ := (hg _ _ _ ha hk).2 _ he
  have h₉ := mul_nonneg (sub_nonneg.mpr h₇)
    (sub_nonneg.mpr (ht _ _ (ha.2 k hk.1 hk.2.1).2).le)
  unfold total
  unfold mainA at h₃ h₄ h₅ h₆
  linarith only [h₃,h₄,h₅,h₆,h₈,h₉]

def Margin (a : ℝ) (p q : ℤ) (d : ℝ) :=
  ∀ i e k j, p ≤ i → i < e → e < k → k < j → j ≤ q →
    d ≤ gain a i e k j ∧ d ≤ gain a (-j) (-k) (-e) (-i)

lemma positive_margin (a : ℝ) (p q : ℤ) : ∃ d : ℝ, 0 < d ∧ Margin a p q d := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i ∈ Icc p q, ∀ e ∈ Icc i q,
      ∀ k ∈ Icc e q, ∀ j ∈ Icc k q,
        i < e → e < k → k < j → d ≤ gain a i e k j ∧ d ≤ gain a (-j) (-k) (-e) (-i) := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun i _ => ?_
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun e _ => ?_
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun k _ => ?_
    refine (eventually_all_finite (finite_Icc _ _)).mpr fun j _ => ?_
    by_cases h : i < e ∧ e < k ∧ k < j
    · have hx := (gain_mem a h.1 h.2.1 (j:=j)).1
      have hy := (gain_mem a (neg_lt_neg h.2.2) (neg_lt_neg h.2.1) (j:= -i)).1
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((ge_mem_nhds hx).and (ge_mem_nhds hy))] with d hd using fun _ _ _ => hd
    exact Eventually.of_forall fun _ h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim
  obtain ⟨d,hd,hm⟩ := (Eventually.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin) h).exists
  refine ⟨d,hd,?_⟩
  intro i e k j h₁ h₂ h₃ h₄ h₅
  exact hm i ⟨h₁,by omega⟩ e ⟨h₂.le,by omega⟩ k ⟨h₃.le,by omega⟩ j ⟨h₄.le,h₅⟩ h₂ h₃ h₄

variable {p q b : ℤ} {d : ℝ}
lemma compare_inside {i k j : ℤ} (hi : Function.Injective z) (hf : Fits z H l r) (hg : FourGaps a z H)
    (ht : Ranked z H) (hm : Margin a p q d) (hl : p ≤ i) (hr : j ≤ q)
    (ha : Allowed z i j) (hk : Pivot z i k j) (hb : i < b) (hb' : b < j) :
    d * (H k-H b) ≤ total H l r k - total H l r b := by
  have h₁ := hk.1
  have h₂ := hk.2.1
  rcases lt_trichotomy b k with h|h|h
  · obtain ⟨e,he⟩ := exists_pivot hi (show i+1 < k by omega)
    have hc := compare_inside hi hf hg ht hm hl (h₂.le.trans hr) (hk.children ha).1 he hb h
    have hb₁ := ht k e (hk.2.2 e he.1 (he.2.1.trans h₂) he.2.1.ne)
    have hs := (mul_le_mul_of_nonneg_right
      (hm _ _ _ _ hl he.1 he.2.1 h₂ hr).1 (sub_nonneg.mpr hb₁.le)).trans
      (step_up hf hg ht ha hk he)
    linarith only [hc,hs]
  · simp [h]
  obtain ⟨e,he⟩ := exists_pivot hi (show k+1 < j by omega)
  have hc := compare_inside hi hf hg ht hm (hl.trans h₁.le) hr (hk.children ha).2 he h hb'
  have hb₁ := ht k e (hk.2.2 e (h₁.trans he.1) he.2.1 he.1.ne')
  have hs := (mul_le_mul_of_nonneg_right
    (hm _ _ _ _ hl h₁ he.1 he.2.1 hr).2 (sub_nonneg.mpr hb₁.le)).trans
    (step_down hf hg ht ha hk he)
  linarith only [hc,hs]
termination_by (j-i).toNat
decreasing_by all_goals omega

end XXZ.Step70.Angular
end

