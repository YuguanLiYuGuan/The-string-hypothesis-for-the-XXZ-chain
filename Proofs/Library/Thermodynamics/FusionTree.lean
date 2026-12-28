import XXZ.PhaseFourFusionControl
import Mathlib.Data.Finset.Max
/-! Step 70 (3), §3.1. Same-length exceptions lie on a single chain
of nested intervals, with the geometry of the actual edge ordering. -/
noncomputable section
namespace XXZ.Step70.Fusion

def Allowed (x : ℤ → ℝ) (i j : ℤ) : Prop :=
  i < j ∧ ∀ k, i < k → k < j → x i < x k ∧ x j < x k
def Pivot (x : ℤ → ℝ) (i k j : ℤ) : Prop :=
  i < k ∧ k < j ∧ ∀ b, i < b → b < j → b ≠ k → x k < x b

lemma exists_pivot {x : ℤ → ℝ} (hx : Function.Injective x)
    {i j : ℤ} (hi : i+1 < j) : ∃ k, Pivot x i k j := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image (Finset.Ioo i j) x
    ⟨i+1,Finset.mem_Ioo.mpr ⟨by omega,hi⟩⟩
  refine ⟨k,(Finset.mem_Ioo.mp hk).1,(Finset.mem_Ioo.mp hk).2,?_⟩
  intro b h1 h2 hb
  exact lt_of_le_of_ne (hm _ (Finset.mem_Ioo.mpr ⟨h1,h2⟩)) (hx.ne hb.symm)

lemma Pivot.children {x : ℤ → ℝ} {i k j : ℤ} (hp : Pivot x i k j)
    (ha : Allowed x i j) : Allowed x i k ∧ Allowed x k j := by
  obtain ⟨hi,hj,hm⟩ := hp
  exact ⟨⟨hi,fun b hb hb' =>
    ⟨(ha.2 b hb (hb'.trans hj)).1, hm b hb (hb'.trans hj) hb'.ne⟩⟩,
    ⟨hj,fun b hb hb' => ⟨hm b (hi.trans hb) hb' hb.ne', (ha.2 b (hi.trans hb) hb').2⟩⟩⟩

lemma Pivot.side {x : ℤ → ℝ} {i k j a b : ℤ} (hp : Pivot x i k j)
    (ha : Allowed x a b) (hi : i ≤ a) (hj : b ≤ j) (ht : b-a < j-i) :
    b ≤ k ∨ k ≤ a := by
  by_contra! he
  obtain ⟨h₁,h₂⟩ := ha.2 k he.2 he.1
  rcases lt_or_eq_of_le hi with h|h
  · exact (hp.2.2 a h (by omega) (by omega)).not_ge h₁.le
  exact (hp.2.2 b (by omega) (by omega) (by omega)).not_ge h₂.le

/-- Generic propagation on subintervals, allowing a different exception
for each length, without any probabilistic independence assumption. -/
theorem unique_bad {x : ℤ → ℝ} (hx : Function.Injective x)
    {P : ℤ → ℤ → Prop} {i j : ℤ} (ha : Allowed x i j)
    (hstep : ∀ a k b, i ≤ a → b ≤ j → Allowed x a b → Pivot x a k b →
      (P a k ∨ P k b) ∧ (P a b → P a k ∧ P k b))
    {d a b : ℤ} (hi : i ≤ a) (hi' : i ≤ b)
    (hj : a+d ≤ j) (hj' : b+d ≤ j) (h₁ : Allowed x a (a+d))
    (h₂ : Allowed x b (b+d)) (h₃ : ¬P a (a+d)) (h₄ : ¬P b (b+d)) :
    a = b ∧ ¬P i j := by
  by_cases ht : j-i ≤ d
  · have e : a = i := by omega
    have f : a+d = j := by omega
    exact ⟨by omega, by rwa [←f,←e]⟩
  have hd := h₁.1
  obtain ⟨k,hk⟩ := exists_pivot hx (show i+1 < j by omega)
  obtain ⟨hl,hr⟩ := hk.children ha
  obtain ⟨ho,he⟩ := hstep i k j le_rfl le_rfl ha hk
  have hl' := hk.1
  have hr' := hk.2.1
  have left (w : ℤ) (hw : i ≤ w) (hw' : w+d ≤ k)
      (ha : Allowed x w (w+d)) (hb : ¬P w (w+d)) : ¬P i k :=
    (unique_bad hx hl (fun u v s hu hs => hstep u v s hu (by omega))
      hw hw hw' hw' ha ha hb hb).2
  have right (w : ℤ) (hw : k ≤ w) (hw' : w+d ≤ j)
      (ha : Allowed x w (w+d)) (hb : ¬P w (w+d)) : ¬P k j :=
    (unique_bad hx hr (fun u v s hu hs => hstep u v s (by omega) hs)
      hw hw hw' hw' ha ha hb hb).2
  rcases hk.side h₁ hi hj (by omega) with li|ri <;>
    rcases hk.side h₂ hi' hj' (by omega) with lj|rj
  · obtain ⟨hab,hp⟩ := unique_bad hx hl (fun u v s hu hs => hstep u v s hu (by omega))
      hi hi' li lj h₁ h₂ h₃ h₄
    exact ⟨hab,fun e => hp (he e).1⟩
  · exact False.elim (ho.elim (left _ hi li h₁ h₃) (right _ rj hj' h₂ h₄))
  · exact False.elim (ho.elim (left _ hi' lj h₂ h₄) (right _ ri hj h₁ h₃))
  obtain ⟨hab,hp⟩ := unique_bad hx hr (fun u v s hu hs => hstep u v s (by omega) hs)
      ri rj hj hj' h₁ h₂ h₃ h₄
  exact ⟨hab,fun e => hp (he e).2⟩
termination_by (j-i).toNat
decreasing_by all_goals omega

end XXZ.Step70.Fusion
